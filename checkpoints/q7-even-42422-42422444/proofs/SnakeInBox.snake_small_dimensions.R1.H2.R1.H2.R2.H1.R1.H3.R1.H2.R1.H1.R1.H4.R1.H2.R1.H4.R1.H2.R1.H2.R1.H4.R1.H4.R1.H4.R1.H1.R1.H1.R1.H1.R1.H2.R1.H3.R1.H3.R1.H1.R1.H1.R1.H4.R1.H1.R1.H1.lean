import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s31762 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 123154362794042) (lf 90117) (lf 90117)) (node (lf 57727649128457) (lf 6040272948) (lf 57727649128457) (lf 57727649128457)) (node (lf 14295916691) (lf 1103490770289606676) (lf 14295916691) (lf 14295916691)) (node (lf 1153058959936684220) (lf 855765298430066708) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 900803497552822404) (lf 83567179005976) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1450033) (lf 8265096208204882935862) (lf 1450033) (lf 1450033)) (node (lf 53332690034719) (lf 1130512369127571492) (lf 53332690034719) (lf 53332690034719)) (node (lf 3457321) (lf 101166479114282) (lf 3457321) (lf 3457321))) (node (node (lf 14161240211) (lf 8486529178191163850776) (lf 14161240211) (lf 14161240211)) (node (lf 105015575691422) (lf 1053958868151468096) (lf 105015575691422) (lf 105015575691422)) (node (lf 127008828350631) (lf 138001863278660) (lf 127008828350631) (lf 127008828350631)) (lf 3539291)) (node (node (lf 14966595743) (lf 1035953265466703912) (lf 14966595743) (lf 14966595743)) (node (lf 57729796874309) (lf 138004682154094) (lf 57729796874309) (lf 57729796874309)) (node (lf 974899) (lf 882780300735184904) (lf 974899) (lf 974899)) (lf 109960491499560))) (node (node (node (lf 1204359) (lf 116557561364544) (lf 1204359) (lf 1204359)) (node (lf 26941055131685) (lf 1026930672914726964) (lf 26941055131685) (lf 26941055131685)) (node (lf 1098995421161226388) (lf 134703328296982) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3260675) (lf 5906235414) (lf 3260675) (lf 3260675))) (node (node (lf 774698310208405636) (lf 954846689523826712) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1387172460461703188) (lf 8634112154473037873206) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 141302345490593) (lf 1130514568285077542) (lf 141302345490593) (lf 141302345490593)) (node (lf 3506485) (lf 12348883032) (lf 3506485) (lf 3506485))) (node (node (lf 84022336846697872777953286) (lf 125351036878888) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 15235342531) (lf 8265096218100487585864) (lf 15235342531) (lf 15235342531)) (node (lf 66527500738601) (lf 1130525565817438282) (lf 66527500738601) (lf 66527500738601)) (lf 3342697)) (node (node (lf 11208532131) (lf 8264961094718503436332) (lf 11208532131) (lf 11208532131)) (node (lf 1663051) (lf 1130512367248523272) (lf 1663051) (lf 1663051)) (node (lf 2056371) (lf 6493920523659648335884) (lf 2056371) (lf 2056371)) (lf 1053936880133685292))) (node (node (node (lf 4630683653) (lf 1035937872303685643) (lf 4630683653) (lf 4630683653)) (node (lf 95119232770189) (lf 1035951066443415604) (lf 95119232770189) (lf 95119232770189)) (node (lf 66526426865689) (lf 1130507970409906202) (lf 66526426865689) (lf 66526426865689)) (node (lf 3326221) (lf 101166211137574) (lf 3326221) (lf 3326221))) (node (node (lf 1695883) (lf 900803493190123544) (lf 1695883) (lf 1695883)) (node (lf 1107989974287311014) (lf 1117002666804314170) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 15504007331) (lf 1130525563669954602) (lf 15504007331) (lf 15504007331)) (node (lf 3440961) (lf 130849266532440) (lf 3440961) (lf 3440961))) (node (node (lf 101715631349897) (lf 116553870164008) (lf 101715631349897) (lf 101715631349897)) (node (lf 13490495621) (lf 1008922871206723668) (lf 13490495621) (lf 13490495621)) (node (lf 131407411962027) (lf 828743704423596040) (lf 131407411962027) (lf 131407411962027)) (lf 3449251)) (node (node (lf 55528894275589) (lf 1116987273641459756) (lf 55528894275589) (lf 55528894275589)) (node (lf 14765555852) (lf 134700912967692) (lf 14765555852) (lf 14765555852)) (node (lf 8121147447) (lf 828753600296828940) (lf 8121147447) (lf 8121147447)) (lf 125353654517812))) (node (node (node (lf 1122439) (lf 136348770959450) (lf 1122439) (lf 1122439)) (node (lf 3154468903) (lf 900819985864589366) (lf 3154468903) (lf 3154468903)) (node (lf 12765570287955625000986) (lf 16443179168) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3490073) (lf 90166933520420) (lf 3490073) (lf 3490073))) (node (node (lf 10805715085) (lf 8412616101106624823320) (lf 10805715085) (lf 10805715085)) (node (lf 1564735) (lf 1035953265466703930) (lf 1564735) (lf 1564735)) (node (lf 125909316706469) (lf 16443179088) (lf 125909316706469) (lf 125909316706469)) (lf 3178833)) (node (node (lf 1812111373) (lf 1026930672914726952) (lf 1812111373) (lf 1812111373)) (node (lf 127007486189767) (lf 1117015860944044122) (lf 127007486189767) (lf 127007486189767)) (node (lf 16040943847) (lf 828753600028393480) (lf 16040943847) (lf 16040943847)) (lf 3441023)) (node (node (lf 127005875298467) (lf 8486529189186280128556) (lf 127005875298467) (lf 127005875298467)) (node (lf 16040714439) (lf 1130525561656688652) (lf 16040714439) (lf 16040714439)) (node (lf 1153058410315284664) (lf 101165808386068) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 1008906381149601846)))) (node (node (node (node (lf 155659) (lf 126453166161978) (lf 155659) (lf 155659)) (node (lf 90067113590792198824411146) (lf 128649974464564) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 48933972369429) (lf 134700107235348) (lf 48933972369429) (lf 48933972369429)) (node (lf 7449862207) (lf 81369766690836) (lf 7449862207) (lf 7449862207))) (node (node (lf 221195) (lf 1008889885857480728) (lf 221195) (lf 221195)) (node (lf 11215908654132681310224) (lf 9150539923744552026166) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 12913153249393756454942) (lf 134701180977188) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3260715) (lf 101166881767472) (lf 3260715) (lf 3260715))) (node (node (lf 5704458261) (lf 954857684640038952) (lf 5704458261) (lf 5704458261)) (node (lf 21475369008) (lf 126450683035712) (lf 21475369008) (lf 21475369008)) (node (lf 1108016365720846502) (lf 138001863475268) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3408225)) (node (node (lf 123705863954585) (lf 94561892728876) (lf 123705863954585) (lf 123705863954585)) (node (lf 57729259970569) (lf 1130488177992351752) (lf 57729259970569) (lf 57729259970569)) (node (lf 13651122103079349665842) (lf 891787499989942280) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 125353654517800))) (node (node (node (lf 1335435) (lf 125353654517824) (lf 1335435) (lf 1335435)) (node (lf 59926403964965) (lf 116554273030196) (lf 59926403964965) (lf 59926403964965)) (node (lf 16577716423) (lf 16442392598) (lf 16577716423) (lf 16577716423)) (node (lf 3514795) (lf 8191120065332397817882) (lf 3514795) (lf 3514795))) (node (node (lf 647185) (lf 1035911484024455192) (lf 647185) (lf 647185)) (node (lf 34638307680295) (lf 6040322106) (lf 34638307680295) (lf 34638307680295)) (node (lf 1153045214564941984) (lf 1130525563401519142) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3424567) (lf 104460584681534) (lf 3424567) (lf 3424567))) (node (node (lf 10256632915856606773254) (lf 100059450884136) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1613893) (lf 9150539933640156676168) (lf 1613893) (lf 1613893)) (node (lf 1925227) (lf 138003608223824) (lf 1925227) (lf 1925227)) (lf 3285391)) (node (node (lf 11476983971) (lf 94562295431212) (lf 11476983971) (lf 11476983971)) (node (lf 12175328513094792527882) (lf 137997836812296) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 9224480056518695862450) (lf 7305577262904345001996) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 3892740107))) (node (node (node (lf 11074084997) (lf 1117002668079775816) (lf 11074084997) (lf 11074084997)) (node (lf 103915728511117) (lf 1117018059967332404) (lf 103915728511117) (lf 103915728511117)) (node (lf 66526426767385) (lf 1130514567479771162) (lf 66526426767385) (lf 66526426767385)) (node (lf 3260687) (lf 12349341784) (lf 3260687) (lf 3260687))) (node (node (lf 1433759) (lf 1026904284635545624) (lf 1433759) (lf 1433759)) (node (lf 16644513974) (lf 1035944469373550650) (lf 16644513974) (lf 16644513974)) (node (lf 1876069) (lf 1130512369932877872) (lf 1876069) (lf 1876069)) (lf 3178821)) (node (node (lf 101165808427144) (lf 128649974464552) (lf 101165808427144) (lf 101165808427144)) (node (lf 15369674949) (lf 8412724220483030745172) (lf 15369674949) (lf 15369674949)) (node (lf 1126030764498763946) (lf 666607517547266056) (lf 1126030764498763946) (lf 1126030764498763946)) (lf 3187075)) (node (node (lf 94569074278532) (lf 9150485875051465343020) (lf 94569074278532) (lf 94569074278532)) (node (lf 6376005711) (lf 1103473177566429196) (lf 6376005711) (lf 6376005711)) (node (lf 16712130791) (lf 792710507210866700) (lf 16712130791) (lf 16712130791)) (lf 128652189450292))) (node (node (node (lf 40134926016521) (lf 1053965465221333003) (lf 40134926016521) (lf 40134926016521)) (node (lf 7449468967) (lf 1026920777310011446) (lf 7449468967) (lf 7449468967)) (node (lf 6510321755) (lf 138002266587210) (lf 6510321755) (lf 6510321755)) (node (lf 3293467) (lf 855785095410728998) (lf 3293467) (lf 3293467))) (node (node (lf 11879587985) (lf 954846689926742040) (lf 11879587985) (lf 11879587985)) (node (lf 4362592311) (lf 1117021358502264890) (lf 4362592311) (lf 4362592311)) (node (lf 134155788124324) (lf 16845832296) (lf 134155788124324) (lf 134155788124324)) (lf 3375445)) (node (node (lf 156136825372684) (lf 116554273030184) (lf 156136825372684) (lf 156136825372684)) (node (lf 8486430125394151096454) (lf 1117019159478976602) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040911023) (lf 765686709349597192) (lf 16040911023) (lf 16040911023)) (lf 83572212269080)) (node (node (lf 1035927981061849222) (lf 100059450884148) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1513262256791076936) (lf 1103466581033435156) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 958573) (lf 747678907909849108) (lf 958573) (lf 958573)) (lf 1116992772475125814)))) (node (node (node (node (lf 548883) (lf 136348502523962) (lf 548883) (lf 548883)) (node (lf 129204227498147) (lf 6040322100) (lf 129204227498147) (lf 129204227498147)) (node (lf 102762974726248130400632900) (lf 16442982422) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 210014103650366) (lf 12349341718) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 1269899) (lf 1116976278524985368) (lf 1269899) (lf 1269899)) (node (lf 1466419) (lf 1053942375477100598) (lf 1466419) (lf 1466419)) (node (lf 1843297) (lf 137999715991588) (lf 1843297) (lf 1843297)) (node (lf 3522861) (lf 104465953521726) (lf 3522861) (lf 3522861))) (node (node (lf 117108257235091) (lf 1116987273641295912) (lf 117108257235091) (lf 117108257235091)) (node (lf 5033746499) (lf 1053965465221333056) (lf 5033746499) (lf 5033746499)) (node (lf 9076870067985174806694) (lf 138001997496390) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3539297)) (node (node (lf 123156108132504) (lf 94564040212524) (lf 123156108132504) (lf 123156108132504)) (node (lf 57730333745161) (lf 1130494775062216712) (lf 57730333745161) (lf 57730333745161)) (node (lf 2007251) (lf 74773770731528) (lf 2007251) (lf 2007251)) (lf 128652189450280))) (node (node (node (lf 1597603) (lf 136347495432203) (lf 1597603) (lf 1597603)) (node (lf 59926403915789) (lf 1053958868151468084) (lf 59926403915789) (lf 59926403915789)) (node (lf 16510501062) (lf 138004682096662) (lf 16510501062) (lf 16510501062)) (node (lf 3211529) (lf 855768596964950042) (lf 3211529) (lf 3211529))) (node (node (lf 81605370723245044590002182) (lf 819738699360550936) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11437512784544503578646) (lf 128649974513722) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 7181475939) (lf 138001058709546) (lf 7181475939) (lf 7181475939)) (node (lf 3440955) (lf 107758045757508) (lf 3440955) (lf 3440955))) (node (node (lf 48929945346057) (lf 100061598367784) (lf 48929945346057) (lf 48929945346057)) (node (lf 13490495683) (lf 8412724213885960978504) (lf 13490495683) (lf 13490495683)) (node (lf 59930564976683) (lf 138003608223832) (lf 59930564976683) (lf 59930564976683)) (lf 3359091)) (node (node (lf 15235113123) (lf 1053936877918699564) (lf 15235113123) (lf 15235113123)) (node (lf 15772246211) (lf 137997836943368) (lf 15772246211) (lf 15772246211)) (node (lf 958549) (lf 8191020978444014092300) (lf 958549) (lf 958549)) (lf 9328656436))) (node (node (node (lf 13221601413) (lf 1117009264881107028) (lf 13221601413) (lf 13221601413)) (node (lf 846773498580123788) (lf 900819985864540214) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 12691900407449987383320) (lf 1130525562596212762) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3162391) (lf 10738270296) (lf 3162391) (lf 3162391))) (node (node (lf 1187857) (lf 900803493190172696) (lf 1187857) (lf 1187857)) (node (lf 16644513944) (lf 125351037190202) (lf 16644513944) (lf 16644513944)) (node (lf 59930430971941) (lf 1130525564072607792) (lf 59930430971941) (lf 59930430971941)) (lf 3211591)) (node (node (lf 6107127827) (lf 6040322088) (lf 6107127827) (lf 6107127827)) (node (lf 8412670170696942895236) (lf 8486529211176512684116) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315742821) (lf 7010456377123196321800) (lf 7315742821) (lf 7315742821)) (lf 3416479)) (node (node (lf 1368103) (lf 8634031084182186917932) (lf 1368103) (lf 1368103)) (node (lf 7449731147) (lf 1103486371706159116) (lf 7449731147) (lf 7449731147)) (node (lf 16577781943) (lf 1071933684510818316) (lf 16577781943) (lf 16577781943)) (lf 100059450884103))) (node (node (node (lf 79791760605864921497911300) (lf 1035953265466703883) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12819243183) (lf 7822320307239519846454) (lf 12819243183) (lf 12819243183)) (node (lf 794717) (lf 138003608764510) (lf 794717) (lf 794717)) (node (lf 3490077) (lf 101166210482214) (lf 3490077) (lf 3490077))) (node (node (lf 1812111379) (lf 8634031073187070640152) (lf 1812111379) (lf 1812111379)) (node (lf 4228341807) (lf 1026930672914726976) (lf 4228341807) (lf 4228341807)) (node (lf 57731273252903) (lf 138001460625470) (lf 57731273252903) (lf 57731273252903)) (lf 3539285)) (node (node (lf 2080595991) (lf 1053958868151468072) (lf 2080595991) (lf 2080595991)) (node (lf 40136939708425) (lf 9150612004428334268512) (lf 40136939708425) (lf 40136939708425)) (node (lf 17248936113) (lf 891813890416492552) (lf 17248936113) (lf 17248936113)) (lf 94567328481320)) (node (node (lf 22542605918217) (lf 100061598367796) (lf 22542605918217) (lf 22542605918217)) (node (lf 12396644407632502259728) (lf 1103472078591655956) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2056413) (lf 828759098391920660) (lf 2056413) (lf 2056413)) (lf 109960223064122)))) (node (node (node (node (lf 1138821) (lf 109955995140107) (lf 1138821) (lf 1138821)) (node (lf 1053937981860438154) (lf 136347495432244) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 117112149942421) (lf 138000118136854) (lf 117112149942421) (lf 117112149942421)) (node (lf 3162371) (lf 104465953177622) (lf 3162371) (lf 3162371))) (node (node (lf 24740152582149) (lf 8412490000317058220056) (lf 24740152582149) (lf 24740152582149)) (node (lf 12282388643) (lf 8634085132875273601078) (lf 12282388643) (lf 12282388643)) (node (lf 1585320401457348696) (lf 138001058676774) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3375413) (lf 111063023288394) (lf 3375413) (lf 3375413))) (node (node (lf 954846693886673028) (lf 109955995041832) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 14161584323) (lf 1117018059967332416) (lf 14161584323) (lf 14161584323)) (node (lf 66527500755017) (lf 138001997692998) (lf 66527500755017) (lf 66527500755017)) (lf 3457381)) (node (node (lf 1335331) (lf 819749694074175532) (lf 1335331) (lf 1335331)) (node (lf 110514207752328) (lf 138001058430984) (lf 110514207752328) (lf 110514207752328)) (node (lf 2023635) (lf 720657313635139596) (lf 2023635) (lf 2023635)) (lf 94567328596012))) (node (node (node (lf 1409359877) (lf 1008916277022687304) (lf 1409359877) (lf 1409359877)) (node (lf 97318390292645) (lf 126450683035700) (lf 97318390292645) (lf 97318390292645)) (node (lf 66526963769429) (lf 1130496975293464602) (lf 66526963769429) (lf 66526963769429)) (node (lf 3326217) (lf 84669375381530) (lf 3326217) (lf 3326217))) (node (node (lf 1433745) (lf 8264961083723387158552) (lf 1433745) (lf 1433745)) (node (lf 135802505322663) (lf 1008916274136809530) (lf 135802505322663) (lf 135802505322663)) (node (lf 15369789635) (lf 1130514568553513002) (lf 15369789635) (lf 15369789635)) (node (lf 3309887) (lf 108858631127110) (lf 3309887) (lf 3309887))) (node (node (lf 1261056275853246472) (lf 1053942375476805672) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 15369543875) (lf 8486529204579442917448) (lf 15369543875) (lf 15369543875)) (node (lf 13355938164705535475754) (lf 1130534363252768862) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 3252619)) (node (node (lf 29140078370853) (lf 94564040310828) (lf 29140078370853) (lf 29140078370853)) (node (lf 14765605060) (lf 1130484879725854732) (lf 14765605060) (lf 14765605060)) (node (lf 2007253) (lf 6272586616372495335436) (lf 2007253) (lf 2007253)) (lf 116553870114827))) (node (node (node (lf 73735) (lf 125353654517850) (lf 73735) (lf 73735)) (node (lf 3288719403) (lf 1026920777309962294) (lf 3288719403) (lf 3288719403)) (node (lf 52232909905947) (lf 137999716450340) (lf 52232909905947) (lf 52232909905947)) (node (lf 3293463) (lf 828759099465662500) (lf 3293463) (lf 3293463))) (node (node (lf 3288473609) (lf 1053925882802470936) (lf 3288473609) (lf 3288473609)) (node (lf 1414164371814629402) (lf 1026943867054456890) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 107598678076773038304280612) (lf 138001461477438) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3342663)) (node (node (lf 86871821664394) (lf 128649974513704) (lf 86871821664394) (lf 86871821664394)) (node (lf 12027736546106405347334) (lf 9150639019429028773972) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1957999) (lf 101165808287752) (lf 1957999) (lf 1957999)) (lf 3539325)) (node (node (lf 88859811120682653817520134) (lf 1053936877918961708) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13893198023) (lf 134699570298892) (lf 13893198023) (lf 13893198023)) (node (lf 1693419988264583272) (lf 81369766215700) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 900819990092513334))) (node (node (node (lf 110511187435657) (lf 1117021359777448042) (lf 110511187435657) (lf 110511187435657)) (node (lf 16040452267) (lf 8486403093894271664182) (lf 16040452267) (lf 16040452267)) (node (lf 1810645) (lf 1103473179177041956) (lf 1810645) (lf 1810645)) (node (lf 3227943) (lf 1071957877524906022) (lf 3227943) (lf 3227943))) (node (node (lf 10403094675) (lf 8412724187497681911832) (lf 10403094675) (lf 10403094675)) (node (lf 12819284142) (lf 116554273030208) (lf 12819284142) (lf 12819284142)) (node (lf 61029808136231) (lf 138001460822078) (lf 61029808136231) (lf 61029808136231)) (lf 3359067)) (node (node (lf 6375596055) (lf 136347495645224) (lf 6375596055) (lf 6375596055)) (node (lf 57730333745223) (lf 138000118751274) (lf 57730333745223) (lf 57730333745223)) (node (lf 17181819056) (lf 855758701897170952) (lf 17181819056) (lf 17181819056)) (lf 9328607272)) (node (node (lf 57727112241161) (lf 1116992771199516724) (lf 57727112241161) (lf 57727112241161)) (node (lf 6107586627) (lf 134702523645972) (lf 6107586627) (lf 6107586627)) (node (lf 2105533) (lf 101165002522644) (lf 2105533) (lf 2105533)) (lf 116557561364538))))) (node (node (node (node (node (lf 155653) (lf 123154631229498) (lf 155653) (lf 155653)) (node (lf 10920940892388331929608) (lf 123151745237044) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 1728707) (lf 1130512368053829652) (lf 1728707) (lf 1728707)) (node (lf 7986864223) (lf 855765298966937620) (lf 7986864223) (lf 7986864223))) (node (node (lf 900803498022609030) (lf 900803493189976088) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 35737416605737) (lf 8412670160794827784246) (lf 35737416605737) (lf 35737416605737)) (node (lf 6510338127) (lf 1130514568150859812) (lf 6510338127) (lf 6510338127)) (node (lf 3162411) (lf 93464394596394) (lf 3162411) (lf 3162411))) (node (node (lf 945853788618653843) (lf 819749693805658152) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 175926223028272) (lf 1117009263874179136) (lf 175926223028272) (lf 175926223028272)) (node (lf 131407143297191) (lf 134703328460868) (lf 131407143297191) (lf 131407143297191)) (lf 3244383)) (node (node (lf 12819095707) (lf 1117018059967332392) (lf 12819095707) (lf 12819095707)) (node (lf 44535120437257) (lf 1103463281693196296) (lf 44535120437257) (lf 44535120437257)) (node (lf 811091) (lf 7453376393276635529224) (lf 811091) (lf 811091)) (lf 116557561364520))) (node (node (node (lf 1335431) (lf 123154362794048) (lf 1335431) (lf 1335431)) (node (lf 26941055131661) (lf 1035937872303685684) (lf 26941055131661) (lf 26941055131661)) (node (lf 9003002017000365523092) (lf 138001997414422) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3293443) (lf 87971265708058) (lf 3293443) (lf 3293443))) (node (node (lf 139275) (lf 83568923934744) (lf 139275) (lf 139275)) (node (lf 11363716796102272647188) (lf 9150639002936354357302) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 140752589668572) (lf 137999850012710) (lf 140752589668572) (lf 140752589668572)) (node (lf 3522869) (lf 130854232637528) (lf 3522869) (lf 3522869))) (node (node (lf 10256524826167014998022) (lf 126450682724392) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 14161633475) (lf 8412670170690432434248) (lf 14161633475) (lf 14161633475)) (node (lf 57731139051561) (lf 138002266128458) (lf 57731139051561) (lf 57731139051561)) (lf 3441003)) (node (node (lf 11476967587) (lf 8412535047308448284716) (lf 11476967587) (lf 11476967587)) (node (lf 58829979639883) (lf 1130514566271811592) (lf 58829979639883) (lf 58829979639883)) (node (lf 1859795) (lf 828743704692031500) (lf 1859795) (lf 1859795)) (lf 1116987274916986924))) (node (node (node (lf 4630814725) (lf 1035937874786959432) (lf 4630814725) (lf 4630814725)) (node (lf 103915460059277) (lf 1053965465221333044) (lf 103915460059277) (lf 103915460059277)) (node (lf 66526963769417) (lf 1103489671180615706) (lf 66526963769417) (lf 66526963769417)) (node (lf 3162383) (lf 104465953980478) (lf 3162383) (lf 3162383))) (node (node (lf 1302663) (lf 954846689523875864) (lf 1302663) (lf 1302663)) (node (lf 1107989974220161190) (lf 116554273030202) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 15772442819) (lf 138000118644778) (lf 15772442819) (lf 15772442819)) (lf 3506497)) (node (node (lf 87971199090824) (lf 123151745237032) (lf 87971199090824) (lf 87971199090824)) (node (lf 125908377215173) (lf 1026937269984641108) (lf 125908377215173) (lf 125908377215173)) (node (lf 131407411765419) (lf 7010429355525432049672) (lf 131407411765419) (lf 131407411765419)) (lf 3473785)) (node (node (lf 88255274378863047984037892) (lf 7822320301741961707564) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1695823) (lf 137999447851020) (lf 1695823) (lf 1695823)) (node (lf 974951) (lf 765688908372852748) (lf 974951) (lf 974951)) (lf 126450682724359))) (node (node (node (lf 1368199) (lf 1026943869403299936) (lf 1368199) (lf 1368199)) (node (lf 4228243499) (lf 954863182198341686) (lf 4228243499) (lf 4228243499)) (node (lf 12765570287955624935450) (lf 16845832352) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3195163) (lf 828755801064947750) (lf 3195163) (lf 3195163))) (node (node (lf 11879456909) (lf 8486403077401597247512) (lf 11879456909) (lf 11879456909)) (node (lf 35738356244535) (lf 1117018059967332410) (lf 35738356244535) (lf 35738356244535)) (node (lf 134155788370116) (lf 16443179096) (lf 134155788370116) (lf 134155788370116)) (lf 3244369)) (node (node (lf 6241345549) (lf 1035937872303685672) (lf 6241345549) (lf 6241345549)) (node (lf 15503794375) (lf 1035953265466703962) (lf 15503794375) (lf 15503794375)) (node (lf 16040943823) (lf 7305658325498614562824) (lf 16040943823) (lf 16040943823)) (lf 3506559)) (node (node (lf 127005875364007) (lf 9150611975841031946284) (lf 127005875364007) (lf 127005875364007)) (node (lf 16040845519) (lf 134699570495500) (lf 16040845519) (lf 16040845519)) (node (lf 136905708437688) (lf 87970863054868) (lf 136905708437688) (lf 136905708437688)) (lf 1053942375476805639)))) (node (node (node (node (lf 286731) (lf 128649974464523) (lf 286731) (lf 286731)) (node (lf 90068884478223274941366282) (lf 136347495383092) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 51133264076869) (lf 134700107366420) (lf 51133264076869) (lf 51133264076869)) (node (lf 210014640652382) (lf 81370840498196) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 352267) (lf 1026904284635398168) (lf 352267) (lf 352267)) (node (lf 11879702701) (lf 1008906378532306998) (lf 11879702701) (lf 11879702701)) (node (lf 15101321423) (lf 1103503965503078436) (lf 15101321423) (lf 15101321423)) (node (lf 3309867) (lf 855780692129726512) (lf 3309867) (lf 3309867))) (node (node (lf 3556941829) (lf 1008900880973791272) (lf 3556941829) (lf 3556941829)) (node (lf 1597507) (lf 128649974726720) (lf 1597507) (lf 1597507)) (node (lf 1071983720075411622) (lf 1130534361507938372) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3440993)) (node (node (lf 123705863905425) (lf 94562295382060) (lf 123705863905425) (lf 123705863905425)) (node (lf 57730333810761) (lf 134700912934920) (lf 57730333810761) (lf 57730333810761)) (node (lf 2023669) (lf 74772696924168) (lf 2023669) (lf 2023669)) (lf 126452897726504))) (node (node (node (lf 1597579) (lf 126453166161984) (lf 1597579) (lf 1597579)) (node (lf 26941055082509) (lf 1008922871206674484) (lf 26941055082509) (lf 26941055082509)) (node (lf 135254830104774) (lf 138003608223766) (lf 135254830104774) (lf 135254830104774)) (node (lf 3547567) (lf 792718202718519322) (lf 3547567) (lf 3547567))) (node (node (lf 385055) (lf 1053925882802372632) (lf 385055) (lf 385055)) (node (lf 34638307581975) (lf 123151745286202) (lf 34638307581975) (lf 34638307581975)) (node (lf 140752589668512) (lf 137999850209318) (lf 140752589668512) (lf 140752589668512)) (node (lf 3522871) (lf 891820483728162884) (lf 3522871) (lf 3522871))) (node (node (lf 1253401) (lf 100059853537320) (lf 1253401) (lf 1253401)) (node (lf 55531042054213) (lf 1008916274136957000) (lf 55531042054213) (lf 55531042054213)) (node (lf 61030211084363) (lf 16442523728) (lf 61030211084363) (lf 61030211084363)) (lf 3309935)) (node (node (lf 12013854883) (lf 900814488306401324) (lf 12013854883) (lf 12013854883)) (node (lf 12175328519692063694858) (lf 1103503963624030216) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 2007157) (lf 7453151215494289850380) (lf 2007157) (lf 2007157)) (lf 9328607284))) (node (node (node (lf 13221568645) (lf 116554273030151) (lf 13221568645) (lf 13221568645)) (node (lf 103915460010125) (lf 1117019159478976564) (lf 103915460010125) (lf 103915460010125)) (node (lf 12691792317210304249880) (lf 137999044706330) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3293455) (lf 12349341800) (lf 3293455) (lf 3293455))) (node (node (lf 1695903) (lf 1035911484024504344) (lf 1695903) (lf 1695903)) (node (lf 136351858475160) (lf 1053958868151468090) (lf 136351858475160) (lf 136351858475160)) (node (lf 59930162520133) (lf 1130514568956166192) (lf 59930162520133) (lf 59930162520133)) (lf 3195205)) (node (node (lf 1269787) (lf 136347495383080) (lf 1269787) (lf 1269787)) (node (lf 14295801989) (lf 8486511196778003169364) (lf 14295801989) (lf 14295801989)) (node (lf 1126030764498567338) (lf 87970057207816) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3219847)) (node (node (lf 125355869642914) (lf 8265096202707324796972) (lf 125355869642914) (lf 125355869642914)) (node (lf 7449747535) (lf 1130494775330652172) (lf 7449747535) (lf 7449747535)) (node (lf 2040055) (lf 101164465848332) (lf 2040055) (lf 2040055)) (lf 136348502523956))) (node (node (node (lf 40134926082057) (lf 1117015861950873696) (lf 40134926082057) (lf 40134926082057)) (node (lf 7449600047) (lf 1035927976698970166) (lf 7449600047) (lf 7449600047)) (node (lf 6241869909) (lf 16442982480) (lf 6241869909) (lf 6241869909)) (node (lf 3375389) (lf 882806693175001126) (lf 3375389) (lf 3375389))) (node (node (lf 792721505079361672) (lf 8265096191712208519192) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 4362592303) (lf 954873077803057216) (lf 4362592303) (lf 4362592303)) (node (lf 1892455) (lf 138004682702958) (lf 1892455) (lf 1892455)) (lf 3391829)) (node (node (lf 1279072873453092876) (lf 1008922871206674472) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 1646665) (lf 1117021358502264922) (lf 1646665) (lf 1646665)) (node (lf 131407411994831) (lf 828759097586614280) (lf 131407411994831) (lf 131407411994831)) (lf 83572212318232)) (node (node (lf 1035927981531652230) (lf 100059853537332) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 12396644407632502259728) (lf 1130488178797658132) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 893021) (lf 828755799856988180) (lf 893021) (lf 893021)) (lf 9060220986)))) (node (node (node (node (lf 548899) (lf 136347495383051) (lf 548899) (lf 548899)) (node (lf 129204361715875) (lf 123151745286196) (lf 129204361715875) (lf 129204361715875)) (node (lf 102762974726248130400632852) (lf 16845635606) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2105593) (lf 10738139158) (lf 2105593) (lf 2105593))) (node (node (lf 1400971) (lf 774702702281457688) (lf 1400971) (lf 1400971)) (node (lf 3691421747) (lf 1116992771199811638) (lf 3691421747) (lf 3691421747)) (node (lf 53332690051161) (lf 1130534359360454692) (lf 53332690051161) (lf 53332690051161)) (node (lf 3178801) (lf 1071961177267748926) (lf 3178801) (lf 3178801))) (node (node (lf 117108257235077) (lf 100059182432296) (lf 117108257235077) (lf 117108257235077)) (node (lf 5570617411) (lf 1117015860944044096) (lf 5570617411) (lf 5570617411)) (node (lf 66527500755045) (lf 134703462678598) (lf 66527500755045) (lf 66527500755045)) (lf 3375461)) (node (node (lf 123156108132496) (lf 1008900880973856812) (lf 123156108132496) (lf 123156108132496)) (node (lf 110514274869385) (lf 1130496974085505032) (lf 110514274869385) (lf 110514274869385)) (node (lf 2007219) (lf 1071931485487562760) (lf 2007219) (lf 2007219)) (lf 136348770959400))) (node (node (node (lf 7158066364012550996100) (lf 136348770959424) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11068532859376786292772) (lf 1117009263874179124) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 16510599366) (lf 137999447965722) (lf 16510599366) (lf 16510599366)) (node (lf 3227913) (lf 855768597501820954) (lf 3227913) (lf 3227913))) (node (node (lf 1187979) (lf 7379517368183718068248) (lf 1187979) (lf 1187979)) (node (lf 101717107957927) (lf 136347495432250) (lf 101717107957927) (lf 101717107957927)) (node (lf 7181492323) (lf 1130507971483648042) (lf 7181492323) (lf 7181492323)) (node (lf 3506491) (lf 107759119499332) (lf 3506491) (lf 3506491))) (node (node (lf 48929945329673) (lf 1008906378532012072) (lf 48929945329673) (lf 48929945329673)) (node (lf 117111478853827) (lf 8486511190180933402696) (lf 117111478853827) (lf 117111478853827)) (node (lf 61030076801099) (lf 16442523736) (lf 61030076801099) (lf 61030076801099)) (lf 3391859)) (node (node (lf 8338730055520019054755) (lf 1116987273641410604) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1053955576127045770) (lf 1130534357481406472) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 958517) (lf 666609717644263436) (lf 958517) (lf 958517)) (lf 109960223064116))) (node (node (node (lf 11074183301) (lf 1117009263874179083) (lf 11074183301) (lf 11074183301)) (node (lf 846771849111306380) (lf 954863182198292534) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 52233044189211) (lf 137999044902938) (lf 52233044189211) (lf 52233044189211)) (node (lf 3211543) (lf 122056528953438) (lf 3211543) (lf 3211543))) (node (node (lf 1140957193) (lf 954846689523925016) (lf 1140957193) (lf 1140957193)) (node (lf 34638576115739) (lf 126450683035706) (lf 34638576115739) (lf 34638576115739)) (node (lf 57731139018789) (lf 134701986414640) (lf 57731139018789) (lf 57731139018789)) (lf 3227975)) (node (node (lf 6107389979) (lf 123151745286184) (lf 6107389979) (lf 6107389979)) (node (lf 1630279) (lf 8634103163766457532500) (lf 1630279) (lf 1630279)) (node (lf 7315742765) (lf 7305604282303086018568) (lf 7315742765) (lf 7315742765)) (lf 3441021)) (node (node (lf 56628540153895) (lf 9150539918246993887276) (lf 56628540153895) (lf 56628540153895)) (node (lf 6375989319) (lf 1130507969470382092) (lf 6375989319) (lf 6375989319)) (node (lf 2023607) (lf 87970862514196) (lf 2023607) (lf 2023607)) (lf 100064618299446))) (node (node (node (lf 79791760605869319544422404) (lf 1035953267949748324) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 16040468655) (lf 900819987072614454) (lf 16040468655) (lf 16040468655)) (node (lf 761941) (lf 16442982504) (lf 761941) (lf 761941)) (node (lf 3522845) (lf 101166210547750) (lf 3522845) (lf 3522845))) (node (node (lf 1812127763) (lf 9150539907251877609496) (lf 1812127763) (lf 1812127763)) (node (lf 4228341791) (lf 1035937872303685696) (lf 4228341791) (lf 4228341791)) (node (lf 61029808365607) (lf 134702925807678) (lf 61029808365607) (lf 61029808365607)) (lf 3178841)) (node (node (lf 4228112411) (lf 1117009263874179112) (lf 4228112411) (lf 4228112411)) (node (lf 48933703852103) (lf 9150621011627589025888) (lf 48933703852103) (lf 48933703852103)) (node (lf 2097390) (lf 101164197216264) (lf 2097390) (lf 2097390)) (lf 9328558120)) (node (node (lf 57727112241189) (lf 1008906378532012084) (lf 57727112241189) (lf 57727112241189)) (node (lf 1513262256791027728) (lf 1103473178103300116) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 2056381) (lf 792714904183635988) (lf 2056381) (lf 2056381)) (lf 109960491499578)))) (node (node (node (node (lf 1204357) (lf 109960491499584) (lf 1204357) (lf 1204357)) (node (lf 1053936882281627786) (lf 954873077803057204) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 121510330671253) (lf 138000520839190) (lf 121510330671253) (lf 121510330671253)) (node (lf 3187075) (lf 12348751894) (lf 3187075) (lf 3187075))) (node (node (lf 9887652990688889487364) (lf 83566776451096) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12282388627) (lf 9150593966940080570422) (lf 12282388627) (lf 12282388627)) (node (lf 1585320401457348688) (lf 1130507971215212582) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3391797) (lf 12348751952) (lf 3391797) (lf 3391797))) (node (node (lf 116558232961156) (lf 116553870114856) (lf 116558232961156) (lf 116558232961156)) (node (lf 15235326147) (lf 1117019159478976576) (lf 15235326147) (lf 15235326147)) (node (lf 66527500754985) (lf 1130534361642156102) (lf 66527500754985) (lf 66527500754985)) (lf 3359079)) (node (node (lf 2617548835) (lf 7379517379178834346028) (lf 2617548835) (lf 2617548835)) (node (lf 110514207752328) (lf 1130507969201946632) (lf 110514207752328) (lf 110514207752328)) (node (lf 2023603) (lf 6051198665889813790732) (lf 2023603) (lf 2023603)) (lf 954857684640038919))) (node (node (node (lf 2483101701) (lf 1026930675263766600) (lf 2483101701) (lf 2483101701)) (node (lf 103915728511147) (lf 128649974726708) (lf 103915728511147) (lf 103915728511147)) (node (lf 53332287332377) (lf 1130500273828397082) (lf 53332287332377) (lf 53332287332377)) (node (lf 3178765) (lf 1071941381092212762) (lf 3178765) (lf 3178765))) (node (node (lf 1695889) (lf 8412535036313332006936) (lf 1695889) (lf 1695889)) (node (lf 855785096552530086) (lf 1026930672914726970) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 15369789603) (lf 138000118448170) (lf 15369789603) (lf 15369789603)) (node (lf 3350935) (lf 108858631192646) (lf 3350935) (lf 3350935))) (node (node (lf 88520954912905) (lf 1116992771199516712) (lf 88520954912905) (lf 88520954912905)) (node (lf 125908377182403) (lf 9150611991234194735176) (lf 125908377182403) (lf 125908377182403)) (node (lf 13355929156955920744490) (lf 5460866824533992112136) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 3375481)) (node (node (lf 55528357437477) (lf 1008900880973955116) (lf 55528357437477) (lf 55528357437477)) (node (lf 13557596300) (lf 134699569823756) (lf 13557596300) (lf 13557596300)) (node (lf 2023543) (lf 693631314334793740) (lf 2023543) (lf 2023543)) (lf 123154362794036))) (node (node (node (lf 188423) (lf 126452897726554) (lf 188423) (lf 188423)) (node (lf 3288719399) (lf 1035927976698921014) (lf 3288719399) (lf 3288719399)) (node (lf 52232909840411) (lf 137999850668070) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326231) (lf 792723701350400036) (lf 3326231) (lf 3326231))) (node (node (lf 5435957257) (lf 1116976278525181976) (lf 5435957257) (lf 5435957257)) (node (lf 1414164371814563866) (lf 1035951066443415610) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 107598678058756990325784612) (lf 134703329247300) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3162443)) (node (node (lf 10604470410) (lf 136347495432232) (lf 10604470410) (lf 10604470410)) (node (lf 12027736546106338197510) (lf 1026943867054456922) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7449960551) (lf 891800696276959240) (lf 7449960551) (lf 7449960551)) (lf 3359103)) (node (node (lf 88859811120685952419553286) (lf 8412724198492798189612) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14966972619) (lf 137998105182220) (lf 14966972619) (lf 14966972619)) (node (lf 1693419988264583256) (lf 828747003763834900) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 900819990360948790))) (node (node (node (lf 684626317392527492) (lf 774702701744554008) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 12819226791) (lf 8633977046484216512566) (lf 12819226791) (lf 12819226791)) (node (lf 1826911) (lf 134702523777060) (lf 1826911) (lf 1826911)) (node (lf 3260711) (lf 855775194571587622) (lf 3260711) (lf 3260711))) (node (node (lf 12013707411) (lf 8486511163792654336024) (lf 12013707411) (lf 12013707411)) (node (lf 12819284126) (lf 1008922871206674496) (lf 12819284126) (lf 12819284126)) (node (lf 108203214782563847118798886) (lf 1130534361105285182) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3391835)) (node (node (lf 6375858207) (lf 1026943867054456872) (lf 6375858207) (lf 6375858207)) (node (lf 48933166964745) (lf 138001460928574) (lf 48933166964745) (lf 48933166964745)) (node (lf 2097328) (lf 7305793433487435923464) (lf 2097328) (lf 2097328)) (lf 4295294987)) (node (node (lf 26940786647049) (lf 4295442484) (lf 26940786647049) (lf 26940786647049)) (node (lf 6107586579) (lf 1103486372243030036) (lf 6107586579) (lf 6107586579)) (node (lf 2007261) (lf 101165002588180) (lf 2007261) (lf 2007261)) (lf 9060433978))))) (node (node (node (node (node (lf 286725) (lf 125351036928011) (lf 286725) (lf 286725)) (node (lf 1400875) (lf 125351036928052) (lf 1400875) (lf 1400875)) (node (lf 1728659) (lf 1130514567077117972) (lf 1728659) (lf 1728659)) (node (lf 7986864191) (lf 891794095985967124) (lf 7986864191) (lf 7986864191))) (node (node (lf 1138699) (lf 954846689523728408) (lf 1138699) (lf 1138699)) (node (lf 35737416572945) (lf 8486457137089800208438) (lf 35737416572945) (lf 35737416572945)) (node (lf 6510338079) (lf 134701180911652) (lf 6510338079) (lf 6510338079)) (node (lf 3195179) (lf 93465468403754) (lf 3195179) (lf 3195179))) (node (node (lf 1220629) (lf 94561892663336) (lf 1220629) (lf 1220629)) (node (lf 21475369022) (lf 123151745499200) (lf 21475369022) (lf 21475369022)) (node (lf 135805189808295) (lf 1130525565414785092) (lf 135805189808295) (lf 135805189808295)) (lf 3318163)) (node (node (lf 14966579355) (lf 1117019159478976552) (lf 14966579355) (lf 14966579355)) (node (lf 57730333745221) (lf 134699301388296) (lf 57730333745221) (lf 57730333745221)) (node (lf 811059) (lf 891787498379329544) (lf 811059) (lf 811059)) (lf 9328869416))) (node (node (node (lf 1597575) (lf 123151745286155) (lf 1597575) (lf 1597575)) (node (lf 59926672416811) (lf 1053952271081603124) (lf 59926672416811) (lf 59926672416811)) (node (lf 1098999269653250196) (lf 138002265882646) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3318163) (lf 828753601236353050) (lf 3318163) (lf 3318163))) (node (node (lf 139271) (lf 1008889885857579032) (lf 139271) (lf 139271)) (node (lf 1387172460461588500) (lf 109955995140154) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 123709958095008) (lf 134701315194918) (lf 123709958095008) (lf 123709958095008)) (node (lf 3359031) (lf 130854232637544) (lf 3359031) (lf 3359031))) (node (node (lf 10256632912558071889926) (lf 128649974415400) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 15235375299) (lf 8486457146985404858440) (lf 15235375299) (lf 15235375299)) (node (lf 66527500509225) (lf 1130534361910591562) (lf 66527500509225) (lf 66527500509225)) (lf 3457387)) (node (node (lf 12013838499) (lf 8633895976193365557292) (lf 12013838499) (lf 12013838499)) (node (lf 58829979607107) (lf 134699301863432) (lf 58829979607107) (lf 58829979607107)) (node (lf 1859763) (lf 7010429357724455305228) (lf 1859763) (lf 1859763)) (lf 100064618266676))) (node (node (node (lf 9463472261) (lf 1053952273028038728) (lf 9463472261) (lf 9463472261)) (node (lf 103915728511141) (lf 1117015860944044084) (lf 103915728511141) (lf 103915728511141)) (node (lf 53332287234073) (lf 1130511268944838682) (lf 53332287234073) (lf 53332287234073)) (node (lf 3211535) (lf 107764488863812) (lf 3211535) (lf 3211535))) (node (node (lf 1433735) (lf 83568923983896) (lf 1433735) (lf 1433735)) (node (lf 136901614297241) (lf 1008922871206674490) (lf 136901614297241) (lf 136901614297241)) (node (lf 15772442787) (lf 1130534359763107882) (lf 15772442787) (lf 15772442787)) (lf 3522881)) (node (node (lf 101165808427156) (lf 125351036928040) (lf 101165808427156) (lf 101165808427156)) (node (lf 117111478853765) (lf 1053958868151517268) (lf 117111478853765) (lf 117111478853765)) (node (lf 129207851638955) (lf 7305577260705321746440) (lf 129207851638955) (lf 129207851638955)) (lf 3506553)) (node (node (lf 125905692565667) (lf 8265042159511796252716) (lf 125905692565667) (lf 125905692565667)) (node (lf 5436465227) (lf 1103472078054785036) (lf 5436465227) (lf 5436465227)) (node (lf 974903) (lf 8191120057635816423436) (lf 974903) (lf 974903)) (lf 126450682724363))) (node (node (node (lf 1630343) (lf 1035951068658057312) (lf 1630343) (lf 1630343)) (node (lf 7449468971) (lf 100061598449718) (lf 7449468971) (lf 7449468971)) (node (lf 12765561280206010400794) (lf 138001461280830) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3244315) (lf 765703202024013862) (lf 3244315) (lf 3244315))) (node (node (lf 10805715081) (lf 8633977029991542095896) (lf 10805715081) (lf 10805715081)) (node (lf 35738356244511) (lf 1053968763756265530) (lf 35738356244511) (lf 35738356244511)) (node (lf 134155788370084) (lf 138003608961118) (lf 134155788370084) (lf 134155788370084)) (lf 3293521)) (node (node (lf 156132396138508) (lf 1053952271081603112) (lf 156132396138508) (lf 156132396138508)) (node (lf 15503777987) (lf 1053967664244621402) (lf 15503777987) (lf 15503777987)) (node (lf 16040943791) (lf 747672311913824264) (lf 16040943791) (lf 16040943791)) (lf 3539327)) (node (node (lf 819750800901554310) (lf 9150620983040286703660) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 53331750412361) (lf 1130534357749841932) (lf 53331750412361) (lf 53331750412361)) (node (lf 140754200461496) (lf 828752501322055700) (lf 140754200461496) (lf 140754200461496)) (lf 1053942375476805643)))) (node (node (node (node (lf 548875) (lf 128652189450298) (lf 548875) (lf 548875)) (node (lf 90068884532267570048622602) (lf 109955995140148) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 51133264076821) (lf 1130534358286712852) (lf 51133264076821) (lf 51133264076821)) (node (lf 210014640652350) (lf 1071938082557329428) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 614411) (lf 1035911484024356888) (lf 614411) (lf 614411)) (node (lf 11879686289) (lf 1026920777310224438) (lf 11879686289) (lf 11879686289)) (node (lf 15101321375) (lf 1130525563267301412) (lf 15101321375) (lf 15101321375)) (node (lf 3326251) (lf 891817192172601406) (lf 3326251) (lf 3326251))) (node (node (lf 5704687637) (lf 1026915279751708712) (lf 5704687637) (lf 5704687637)) (node (lf 4765294659) (lf 136347495645248) (lf 4765294659) (lf 4765294659)) (node (lf 1108012517094375590) (lf 1130514570432561222) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3490145)) (node (node (lf 88521290481808) (lf 900814488306352172) (lf 88521290481808) (lf 88521290481808)) (node (lf 48933703852041) (lf 137999447818248) (lf 48933703852041) (lf 48933703852041)) (node (lf 2056437) (lf 74773770665992) (lf 2056437) (lf 2056437)) (lf 126450682626059))) (node (node (node (lf 1335443) (lf 136347495432199) (lf 1335443) (lf 1335443)) (node (lf 59926672416805) (lf 1026937269984591924) (lf 59926672416805) (lf 59926672416805)) (node (lf 14899888326) (lf 16442523670) (lf 14899888326) (lf 14899888326)) (node (lf 3383707) (lf 101165405241370) (lf 3383707) (lf 3383707))) (node (node (lf 647199) (lf 1116976278525083672) (lf 647199) (lf 647199)) (node (lf 65425170161703) (lf 125351036977210) (lf 65425170161703) (lf 65425170161703)) (node (lf 140752589652128) (lf 1130534359494672422) (lf 140752589652128) (lf 140752589652128)) (node (lf 3359035) (lf 891820484265033796) (lf 3359035) (lf 3359035))) (node (node (lf 13745439023113) (lf 900819985864507432) (lf 13745439023113) (lf 13745439023113)) (node (lf 11953868501719538221060) (lf 1026930672914874440) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 61030211084331) (lf 16845176912) (lf 61030211084331) (lf 61030211084331)) (lf 3342703)) (node (node (lf 15235080355) (lf 954857684640153644) (lf 15235080355) (lf 15235080355)) (node (lf 99740291233317385788735498) (lf 1130525561388253192) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 991349) (lf 666609716033650700) (lf 991349) (lf 991349)) (lf 9060220980))) (node (node (node (lf 10000375941) (lf 116557292978260) (lf 10000375941) (lf 10000375941)) (node (lf 846773498580123812) (lf 1117021358502264884) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 12691900407449987481624) (lf 134700509888538) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 3326223) (lf 130854233047150) (lf 3326223) (lf 3326223))) (node (node (lf 1695919) (lf 1053925882802421784) (lf 1695919) (lf 1695919)) (node (lf 136351858475160) (lf 1117009263874179130) (lf 136351858475160) (lf 136351858475160)) (node (lf 59930162520101) (lf 138000521101360) (lf 59930162520101) (lf 59930162520101)) (lf 3260741)) (node (node (lf 3959676955) (lf 109955995140136) (lf 3959676955) (lf 3959676955)) (node (lf 15369543813) (lf 8634085149367948017748) (lf 15369543813) (lf 15369543813)) (node (lf 1126029114627145898) (lf 101164196741128) (lf 1126029114627145898) (lf 1126029114627145898)) (lf 3375485)) (node (node (lf 125355399856260) (lf 8412670155297269645356) (lf 125355399856260) (lf 125355399856260)) (node (lf 5302214727) (lf 1130496974353940492) (lf 5302214727) (lf 5302214727)) (node (lf 16712130743) (lf 855760900920426508) (lf 16712130743) (lf 16712130743)) (lf 136347495333899))) (node (node (node (lf 79790579942186610048679940) (lf 1117015860944044043) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11879702699) (lf 1053942375476887606) (lf 11879702699) (lf 11879702699)) (node (lf 761947) (lf 16845635664) (lf 761947) (lf 761947)) (node (lf 3391773) (lf 891813892429758502) (lf 3391773) (lf 3391773))) (node (node (lf 1204243) (lf 8412670144302153367576) (lf 1204243) (lf 1204243)) (node (lf 4362592287) (lf 109957203165248) (lf 4362592287) (lf 4362592287)) (node (lf 61029942616135) (lf 1130512370872401982) (lf 61029942616135) (lf 61029942616135)) (lf 3424597)) (node (node (lf 156136825323532) (lf 1026937269984591912) (lf 156136825323532) (lf 156136825323532)) (node (lf 44535120453701) (lf 8486529217773582450784) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407411994799) (lf 7305703361494888349704) (lf 131407411994799) (lf 131407411994799)) (lf 900803497418096664)) (node (node (lf 8486322024707295297670) (lf 900819985864507444) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1513254010252492816) (lf 134700913033236) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 208914994790492) (lf 765693306419363860) (lf 208914994790492) (lf 208914994790492)) (lf 4295442443)))) (node (node (node (node (lf 77978150488493595035746308) (lf 136348770959418) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 783720904639398026) (lf 125351036977204) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 102762974726246480931749908) (lf 137999715434518) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 17249018081) (lf 101166210138134) (lf 17249018081) (lf 17249018081))) (node (node (lf 1663115) (lf 774702703086764056) (lf 1663115) (lf 1663115)) (node (lf 3959857203) (lf 8412724203990356328502) (lf 3959857203) (lf 3959857203)) (node (lf 53332690018385) (lf 1130496976098770982) (lf 53332690018385) (lf 53332690018385)) (node (lf 3211569) (lf 108863999836230) (lf 3211569) (lf 3211569))) (node (node (lf 83572884127876) (lf 3892740136) (lf 83572884127876) (lf 83572884127876)) (node (lf 13356277955) (lf 1035953265466703936) (lf 13356277955) (lf 13356277955)) (node (lf 57731273498697) (lf 1130525565549002822) (lf 57731273498697) (lf 57731273498697)) (lf 3391845)) (node (node (lf 1008894837821472912) (lf 1026915279751774252) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 13490503876) (lf 1130500272620437512) (lf 13490503876) (lf 13490503876)) (node (lf 2056439) (lf 666609712141336588) (lf 2056439) (lf 2056439)) (lf 94561892663303))) (node (node (node (lf 1089541) (lf 954873081494143048) (lf 1089541) (lf 1089541)) (node (lf 11068532857727317475340) (lf 123151745499188) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 135254830104774) (lf 1130493676758532122) (lf 135254830104774) (lf 135254830104774)) (node (lf 3260681) (lf 8191264180520473935898) (lf 3260681) (lf 3260681))) (node (node (lf 1187975) (lf 7822239225953552613400) (lf 1187975) (lf 1187975)) (node (lf 105015777091751) (lf 954873077803057210) (lf 105015777091751) (lf 105015777091751)) (node (lf 15504023779) (lf 1130511270018580522) (lf 15504023779) (lf 15504023779)) (node (lf 3522875) (lf 107759119564868) (lf 3522875) (lf 3522875))) (node (node (lf 1261056275853262868) (lf 1026920777309929512) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 125907571876035) (lf 8634085142770878251080) (lf 125907571876035) (lf 125907571876035)) (node (lf 61030076604459) (lf 138004682096728) (lf 61030076604459) (lf 61030076604459)) (lf 3424627)) (node (node (lf 1351717) (lf 900814488306450476) (lf 1351717) (lf 1351717)) (node (lf 13624713357) (lf 666609718516678668) (lf 13624713357) (lf 13624713357)) (node (lf 2040053) (lf 8781316788803793485836) (lf 2040053) (lf 2040053)) (lf 109960491499572))) (node (node (node (lf 13221666949) (lf 1117009265149542484) (lf 13221666949) (lf 13221666949)) (node (lf 846773498580074636) (lf 100061598400566) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 51133398212635) (lf 1130534358689366042) (lf 51133398212635) (lf 51133398212635)) (node (lf 3227927) (lf 828753601907441700) (lf 3227927) (lf 3227927))) (node (node (lf 3288473613) (lf 83568924033048) (lf 3288473613) (lf 3288473613)) (node (lf 34638576050203) (lf 128649974726714) (lf 34638576050203) (lf 34638576050203)) (node (lf 59930162274341) (lf 1130534360165761072) (lf 59930162274341) (lf 59930162274341)) (lf 3260743)) (node (node (lf 50031738740763) (lf 125351036977192) (lf 50031738740763) (lf 50031738740763)) (node (lf 12027628456416746422278) (lf 9150611997831264501844) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 7315693613) (lf 693629114774667272) (lf 7315693613) (lf 7315693613)) (lf 3473789)) (node (node (lf 88858040197222780681601030) (lf 1008900880974168108) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7449731143) (lf 1103489670241091596) (lf 7449731143) (lf 7449731143)) (node (lf 2039929) (lf 101165002047508) (lf 2039929) (lf 2039929)) (lf 100059450884107))) (node (node (node (lf 79791760605869320014209030) (lf 1053967664244621323) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 11745452199) (lf 8265042165009354391606) (lf 11745452199) (lf 11745452199)) (node (lf 15101305045) (lf 16845635688) (lf 15101305045) (lf 15101305045)) (node (lf 3178789) (lf 999900283486847014) (lf 3178789) (lf 3178789))) (node (node (lf 3422773267) (lf 1053925882802683928) (lf 3422773267) (lf 3422773267)) (node (lf 4228309039) (lf 1053952271081603136) (lf 4228309039) (lf 4228309039)) (node (lf 56631493189671) (lf 138001460691006) (lf 56631493189671) (lf 56631493189671)) (lf 3277145)) (node (node (lf 6375596059) (lf 123151745499176) (lf 6375596059) (lf 6375596059)) (node (lf 57729796874311) (lf 9150639026026098540640) (lf 57729796874311) (lf 57729796874311)) (node (lf 17181819056) (lf 101164197281800) (lf 17181819056) (lf 17181819056)) (lf 100059182333963)) (node (node (lf 26940786663433) (lf 1026920777309929524) (lf 26940786663433) (lf 26940786663433)) (node (lf 1728595) (lf 1103475377126588436) (lf 1728595) (lf 1728595)) (node (lf 2105589) (lf 855785094202769428) (lf 2105589) (lf 2105589)) (lf 116557292929082)))) (node (node (node (node (lf 1335429) (lf 116557292929088) (lf 1335429) (lf 1335429)) (node (lf 1053937981793255562) (lf 109957203165236) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1098999269653364932) (lf 16443179030) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3195139) (lf 12348882966) (lf 3195139) (lf 3195139))) (node (node (lf 11611021453) (lf 83567179104280) (lf 11611021453) (lf 11611021453)) (node (lf 100067571941522) (lf 8486529194683838267446) (lf 100067571941522) (lf 100067571941522)) (node (lf 1585320401323098192) (lf 1130511269750145062) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3424565) (lf 12348883024) (lf 3424565) (lf 3424565))) (node (node (lf 116558434312324) (lf 6040223784) (lf 116558434312324) (lf 116558434312324)) (node (lf 13624729795) (lf 1117021358502264896) (lf 13624729795) (lf 13624729795)) (node (lf 57731273269289) (lf 138002265931850) (lf 57731273269289) (lf 57731273269289)) (lf 3424615)) (node (node (lf 2885984291) (lf 7822239236948668891180) (lf 2885984291) (lf 2885984291)) (node (lf 13490503816) (lf 1103489669972656136) (lf 13490503816) (lf 13490503816)) (node (lf 2056419) (lf 6124985642184786214924) (lf 2056419) (lf 2056419)) (lf 1026915282369413164))) (node (node (node (lf 4630585349) (lf 1026930675532202056) (lf 4630585349) (lf 4630585349)) (node (lf 97318390292621) (lf 136347495645236) (lf 97318390292621) (lf 97318390292621)) (node (lf 66526426865737) (lf 134702523695130) (lf 66526426865737) (lf 66526426865737)) (node (lf 3195149) (lf 101166076919844) (lf 3195149) (lf 3195149))) (node (node (lf 1302667) (lf 8633895965198249279512) (lf 1302667) (lf 1302667)) (node (lf 1107989974287311026) (lf 1035937872303685690) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 15772475619) (lf 134701583630378) (lf 15772475619) (lf 15772475619)) (node (lf 3375425) (lf 6980042832) (lf 3375425) (lf 3375425))) (node (node (lf 101715631349909) (lf 4295442472) (lf 101715631349909) (lf 101715631349909)) (node (lf 14295834821) (lf 9150620998433449492552) (lf 14295834821) (lf 14295834821)) (node (lf 13355938164155175485482) (lf 7305541231908302716936) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3408249)) (node (node (lf 55528894308389) (lf 1026915279751872556) (lf 55528894308389) (lf 55528894308389)) (node (lf 14765605004) (lf 137998104707084) (lf 14765605004) (lf 14765605004)) (node (lf 991351) (lf 738667310608580620) (lf 991351) (lf 991351)) (lf 123154631229492))) (node (node (node (lf 319495) (lf 126450683035659) (lf 319495) (lf 319495)) (node (lf 4228259887) (lf 1053942375476838454) (lf 4228259887) (lf 4228259887)) (node (lf 50033349713947) (lf 138000119103530) (lf 50033349713947) (lf 50033349713947)) (node (lf 3408153) (lf 101166076461092) (lf 3408153) (lf 3408153))) (node (node (lf 5436219409) (lf 7822320290746845429784) (lf 5436219409) (lf 5436219409)) (node (lf 1414162721943142426) (lf 1053965465221333050) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 107598678076771388835266596) (lf 134703463465030) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3195211)) (node (node (lf 10403070090) (lf 954873077803057192) (lf 10403070090) (lf 10403070090)) (node (lf 13490512067) (lf 1035951066443415642) (lf 13490512067) (lf 13490512067)) (node (lf 7449960527) (lf 87970057748488) (lf 7449960527) (lf 7449960527)) (lf 3383707)) (node (node (lf 88859811120685952352403462) (lf 8634085127377715462188) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 16040714443) (lf 134699570364428) (lf 16040714443) (lf 16040714443)) (node (lf 1693419988130267224) (lf 7010456383720266088468) (lf 1693419988130267224) (lf 1693419988130267224)) (lf 954863185621057590))) (node (node (node (lf 7379382255801213173892) (lf 83566373699608) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 16040452263) (lf 9150485880549023481910) (lf 16040452263) (lf 16040452263)) (node (lf 53332690034767) (lf 1103489671851704356) (lf 53332690034767) (lf 53332690034767)) (node (lf 3309863) (lf 792726998811541546) (lf 3309863) (lf 3309863))) (node (node (lf 14161191059) (lf 8634085116382599184408) (lf 14161191059) (lf 14161191059)) (node (lf 12819218590) (lf 1026937269984591936) (lf 12819218590) (lf 12819218590)) (node (lf 108203214755541699262988326) (lf 1130512371275055172) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3440987)) (node (node (lf 10805829787) (lf 1035951066443415592) (lf 10805829787) (lf 10805829787)) (node (lf 57729259986953) (lf 138002266234954) (lf 57729259986953) (lf 57729259986953)) (node (lf 974947) (lf 882780299124572168) (lf 974947) (lf 974947)) (lf 9328656424)) (node (node (lf 57727649128485) (lf 109955995090996) (lf 57727649128485) (lf 57727649128485)) (node (lf 1745107) (lf 1130507970007253012) (lf 1745107) (lf 1745107)) (node (lf 2007229) (lf 101165002719252) (lf 2007229) (lf 2007229)) (lf 6040272907))))) (node (node (node (node (node (lf 548869) (lf 125353654517818) (lf 548869) (lf 548869)) (node (lf 58827831877675) (lf 126450682773556) (lf 58827831877675) (lf 58827831877675)) (node (lf 1744981) (lf 137998642053140) (lf 1744981) (lf 1744981)) (node (lf 7986733119) (lf 891794097059708948) (lf 7986733119) (lf 7986733119))) (node (node (lf 106507) (lf 83568923836440) (lf 106507) (lf 106507)) (node (lf 11215841098488869093392) (lf 8634031089679745056822) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 6376087583) (lf 137999715794980) (lf 6376087583) (lf 6376087583)) (node (lf 3244331) (lf 855785096081817648) (lf 3244331) (lf 3244331))) (node (node (lf 3556974613) (lf 94562295316520) (lf 3556974613) (lf 3556974613)) (node (lf 175926223028272) (lf 125351037190208) (lf 175926223028272) (lf 175926223028272)) (node (lf 1108016365720846534) (lf 134703328591940) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3342687)) (node (node (lf 14966841503) (lf 819749693805723692) (lf 14966841503) (lf 14966841503)) (node (lf 48933166948361) (lf 137997836271624) (lf 48933166948361) (lf 48933166948361)) (node (lf 679987) (lf 891787498916200456) (lf 679987) (lf 679987)) (lf 123154362794024))) (node (node (node (lf 1204363) (lf 125351036977163) (lf 1204363) (lf 1204363)) (node (lf 24741897609229) (lf 1117002666804314164) (lf 24741897609229) (lf 24741897609229)) (node (lf 14967005383) (lf 16844980246) (lf 14967005383) (lf 14967005383)) (node (lf 3449251) (lf 747682206444732442) (lf 3449251) (lf 3449251))) (node (node (lf 253969) (lf 1026904284635496472) (lf 253969) (lf 253969)) (node (lf 1499191) (lf 116553870213178) (lf 1499191) (lf 1499191)) (node (lf 1153045214564941984) (lf 137999850078246) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3408183) (lf 104459510874174) (lf 3408183) (lf 3408183))) (node (node (lf 10256632915856673923078) (lf 136347495333928) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 8338874188302428700867) (lf 8634031099575349706824) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 13282128667113555558440) (lf 16442392656) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3178861)) (node (node (lf 15235063971) (lf 9150404810258172526636) (lf 15235063971) (lf 15235063971)) (node (lf 12175256455500754599946) (lf 134699301928968) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1728691) (lf 7231790286609372577804) (lf 1728691) (lf 1728691)) (lf 9060171828))) (node (node (node (lf 10000343173) (lf 1117002667811340360) (lf 10000343173) (lf 10000343173)) (node (lf 97318390243469) (lf 1035953265466703924) (lf 97318390243469) (lf 97318390243469)) (node (lf 66526963769369) (lf 1130512368456482842) (lf 66526963769369) (lf 66526963769369)) (node (lf 3244303) (lf 108864000491590) (lf 3244303) (lf 3244303))) (node (node (lf 1695879) (lf 1008889885857628184) (lf 1695879) (lf 1695879)) (node (lf 12416630936) (lf 1026937269984591930) (lf 12416630936) (lf 12416630936)) (node (lf 8634112179769926238370) (lf 1130507971886301232) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3547567)) (node (node (lf 101165338624136) (lf 126450682773544) (lf 101165338624136) (lf 101165338624136)) (node (lf 125907571875973) (lf 1117009263874228308) (lf 125907571875973) (lf 125907571875973)) (node (lf 1126030764498763978) (lf 666607517010395144) (lf 1126030764498763978) (lf 1126030764498763978)) (lf 3539321)) (node (node (lf 125905692565637) (lf 8633977040986658373676) (lf 125905692565637) (lf 125905692565637)) (node (lf 5436465223) (lf 1130493675819008012) (lf 5436465223) (lf 5436465223)) (node (lf 7986798647) (lf 765688909446594572) (lf 7986798647) (lf 7986798647)) (lf 128651921014836))) (node (node (node (lf 1122313) (lf 1035951066443415563) (lf 1122313) (lf 1122313)) (node (lf 4228243495) (lf 1008906378532094006) (lf 4228243495) (lf 4228243495)) (node (lf 1810525) (lf 138001998151750) (lf 1810525) (lf 1810525)) (node (lf 3277083) (lf 828759099599880230) (lf 3277083) (lf 3277083))) (node (node (lf 11879456905) (lf 9150485864056349065240) (lf 11879456905) (lf 11879456905)) (node (lf 4362592315) (lf 1117019159478976570) (lf 4362592315) (lf 4362592315)) (node (lf 1099004218327990436) (lf 16443179112) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3342673)) (node (node (lf 156136825372692) (lf 1117002666804314152) (lf 156136825372692) (lf 156136825372692)) (node (lf 15503843527) (lf 1117018059967332442) (lf 15503843527) (lf 15503843527)) (node (lf 16040911055) (lf 6494019600652427411464) (lf 16040911055) (lf 16040911055)) (lf 83571943833624)) (node (node (lf 1035923583015338118) (lf 9150638997438796218412) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 53331750363153) (lf 134700106694676) (lf 53331750363153) (lf 53331750363153)) (node (lf 2056427) (lf 828753600833699860) (lf 2056427) (lf 2056427)) (lf 1116992772206690358)))) (node (node (node (node (lf 286739) (lf 136347495383047) (lf 286739) (lf 286739)) (node (lf 90068884532267569981440010) (lf 116553870213172) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 48933972254741) (lf 137999044263958) (lf 48933972254741) (lf 48933972254741)) (node (lf 210014640521278) (lf 84668301131798) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 1155211) (lf 1053925882802274328) (lf 1155211) (lf 1155211)) (node (lf 97318457409680) (lf 1035927976699183158) (lf 97318457409680) (lf 97318457409680)) (node (lf 123160269275294) (lf 134701181108260) (lf 123160269275294) (lf 123160269275294)) (node (lf 3391789) (lf 104465953390654) (lf 3391789) (lf 3391789))) (node (node (lf 83418980840614172431630340) (lf 1053936877918584872) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 5033730115) (lf 1026943867054456896) (lf 5033730115) (lf 5033730115)) (node (lf 1108016365720617126) (lf 134703462613062) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3514795)) (node (node (lf 1008894837821472912) (lf 954857684640104492) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 57729796874249) (lf 1130493675550572552) (lf 57729796874249) (lf 57729796874249)) (node (lf 2007267) (lf 999873890375893000) (lf 2007267) (lf 2007267)) (lf 126453166161960))) (node (node (node (lf 1597587) (lf 136348502523968) (lf 1597587) (lf 1597587)) (node (lf 59926672416781) (lf 1035944469373550644) (lf 59926672416781) (lf 59926672416781)) (node (lf 16510599378) (lf 16845176854) (lf 16510599378) (lf 16510599378)) (node (lf 3178761) (lf 101165405372442) (lf 3178761) (lf 3178761))) (node (node (lf 647215) (lf 819738698957897752) (lf 647215) (lf 647215)) (node (lf 11437512784544503578662) (lf 126450682822714) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6913040483) (lf 1130500274902138922) (lf 6913040483) (lf 6913040483)) (node (lf 3391803) (lf 891820485338775620) (lf 3391803) (lf 3391803))) (node (node (lf 48929945346069) (lf 954863182198259752) (lf 48929945346069) (lf 48929945346069)) (node (lf 11953940565910847266820) (lf 1117002666804461640) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 59930565173291) (lf 138004682096720) (lf 59930565173291) (lf 59930565173291)) (lf 3482023)) (node (node (lf 12013887651) (lf 94564040261676) (lf 12013887651) (lf 12013887651)) (node (lf 13893198019) (lf 134699302060040) (lf 13893198019) (lf 13893198019)) (node (lf 958565) (lf 666609716570521612) (lf 958565) (lf 958565)) (lf 4295393291))) (node (node (node (lf 11074117765) (lf 1035944469373550603) (lf 11074117765) (lf 11074117765)) (node (lf 792728653582860428) (lf 100059853570102) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12691900403601361141784) (lf 137999044771866) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3195157) (lf 10738270288) (lf 3195157) (lf 3195157))) (node (node (lf 7600842271574581133446) (lf 1116976278525132824) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 136351858475160) (lf 123151745499194) (lf 136351858475160) (lf 136351858475160)) (node (lf 59930430971973) (lf 138000521166896) (lf 59930430971973) (lf 59930430971973)) (lf 3162439)) (node (node (lf 6107160603) (lf 116553870213160) (lf 6107160603) (lf 6107160603)) (node (lf 125908377182341) (lf 9150593983432754987092) (lf 125908377182341) (lf 125908377182341)) (node (lf 9224444022773874507946) (lf 891787497707847688) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 3391869)) (node (node (lf 125355869642884) (lf 8486457131592242069548) (lf 125355869642884) (lf 125355869642884)) (node (lf 6375989323) (lf 134702523580428) (lf 6375989323) (lf 6375989323)) (node (lf 2023655) (lf 76971720179724) (lf 2023655) (lf 2023655)) (lf 136348770959412))) (node (node (node (lf 79791760533807327459983364) (lf 1117015862219309152) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11879702695) (lf 1116992771199598646) (lf 11879702695) (lf 11879702695)) (node (lf 6510321749) (lf 16442982488) (lf 6510321749) (lf 6510321749)) (node (lf 3440925) (lf 909828290939273254) (lf 3440925) (lf 3440925))) (node (node (lf 1543675923) (lf 8486457120597125791768) (lf 1543675923) (lf 1543675923)) (node (lf 4228341815) (lf 1008916274136809536) (lf 4228341815) (lf 4228341815)) (node (lf 61029942616103) (lf 1130514569895690302) (lf 61029942616103) (lf 61029942616103)) (lf 3490133)) (node (node (lf 1302559) (lf 1035944469373550632) (lf 1302559) (lf 1302559)) (node (lf 48933166964805) (lf 8634103170363527299168) (lf 48933166964805) (lf 48933166964805)) (node (lf 1076488969238724782) (lf 855785093397463048) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 954846692946640920)) (node (node (lf 26940786663461) (lf 954863182198259764) (lf 26940786663461) (lf 26940786663461)) (node (lf 1513262256791076880) (lf 137999447916564) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 2105595) (lf 8191120062033862934548) (lf 2105595) (lf 2105595)) (lf 9328656442)))) (node (node (node (node (lf 1106053) (lf 109960223064128) (lf 1106053) (lf 1106053)) (node (lf 8633859947400709554314) (lf 128649974513716) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 102762974726248130400518164) (lf 137999849668630) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2105569) (lf 93464394285078) (lf 2105569) (lf 2105569))) (node (node (lf 1155085) (lf 7822194189957278826520) (lf 1155085) (lf 1155085)) (node (lf 3959873587) (lf 8486511180285328752694) (lf 3959873587) (lf 3959873587)) (node (lf 12986944728738600517712) (lf 134702523793446) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3309873) (lf 108864000032838) (lf 3309873) (lf 3309873))) (node (node (lf 116558434312338) (lf 4295393320) (lf 116558434312338) (lf 116558434312338)) (node (lf 13624713411) (lf 1053967664244621376) (lf 13624713411) (lf 13624713411)) (node (lf 57731273498665) (lf 134703462809670) (lf 57731273498665) (lf 57731273498665)) (lf 3424613)) (node (node (lf 123156108083344) (lf 1116987273641361452) (lf 123156108083344) (lf 123156108083344)) (node (lf 110514207752328) (lf 134702523547656) (lf 110514207752328) (lf 110514207752328)) (node (lf 2023651) (lf 5682263784414951669772) (lf 2023651) (lf 2023651)) (lf 94561892663307))) (node (node (node (lf 872488965) (lf 109960491647048) (lf 872488965) (lf 872488965)) (node (lf 11068532859376786243596) (lf 125351037190196) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 53332287332425) (lf 1130494776270176282) (lf 53332287332425) (lf 53332287332425)) (node (lf 3293449) (lf 84668301574170) (lf 3293449) (lf 3293449))) (node (node (lf 1302673) (lf 819738701105381400) (lf 1302673) (lf 1302673)) (node (lf 135802102669479) (lf 109957203165242) (lf 135802102669479) (lf 135802102669479)) (node (lf 15772459235) (lf 1130512369530224682) (lf 15772459235) (lf 15772459235)) (node (lf 3244351) (lf 108857557385286) (lf 3244351) (lf 3244351))) (node (node (lf 1261056275853262856) (lf 1035927976698888232) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 14295802051) (lf 9150593976835685220424) (lf 14295802051) (lf 14295802051)) (node (lf 58830516477995) (lf 138003608305758) (lf 58830516477995) (lf 58830516477995)) (lf 3506547)) (node (node (lf 55528894275619) (lf 954857684640202796) (lf 55528894275619) (lf 55528894275619)) (node (lf 14832722061) (lf 1103463281961631756) (lf 14832722061) (lf 14832722061)) (node (lf 2007269) (lf 76971719704588) (lf 2007269) (lf 2007269)) (lf 116557292929076))) (node (node (node (lf 13221798021) (lf 123154631229530) (lf 13221798021) (lf 13221798021)) (node (lf 1433647) (lf 1008906378532044854) (lf 1433647) (lf 1433647)) (node (lf 52232909905995) (lf 134701181567012) (lf 52232909905995) (lf 52232909905995)) (node (lf 3277079) (lf 765702103586127908) (lf 3277079) (lf 3277079))) (node (node (lf 5435957261) (lf 1026904284635594776) (lf 5435957261) (lf 5435957261)) (node (lf 1414164371814629418) (lf 136347495645242) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 107598678076773038304280644) (lf 134702926594110) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3293511)) (node (node (lf 85232590957989897410068490) (lf 126450682822696) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 98531217785703672605851654) (lf 9150621005030519259220) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1639370194860933164) (lf 693629115311538184) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 3506557)) (node (node (lf 88859811084653856798556166) (lf 1026915279752085548) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7449862223) (lf 1130512367516958732) (lf 7449862223) (lf 7449862223)) (node (lf 13872496543863466164312) (lf 855765297221779476) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 100064886734902))) (node (node (node (lf 110511187370117) (lf 1117019159478976523) (lf 110511187370117) (lf 110511187370117)) (node (lf 12819226795) (lf 8412616117599299239990) (lf 12819226795) (lf 12819226795)) (node (lf 1843421) (lf 138004682506350) (lf 1843421) (lf 1843421)) (node (lf 3162407) (lf 101166210678822) (lf 3162407) (lf 3162407))) (node (node (lf 5570256915) (lf 1116976278525394968) (lf 5570256915) (lf 5570256915)) (node (lf 96111964126363120197550110) (lf 1117002666804314176) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 65428391780391) (lf 1130525565012131902) (lf 65428391780391) (lf 65428391780391)) (lf 3342681)) (node (node (lf 4228112407) (lf 125351037190184) (lf 4228112407) (lf 4228112407)) (node (lf 44535120453641) (lf 9150621013826612281444) (lf 44535120453641) (lf 44535120453641)) (node (lf 1949872) (lf 101164197412872) (lf 1949872) (lf 1949872)) (lf 3892641803)) (node (node (lf 57727649128487) (lf 1053942375476805684) (lf 57727649128487) (lf 57727649128487)) (node (lf 6107603027) (lf 1130496974890811412) (lf 6107603027) (lf 6107603027)) (node (lf 2105565) (lf 909828289731313684) (lf 2105565) (lf 2105565)) (lf 116553870163979)))) (node (node (node (node (lf 1597573) (lf 116553870213131) (lf 1597573) (lf 1597573)) (node (lf 1417261) (lf 1008916274136809524) (lf 1417261) (lf 1417261)) (node (lf 1098999269653364884) (lf 138001460477974) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3252619) (lf 104459510726678) (lf 3252619) (lf 3252619))) (node (node (lf 11610988677) (lf 900803493190074392) (lf 11610988677) (lf 11610988677)) (node (lf 1387172460461703204) (lf 8634103147273783115830) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 123710025212065) (lf 1130512369261789222) (lf 123710025212065) (lf 123710025212065)) (node (lf 3473717) (lf 122058139484248) (lf 3473717) (lf 3473717))) (node (node (lf 30238650343447) (lf 123151745187880) (lf 30238650343447) (lf 30238650343447)) (node (lf 14161600707) (lf 954873078205808712) (lf 14161600707) (lf 14161600707)) (node (lf 66527500738633) (lf 138002265997386) (lf 66527500738633) (lf 66527500738633)) (lf 3457383)) (node (node (lf 2886000675) (lf 819749696221659180) (lf 2886000675) (lf 2886000675)) (node (lf 13490487432) (lf 1103490769484300296) (lf 13490487432) (lf 13490487432)) (node (lf 2056403) (lf 6272559594774731063308) (lf 2056403) (lf 2056403)) (lf 1035922481624170540))) (node (node (node (lf 2483134469) (lf 1035937874518523976) (lf 2483134469) (lf 2483134469)) (node (lf 103915460059301) (lf 1026943867054456884) (lf 103915460059301) (lf 103915460059301)) (node (lf 48933972287513) (lf 138001058578458) (lf 48933972287513) (lf 48933972287513)) (node (lf 3244301) (lf 90170691747876) (lf 3244301) (lf 3244301))) (node (node (lf 1433739) (lf 83567179153432) (lf 1433739) (lf 1433739)) (node (lf 1107986675685277862) (lf 1053952271081603130) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 15504007363) (lf 138000118513706) (lf 15504007363) (lf 15504007363)) (node (lf 3408193) (lf 122052770775128) (lf 3408193) (lf 3408193))) (node (node (lf 101715094446217) (lf 109955995090984) (lf 101715094446217) (lf 101715094446217)) (node (lf 15369576645) (lf 9150639012831959007304) (lf 15369576645) (lf 15369576645)) (node (lf 131407411962059) (lf 720657313366704136) (lf 131407411962059) (lf 131407411962059)) (lf 3424633)) (node (node (lf 55528894341157) (lf 1053936877918748716) (lf 55528894341157) (lf 55528894341157)) (node (lf 120959836651660) (lf 1130488178260787212) (lf 120959836651660) (lf 120959836651660)) (node (lf 8121147495) (lf 738667311682322444) (lf 8121147495) (lf 8121147495)) (lf 125351036878859))) (node (node (node (lf 581639) (lf 136347495645195) (lf 581639) (lf 581639)) (node (lf 7449485359) (lf 1116992771199549494) (lf 7449485359) (lf 7449485359)) (node (lf 12765570287955625001034) (lf 138000521756720) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3424537) (lf 90165859713060) (lf 3424537) (lf 3424537))) (node (node (lf 9731940489) (lf 8265042148516679974936) (lf 9731940489) (lf 9731940489)) (node (lf 1548460) (lf 1117015860944044090) (lf 1548460) (lf 1548460)) (node (lf 107598678076773038304034852) (lf 138002266783818) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3293515)) (node (node (lf 86871821664394) (lf 1008916274136809512) (lf 86871821664394) (lf 86871821664394)) (node (lf 13893181639) (lf 1053965465221333082) (lf 13893181639) (lf 13893181639)) (node (lf 13503516619794991923246) (lf 828752500516749320) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3408255)) (node (node (lf 100617059360931) (lf 9150593961442522431532) (lf 100617059360931) (lf 100617059360931)) (node (lf 14966972615) (lf 1103503963892465676) (lf 14966972615) (lf 14966972615)) (node (lf 140754200477940) (lf 693635712381304852) (lf 140754200477940) (lf 140754200477940)) (lf 100064618561590))) (node (node (node (lf 900799099506311300) (lf 83566776352792) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 16040583343) (lf 954863182601158710) (lf 16040583343) (lf 16040583343)) (node (lf 6510338139) (lf 1103490771363348516) (lf 6510338139) (lf 6510338139)) (node (lf 3326247) (lf 792726999885283370) (lf 3326247) (lf 3326247))) (node (node (lf 12013756563) (lf 9150593950447406153752) (lf 12013756563) (lf 12013756563)) (node (lf 105015575691422) (lf 1035944469373550656) (lf 105015575691422) (lf 105015575691422)) (node (lf 131407143526567) (lf 134703328395332) (lf 131407143526567) (lf 131407143526567)) (lf 3490139)) (node (node (lf 12819112095) (lf 1117015860944044072) (lf 12819112095) (lf 12819112095)) (node (lf 48933703852101) (lf 138003608412254) (lf 48933703852101) (lf 48933703852101)) (node (lf 974931) (lf 882780299661443080) (lf 974931) (lf 974931)) (lf 109960223064104)) (node (node (lf 57727112224777) (lf 116553870164020) (lf 57727112224777) (lf 57727112224777)) (node (lf 14295916739) (lf 1103489670777962516) (lf 14295916739) (lf 14295916739)) (node (lf 1810621) (lf 1071957876316946452) (lf 1810621) (lf 1810621)) (lf 9328869434))))))
set_option maxRecDepth 524288 in
private def p31762 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x24947ae8f2903ee33e27abc5c10bb20abc0fb830296f73f8c34349f78ab215d2356c5e705f224945bd89f7052a0b64356875d0d321af414f830303fa33e24accf570d5924962f3894912b20b9c18289250d7d1cfe3a0873ea07f192c05846eb8ea21baa492c7510d5e249281ec5b3052a0a82492c5e7124a252281ac21d196540ce2f39035206540ee2f39035156140e602e85e71f2607547fa8c38a06f30dc62085a10b2a179c60782c30556297481ac2ef0bce0b9c5364f5da04e0c0c7ae86aca0670ba452e5031852a0a7a817ccef07a233ea816c183060140ae0be8f94a053024407c815ca04f0a5c17782d89fab03847ea492585b20a54492475b8eba1d6c7b450258b5a0a5416c86ad0eba1cec2ec4eeb987214d462444879dd62e220aac155090e3142811c5ef0af540861f1848e8c4b037c312501f8342072280ec20118a53e3605b80bd1f19402e2d9900a9fd33fa413f82fd030e3e1a805c295201540168028c12a037048407980ef17d51a0e3a486829fd30a047f4501981be01ea7e4c5e719723c8465b461f80ba097c05886470c3e19e47e450178e7219e280ac0e50319404e5e18bef02c230ca808c7390c65403e02d8122a01b179c1e883d519423c8464f4fdf80b63f7a805c29f0c520b62804c75d0d59401e2f38f211a2140160b88c328d2b1a1434a82869e2f011c78b5003994213e4686463d8e9618f2800cf91050d3b962c485ed1dca1cc2316c62d0c1d3ffe3a586849fb701747f94fd18c861d2431d467781aa08ac1434625811e3f4230dc6770cfa186c312862f0dae3f6a7fec64701613fee05886430c8e186c30f862f0da63f6e7ed80709ff31ce43694ff78d2e0a1a7fac19904393fce0cf81d69fe30c441ad4fef805a08727f6cf211a293fae036800302413fa62f785789fcf18f434ac74b0d293f960bf8c629fc33f840584fe38e7219527f0c6491e2604827efc0b10c8e187c32a81288d2f189434b4fdd82e205d46154fdb800e0d5a7ecc089011630e27ebc04f03913f560478f8c9fa71d243284fd1808a02827d6c05b1f593e3e03680b11f1e18ba7e7c27b00c60ad40f246678e52199a7e6c2b505f13f2e13b82fc9f933e4c15382f89f8f09ec17e4f9d9f3a19da7e2c17102413f0e13d82be9f831d2433b4fbf80c201ea7dec74b0cc53eee12a81a304393ee63a486ce9f6f0f1c02f81751f6b02c4323861f0da60d527d9c17f1f6309c417e4faf82fe0bf27d6c0f31f5702c4323861f0caa048a7d4c1831ef13e9e02780a09f4b195c7d1c7290cf53e86090806d1f3f19447cec7490c5d193e3a5864e9e0b02547824f9b8c4a19f27cccf2108693e5e022807a839f19f405886250c95072e0e5801d039d3e56048815a9f27067c0ea4f9181621a4c7c7c7490c853e3602680a09f17179c1e983cf1f13346c7908d249f0f167c2194f8580c609ec7c1c1a103c93dfe0308f7e810301840404f8180c609ec0d081e69eff01fc7bec0b701720bf27bdc01f00620722316c75b0c5a1d363a685ec9ef302440af4f778bde15ca76ac5bd1da93dd62cf859506d20f7c2174f7387be128a7b8c59f0b2a10c217dc59f0b2a11ec21742f985f6032417c4f6f8bce09fc2b78f4d81960bf2355c5b9067a11e420e462b8c561aaa314cf4d0d5906ae0d581ad0b51176e20986ef0bb618a43a24f6d88e212627b5c15302cd3da62de860e9e7f3cfc3564f678e7a1a6e3a8869a8c4f1cfc31386c106053d9614083029ea317b424d8f510e9d3d8e2e98f618b6a184c2ef4f5f834e00ca7aec62d0d793d6e18286bd0c5a1d6c7acc5c50c1d3d5e31686bd06090ac618282b11eab1af4352c75d0d493d4e3758f518ea21c2234ec69d060a189c3604f4f8eb63d363ae86989e970a84784c5ed1e121a727a4c5ad0bb51cd639a85889e8f19bc376c7410dd91be637c875d0cd5198631486609e8b1bfc38786b29e871ba47a0c75d0df13cfe3ae873a9e7b03a41474f3b8b6a177a79cc66f1e6f1d0434e4f35805a00bc2634f3384ee0852798c47906920ee2797c3f707f60cb400a86c90e92186224bc4971e5b1cfc3a0870a9e5716dc2714f298b8a0ba41574f27834608fc10a4f25884e040a791c06101ce01ea790c09507b20c741d94f199e32362c1ba8d868bcb18542f24f199e3236341bc8d849e3f045401681cc9e3b02dc05d848e9e37172c2f14f1987160dcc6c44f1780c2039409d807c9e2b1b54789c7290cad3c460c0848e9e1f030406380329e1b16bc26f8f0b8bda1c5c784c7410ea5069e0d281a70b513c1e04a85e7175a3c161ed83b29e07172c2ef4f018ae615ec1398eff87c6033a77ec47707793bee2cb85a3085d3be62e485e287df0f141f74ef781ca01840a0807a9deb11dc1e04197816a030c0c94191832e02dc0c84ef38192064a778c06101ce01fa777c6cf0e921b82219c595085d10b6219859908593bb62f785f109593bae5d1845b17593ba62f683030e9e1d4435f4ee788be17b437c8ee58eba1d32771c1a904293b862d685d909b23b7e39e87158ea21c5276ec59f0b223b6e23b86009db3140c7614ed788d2118276ac5d91da71834768c73b1d9f1d743ad415982020562766c5a30b321434283827d03c93b2e2d6852508861772764c5ad0b82176a763c3ff080200ca762c29705c60b5a761c1a904ea07b22ebc5ad0bad) (ReplayFast.packedGroup 6 0x31d40c082fb21152f4e7cc8c5f20e612a462f8c411f320324848908d1f46331c5e98cfb0196179c064856f0b3a1654838850c97a712a462080891f1605bc06480590bce09a41eb903520ce41fc0eb867d0e0a192c36b80b11fd6034c6778bd308b641745858535196541fe2f384f919da41c67908cef08b6254281ac26900b203648384c5f81923e642548faf186640d462f4fa38952032483f90911f4631047d78c32a12306040c38c649f4741fc7cc80c91f4607e467c8faf18e93e8e064907f211a3e6406580bd0be2179c62f8cc72122096c1308fa320cd42467c5808902de032c06480c300b2179c67880db079202c432186450c8e1d243a587390c5e1b7433c81d709d615bc67d84f919da3c84677845b074e0c2c003836906d601c27f5c0cb017a179c79083b319da0c2c1e9835a8e671d443998588998f3e2c079816f00b2331c84781d4998f032c06480bd0be2179c12d8261198e3e8e659821d20ba00c41d983bc98bf03cc7cc80c900b217c47d782f9054e3e8c7f5825b04c2317c62e905d07793fae02c80f302de3fac847c67d0e0a19640944fa382de032c06480bd0bce0ecc018821d0252317432b82611f463e4a846ccf71f5e31c283fcf99095216842ca82e105560b0c17d8c5120fe422c494c2e71251422e0fc8d36a0ff0aac133907ea113087c104507f830203cc0b780590252195c394867b1fd640d60fc8c7498a331440c08c329f3312a406485a10b2a179c2cf8c3718b63ebc0c082c3193632a481a8f9920f70ba483d503598b6060465480c91f5e326c2d08595058612a461b80cb017a179c81a8c95043a00c41d98ca108b641be53282ef155140d662d8181195203247d78c9b095230dc2ca85e70b3e0b545548f9988b63e646504ff580b207c401d806c9f17032405e85e70332067c81a4c93871a33d2478ccc52096324a254c4a902fa061406580c90bce41448448ff511e20f5c1e98f8b20fe15ba7fac5950bce167c045808d1f3232e2478d05102fa31740be88f121163fd4837818302de032c06480c3017a01642f3815d005a00bc07683b30242195c39486490daa02c4131826503ce33bc67d84eb0a063fc4676508b82fa420a844c17d030a31c27fac17d030a3fd46385087819603242f383cd07a2345469c90818a0615ba834c5351a413fd67fa84a9895205f462d4ff58196032405e85e720d20f3c1eb83d31f1615bc2818ff51a1941a6834905102fa420462e508584d63312840d0810da61ce4323817d02de016404582630162420e06d8c6ca1034204153817d0196032406180bd0bce079401883b318d14206828814b0ca205f4840853518b942060be80cb0192179c63b856f00b213ac7f8907f8a06319a83ec4eb03cd3fd61d9802f02b93fae06480bd0bce3e4c0ea8ff518b93e8602c8feb0e0a19f40ea800f000a3e82254c17d030a12a46384feb80b218dc32c8feaa0d70f5c7c544a9a0d241f483581830b4216540e882c302fa061406580c90be216742f785e70c1211fc63b856f18ea143463684a9071e0d8c53a507da0fa41ac0c185a10b2a07441618930a0fb07e40be8c74a0f70b9c52a507998d23c846335077a096330a83acc5d20963162835d06b20dd41ce0fc8cf8a0e302c432187490d260a22837c17d18252ef682e8bbca0db179c1e783d3184a3c84611506b82fa060c1558c64a0d3060c0be8c64a0cf331c1558c1aa06740cc55850658e0a1a2a831c2730add412e0d1904aa0c3068c128505f8d761b6282ec08f0bce08f410c4fd19fa202c282dc04f048241660d181c8a0af1914058505584e615ca828c09311f941368298308a097179c049823904353f3e0d08fcea08704f4168503782c22f4a815d0110c7d40a60798120a03b0b54104501b80c63e0a80cc1831f613e9e0458208989f16b4821415b812209bc14780b702b52fae1418308942f0b9c1814651886640ac328492584da087247ec5e72099194621980670ca240a40a148f582f205dc7b482d911571d7c357c7510d5d194621989250bce23c432888d911ea0c0c0fd9051115523d62f388f5119a17c42f786bf0d8a1d4436386af0eca0b642c0860f08f611fc25388fc91e3304c096902917dd190635d86408ca3179c50b45df81c6091c147443388662fac2c685950bde177c61f82d1027a30ca219c433054e249408288f1025630fc6198141181e2e24627805b00723e9c620903702ee406c32887490c5e407461d80e904de0a3c80c806f01a62efc1238c3503fe314a80cc39118a53e9e15a8fb32095282604780e3048e3e9a478cc3f141230d408288f11712018402490191dee404a829c73f0d8123c647885e7115604b460750518bce233446c904f85ce402a504c8f11411285e46682e711b123c608285f10b1a179c2cf841f11e1282621989250bce282450b8c3f05ce310415a8c3703e6314a826c1a904ea0872825cc3703ea30ea824c8f11156042451848f1820e043447846238e0a188a823c26f03c941162ec90418bda1cf43a8874e8d031cbc340503b8b2a10ae2cf842a886710cc819903a8bb716b41fb844108d6176a7c1c26f1f051ab6796849888671ab417c8c410bce20340ad859f030a10ca356c6ad2082179c53650438b7a176237dc7510df5410617d8f590ebe3d763a886af204d1ab617c86ad052e0b6435887410d52)) (q (ReplayFast.packedGroup 6 0x13ac8368d0d1fda3284155819f03b93e6668e80db1fc933ee22d81750112179c7cc8cfb012a0f7401283b2a0f3033c18b83c101c615ea7f9c1f91fe541b61e4906980b20ddc1ac4fe587c234341bb8fe4a05f00441aa4fe59a3a0f2423f83ea99f7116c0ba80891f323edc631cfc918c633ea7ccc5e71a3a32e41e4809311fa08745f7819903463e627dbc0930bce09e410e803107ba0eca7ccc0590bce343468e8ca119060f8406d83c904ce07c42b784eb039d318e1e9845b01120bd42f885e717de02541ee83b300620c2c18b83c118c6038465780cf04f232ea5f7c0590bce32e468e809311fa09e406d8bee9f1b14342b74cfb88b60bd42f885e718d202541ee83b300620c2c18b83c118c632bc65d8279043932be04480db06ee3eda631c5e704ae0974067821d01c632ba5f7c21d06ee32840d182671906138e05881f1007612a6323901100e10bee7f68d1085eb0bd40c08f8685eb420c17d84a9019603242f382f509c6311c7908fed1fc9138e17a84a905f641447ec816f0196032402c8bef09c605fc0c0864d1f3202c4322874b0cc61a1436e8f8d1fda179c7c68f21205e318c62f80f302ae0b5467785350755318e6188c6319f540be6598cc10c1233127c6cc23196e33b4631c0f305aa055a271cc6309c6061c5f782f50bce3e348348c671e4240bc16a8ad50aba31da834cf8d18c6032406582fb05ea138c0c3864d17de12a48288fd902de01642f380b10c8a1d2c33186850dba31dc6338f2118be03cc0ab82d518c9317e60f8c251fd60eb2271cc6305f60bd45f7905109c6317463b8c650bce0b546338ad51e4218248344bef85ea12a417d90511fb205bc06580c900b2179c62f817f030231143268bef1f3202c4322874b0cc61a1436e906d20e23c8483c8ffb21031824690507d9856116c61250799a72116c7c450719a36182468a506d89520bec8288fd90192032c17a8c5f02fe19340b7805903023e6405886430e921b847f68d191a220e3c1f64fa398620f44612464d8c9a098c1328ced1fda33ea326d051196632dc7f6864c98bf3e8c6318c5f18ed3e8e7d1818705f64144631906d0b1b19342c6506d9f46318c17a84a905f641447ec816f00b2179c05886450e96198c34286dd1f1a319c7908c77212231a47fdcfeb1ff53e8e63882f50bce116c83c4f99819603242f38f9920d634548438cc69f333fb468a83c91a213e262f38f8898c70bd417d80cb01923fb46334c458bce33b467b8f2108b633ba5f7cfc908b633022c6ccb304ca33ea17ac3530b2a167c7cc82f505f6138e7e68c6285eb319417d82f5095241447ec84e302de016432680b10b1a3e8c5f7458d89c60bd417d84a90196032406180bd0bce3f941d9858d062e31125f7cbef09520bec8288fd909c605bc02c82f50c9a02c4322874b0d0a198c7c682d502ae003c8364f8d85f6304e8288c5c97df0bec82884a91fb20bd432684e302de016405886450e961a140a986470e7241c483e81510caa3e346098bef20ff04b40914f8d89520bec8288fd91786317462c8f8d033a422283ecc5d18b206741138208a0e30bec1a980c9018616742ca81a120e141b6104821f20d941c628381e6a0db408c81cc0b701920a3a7f2c2fb20a212a43288eeb9dd631521d6c5350759193613190848b1b191c39c86d3061600c402c837120fa0d5a271c2f507aa0f4c69c818118ed0bd61a9902305f6414425480cb017a019c2f8858d0b3a179c17a83d3079a0f1c6948cbb189634b468e818706fa0ecc678831705aa0e642718d0107822aec2698a09190d0bd606585e7019215bc27582fb095241447ec816f017a01647f282f51a5a0ddc32683ec85eb3f9406585e7019215bc27584a905f6414402c837d06b23f640b786d30daa1ce439486470cae02c41318c39183203cc17a81288c9b179c37186e70e721aec369864d06ae02c4185831104c60ecc65c4fe585f612a47f28c411f9a30fa7f2cfe519f205fc63a4fe58196179c064856f09d605bc02c837d1fca31946788c1f01e60d6436786d50e921ca4370865707e2048c248812b03213f9617d8fcd1fc933967e68ce4a06b40443714ffb8a6a0ea27f6c5e721013fae13182d50022004c0ab83a5041d3e8e1a985950b3e3e660c084349f1701647fd4c5f87a2179c62f83d707aa06045e94cc79e423482629c643016131461bb83f0985f30bc134826b193530be656826719f52f4e7f68d20977b087c14342ad855a0aa4772464b8a6a2b5217dcc5105f612a40b780c9017a01642f38c0f182e30ac0448bd320da192c60c821d034630540f88c53186209a461781cf01b2034c5de8c1a985f13bc6174c5385f612a46078c51185602f406585e70192192c60c821d182e068c60a81f120da2f4c044816f00b215bc2758f99039e099c66341cf839e075a325c2fb18a230ac8368c1717a612a4607808902de032c06480590bce09847c58c310ade13ac62981d70cfa1c1432580b11f33036c6134f8b85f6314461580c90c12331e60f8faf1825314e0fc8c2e98a30bec0c08c1297a7032405e85e70332067c10e8c1885f716842ca8f991f462f4c17082c305560bec6298c5098bf179c1e883d520f1314e8378153149d314613384a9019202f462890390cfa1c143258637095205bc02c8c4b18a6036c1e4838f0162000403842fb83f2) (ReplayFast.packedGroup 6 0x16401881990346075c0ea84eb05563dd460a836b1a09306e02c9067199e306c09881269ddf024c32387390cf2190c3a4869304d601642f38cc903ea3bbc10f821b033207541558c229ddf09ac1434bc781260bd42f985f10bde179c10c821d043e008c0d18255178e0f7c24780cf01c212b25e3c6430e921a4c1358cc903ea0a1a279c26b011205cc02c80b10c8e1ce433c86d306a613cc6509003199607d40eb801306b513ce04480590162191c39c86d3062213cc1aa837b194d13ce18880590162191c39c86d309e50546049808900b202c40aa82f50bce09b482582a90432087410f8023033205445e38d0b8be217bc1ef848f019e03a42564bc78c861d2431d80890a6e2f5a0a8c08900b202c4322874b0c3a2f1c01d8d0b19420c440a84d0b80b213e40f881ce978f19143a5861d011201646418bc7062200dc0a84be184d602240b98be08c3f055430f82e10b4216542f38cc51a4a024c47e8cad1a160e8c1618c310556054c52e4d0b998a024c47e8cad05c230bc0b98089085630c2668c37b1a6923c632387390cf2331404988fd195a0b84617805911e207c40cd81d5055630c230fc17301120bd41f1848f0922342c828827d1fda32dc668861f19861b3c1be8d378e921b841f88cba9a170bd427b902299cb0aac7d04cd198e23434646c3c51a2131c61e683c71a392f8664a842b1831187e1f180590bce2fbc188835b06aa13ac1bd856f04f232fa27bc3e3091e05cc04485f10b3a16542f785e704e615bc2868065095a03a406780931972325465d8c1904ce0f14215c0f3044b0aac7ef41558bce089421581551e42345427b8be118e233dc7ee8d390c3e09941ea808900b2067c5bf84f91a16073a638cbe1011205cc2f38f21191a34e468a83d504ca016405886430e921b841f68d2889ef08942158d390bce05547908d1507aa02540448cc111fa32a413484f918e213dc67b817319c931c62158cc101b231c41368cd099cb025447e8ca9191a179c7908d1519ca3e2c685c1f519a132362f38f21191a3452672c5e71e42345404a826d09c632361bb8d2882ab10ac0aa8be181b634a2572c51109f22b92154c26d20b90556112842b1a7234841e882a919ee13dc660853502aa187e6728ca882ab08942158d3909ee3304044814b0bce2dfc66881f50c3e05544a44b7f85ea3ec227bc2f51f950aa6112842b1a720f44044805902e609ac05886450e96198c34286dd055241447fd8cc0855308942158d3907a202240b9805904d602c4322874b0d0a32a41548cc10a6a0b540cf820e855310ac65482251a720f44044817300b209ac058845508ba2f8466881f5055113ce27c835a8553024c13580b10c8e1ce433c8b7f0bce400410f821b0332068c0e781d5191a13dc27982a9045a3b925f0c0930c861d2431d842b0112179c136905d04322f8410f85369a0b00ec0384cfb85fa33b2229c2a7060110ae2ca85e708a63c842154cd580b232b468d8cd51a1607d401e837100e131c606c80d301b632ec666905d17b514de01b809a88a7116c112906b02ea02246928c7119f632e429b8cef04f609c468284528a6f116c112853699f70894638845b1a4a09dc67d4d0581b23f946344cfb8c1233ba638c22508b60bd483c85378c123492229cca1199607d430f42ad84de15e2112c5e708a6089404a8f2107ba0ecc68a830b062e341401e83711a52022402c80db078e0ab412b827304fa09fc6688ca919ee07d40b984a8855b0f1c06d85e70ade13ac1f68eef20f908962298d2108aa11745bf81530112016469480db078a31c412b827304fa09fc13c8cd1195233dc66081f5033e05cc05886450c8e1d2c39c86850cf240041078f93044a14dc1564c7188a6348469483c505ea33ec7cc8cc118e205cc17e8cf698e3179c2b784eb08a634841e280db011201647f98cf718e241b468a8fed195234dc130819f210707e40e7506d878a0164188906c9fe7179c2b784eb078a036c044805904c602c432286470e961ce433186850da619e47f5907d1a2a3fb46548ff31a6d41f602c906d86ee0d5a7ccc5e708a634a406d808905ea016404988fd04320874654821f0046068c0678c8d051a07c4668825b029e400267dc4531a4234a467d8cf71a130bd417e4c719a420f1406d808900b21b4c39c8647016209646688fb318e105460a8801499f7114c1f08d1506ee03041e280db011201640b984e3198232be1318c63816241b432144e380b2179c47e821d1952068c13384e3191931161be83711a11114e67d827f04ae033405f845b0bce114c6228cef19e20ecc1858cae88a733ec13e827304ae033405f845308b2116c0ba8153011201642f38c631f323c841d9830b062e41f46518ccd1a2234040fa80d907a600f41b884a9895202c283ec1750112016406d83c9195e02c467e8643070641b63a486e107d93e6602c8b7d1a3a332c65080db0792067c0fa80b1039e190c32286470e921d2c39c86930d0a19e4143820f03aa154c25982ac98c733ec13c80c508b605d46314cfb85ea17c42f785e720da33ec04a8f9899f733ec22d82f520f30bf4677506d8b2a167c1f084349fcb3ecc6654cfb85ea17c42f785e719f602541ee8f998766009483c4cfb99f6098c22d8175011201642f3907d1a3a036c1e480b10c86191c3a487390dc21b4c33c8f990ade))) (q (q (ReplayFast.packedGroup 6 0x18242718d21075a33025f7c6450e96198c32187490c5e05cc05d802501120bd402c8007002201bc0388157025607c416a818d20e92f5e0b983c3019a030404485e707ba0f846868c9f04ce02c432186450e921d2c31d86630d0a1b741d380071fd62f2e65b82a904322f5c10f809a8db305cc0448059000e3fac0388cb703e2412c6404641811201641a983c706ee19040a88c2f179633dc0ba86d897970d4c3208151185e0ddc1e3808900b205cc36cc0b10c8e1ce4369830b86a60d541ac830b06222ef48018d248c83190464d8f77078e009404483dd19de0c4436c906d09e233e236cc6d10e961b741d34641878e022402c81730c8230bc05886470e721b4c322874b0cc6190c3a486e10c5e05cc05d8377078e009404482f500b20d541ac8007002201bc0ab812b05aa0fac478849109f2063c62d464187ba05cc06680c106ee0f1c04480590bce3324058826304ce2fbc64a8311055208641aa8bcb043e1b6432085369993016432286470e961ce433186d306aa187e0b9802501120044188815705aa2fba0aacf7704fe3422012c0250c3e31c40aa8f7705ea09f46288cfa82ab05547bb4cbf983e33d4079817102623eaa0aac1550c3e408c65ac2f50be2179c0a8827300ca3c84653cd0b193b023c1de46cf84fa1b3a638c3531ee131160a590048d9f0f1c2f3856f09d61b3a60dcfb319e12ef62f38ae5812a0eca367c3590d9e1d2455ec6e107e118ce1bb805906220d5230fc155072f0f8c7bb4069812e0ef2012c15505ea009406880d901a6036c666821b05aa2f6c047806902460fcc80383968c330aac29a8a5c872f048c17085a10b2a179c6888d1d184e328c03282c305560fbc52e85351a5d048e1ef8d1080d3009406980db17b6023c06c8ccd04360b5406882f500ce16742ca835300d20fcc0a881231a5e144465183b509f231141cb8abc87e7018c13780ce80d305541ed806882470d4c0a88d1d1a5e14d4091421b97b60aa465d41518b3a16542f38bbc80d3009406d80d301b202a40aa805909e634746668bdb06220aa465d82d50a6a05443a586d106aa179c034894882a3198c34286dd0c3d048e1a9859d0b2a179c5728ca2804b055417a812307b6123c10d8151004a30548114025812a179c0aa83db07660c5c7908cfd05ea123c2488025193e18641f78cc91a2207d401e8059070601c431987390dc60fca30cc5e71e420e847c483cb1a21054610d815505ea048c1ed848f02a217bc1ea83c71a5e186460a857a8c3302542f383db07660c5c185802505ea0fbc044805919463334680819f03ea00f41b880710c5e1d2430c801501e6309a10dc15505ea048c1ed848f092202542f383b3062e0c2c790815104c605cc04480590162190c32387490e721b84369821b19fa401c1c183ea982b02542f383b3062e009413780cf01c63bd210dc059188a0d52091c15105aa05cc0aa808900b2086c1e18c71182a34340328c251a3e03cc09881230cae1ca43448c1b18a234941e58d1c98a309f47f64c1b984a0f0c13182e105ea16842ca8ca10586067c155820f0fae3e842ae81f51a4a0fbc6654c1582a2086c63883c305aa0f441e283a3182a34bc13e82fa982b0b842d085950bce0b0c81943ef8b3a16542f382730ade342c286421b82a2098c0b9808900b202c432286470e961ce433186850dba195410d861f184a03cc09181311a3d086e10d815104c602240b980590162191c39c86550c861d2437081550626305c60a867907de10ac6124c1585ea123c2488c152045305e02c8c3101e6048c0988d34982b09bc17d8fed178f0fc41c78d1887df055417a8313091e12440a88263011205cc02c80b10c8e1ce432a86430e921b8433c842b07de309a215c173011210aa5bec0590bce15bc27590831a590c4e1ef83e31a35086e0a88263011205cc02c80b10c8e1ce436986450e961b74342866305aa055423d821b0c3e2df45e3831306a92f1e1bd8d1e86271a1404480130626083c236852d1dcd23f605d80cd051d187e0b980891ff5086e2f7857b02a2098c044817300b202c432187490dc2055417a88fd04de086c69283e3091e34742488c5084370544131808902e6016405886470e721b4c322874b0d0a198c0aa8feb0436187a47ec35302aa16742ca85e711fa34941f18bbd84e63e3247ec15104c602240b980590162191c39c86d30c8a1d2c342866302aa3fac10d861f04e633441aa461f80b2179c279835506b60dec275856f1a6913ce1f18d2e8437016410d415182e605540448151074213cc30f8fb711fa3e241e5900691fb0f541e38d2e8c3f0e847e483c7197513ce1ed80950bce0ecc18b830b00623c84170805909e623f47db821d185e09b405886430c8e1d2439c862f0da6335430f8eef193d187e02c835506b60dc427c8c9c89e70bd41ed848f092202542f383b3062e0c2c1d08fc9196a13cc1b88d370d9d054630f815107960f4468e41518c3e09ac0b9808900b202c432387390caa05448288693983203cc0918131197d13ce02c835506f632fa10dc37706a9054630f826b02e62f840a884f302aa05cc135808900b202c432387390caa086c33cc059182e03cc0918131194d086e049826b00b202c432387390caa190c3a4869305c2179c5e380c51dde306c0fa8679177a086a33cc6470e7219e432187490c5e) (ReplayFast.packedGroup 6 0x33345bf80248437034c06d821a804b0bd401280f501b2034c06d83ad0b3a16542f38ccd19e234bc10d82d50c122b5469485350ab634745698f2107b60bec28843ad81ea036c06980d901a2009417a8ccd19e22f6c10d827305aa023c3fd83a7019d05362d08595058605320b1c27f05f9053683d906e82470b541558a5481eb408c17a80f504de048c1e1814d02c605341e183cd07a60bee6948d1d182a123a0a6c3c3078e0f2c1e28bd31f12123c6288c151a19048e0a6812302e6306c6224123829a048c7d98c6c82c70bec7bb412398e2053407a826f20a20094044805902460bec32680b10c8e1ce432a8cf10c66138a091c12302c60eb4678860907650eb6697816387c234420a6c0f504de018c01282f5075a058c62280e9019e05343ff416382c603d417a826f05f9138e137905100c6009417a85e70766123c60b8c1509c60b5456a87ff0a6a342c68644e380b21a4a1d9c5e71a2a330469c8f2105aa192c690416382c63ddc1d680f504de4144031802505ea31446768cb705aa319c3ff8bd686170ddc17a8059091e124436741639eee0eb407a826f00c60bd42f8816318ca03a406782f1811e02541de416381ea09bc1d685e70ade13ac8288063004a022417a8059061603a406780950ffe058c17880b086170ddc1a980250112016403385e70616317405882d502c61ffc55b83b306620e621d6cf77074f0f841f1903a861731941318c5c82c7191c39c86d30c8a1d2c331906d20fa187c67740f585ea3ec407a40f784c23e4a07ac30b19e20c2c01282f50b4216542f380f5078603dc27181631a223c841618fa31a5e4034155855d1521058e1ea8d2e81ef179c07b906b1a720f541e88cc720e103de1e185e702a23c8469483cf1a3903d60b9830b004a022417a805901ea03dc2718c2f0162191c39c86550cf203d418580f705ea00942718c2f0856309a07bc0250b3a16541ef83e309e6048c651851109f22b4c1738b0881eb05cc1858089075a19045f781730112016418583ad0c8230bc05880f506a603dc3048d2881ef05cc0448059016219143a586dd0d0a198c01288f1074e3e2207acc2f004a0bd42ce85950a2241c407a84f910b62b4c16a86091956330207ac6450e961a143318173004a02242f38d39170223c416a819f15aa055c1048ad30c0e31dc07880f701ea087c2a984f51dca30340b18fd517c9190617a815104e601946658ca31976099c0cf8b7c875b0c2c1d68d290c67182469743a79fd60e9a1d6c1730616022402c83dd07c234746518d110622099c05886470e721b4c1ad839789e234b2185c3ad06160f0c1e383cb078a32d47c4430b86160eb40448059072e32d46178cbe86271d2c36e430b875a009417a830b07860f1c1e583c509c63e22185c173075a009404482f500b217c42f785e70626123c2718c2f01621914323874b0e72198c34286dd0caa0c2c60b867900ca3c842158c5f095a2f8407484f7812609b4067430b85ea0094271808902e6016405886470e721b4c18586430e921b842478491178d0c2e02c83770615138e2f3815104e601947908d0b09ee0b543ff431382e60eb4044805907be0f8c1ed8c2f0162191c39c86d30626327c3198ca0862702240b98059016219143a586dd0c861d2431d83db07be033406080250bce138c1bb83131a1a0eac1d38535000e2f2a271c08902e6016405886450e961b7434286630c861d2431783e307be0f6c01284e31a1a1b641d344e3811205cc02c80b10c8e1ce436986450e96198c01284e305aa40bc0ab44e3811205cc02c80b10c8e1ce436988f117c213e48258f8b20da07c464143ad804a022402c85e70c82138c5e983ad19ee326c676817500ca3c846778c5b185e02c432186450e921d2c31786dd074e324c6404c5b85ea09cc6658cf919660e3c1308cce97a7179c1e483c517a50eb6271864118b630bc83883ad17dd2f5e07480ce875b179c790808902e6016405886450e961b740128cd5071a32a45eb83ad1a6932a6044817300b202c4322874b0cc60094008815705aa32a44784cd58bce3c84322874b0dba198c32187490c5e05cc012808900b2335467a82d502ae000c037812b19f60eb61d6908099f70bd46688c7699eb179c7908bd78c8a1d2c36e802501122f5c4784cd58c8a1d2c33186430e9218bc0b9802501120bd402c8007002201bc0388157025607c416a907519a303a40c64cab84da332a62dc02505ea179c0a882730ade019479084eb1996316c6688cab192a0e3c16a8363156d33460b980250112016413380b10c8a1d2c36e8ccf071e0e9c6914ccf80b2318a648c0590162190c3a4862f00e200140e74c5b82e6022402c8007192232ac1c78c9518b6098c0584ccb8bce024c10c8cc9851a033a62dc2f500b2190c3a4862f0dc201bc1f8812b0922316c074818e9923004c0b9808900b2099c05881cf0c8a07e40f8874b1a46324433186851fd641da271c64109c633b41f08f7699030164003907300e12f5e30483a71a41138e3208059004a2f5c1e1808902e630bc0588c8120e22fbc271838d195318246984c818c8a1d2c342866302e602247c488f11fd632025f7cca90c1232b2271cbef09c53206322874b0dba0f0c0128089074e3e22271c5e71e4219143a586dd004a138c47882d506be2ada271c1730786033406080250112)) (q (ReplayFast.packedGroup 6 0x23c05044e98b6e13a2273c5b709cd10962dc8424884316e4210441d8b721072211c5b90845151e2f3854a8a67179c2a7452b8bce151a03fc06100fd13d62da85e289e716d42f04159812205620aec09102b901ee1d0807a89c717247b0448780923bc222ec0631d8511560128ba887df00945d143b3804a2e821d2c02517290c2e0128b8e85eb00945d842a9898600ca112c21f1fa9086e0b9805d055640a20a6c7050d7101ee01a9019006a0be42d0859500f60afa091c0491e4501ee01a8fb304e20bf405e80c3016e01ec01a827105fa02dc06180bd0be216842ce859f024605340228f970bbe01fc09f81b3020600cc19883b8829b00d413882fd016e0a3c7d9821a824700d47d9822480f70aa4091801d044a053403d421b8be6094c0248f23029b04fc8094015802a188c33e41238bce2492058c025173100d601a80998b2a167c7ca8185085d00d604c90510162312417a830b188e017c1e68123186630ec6208c3f004a2e2407290511872098c7ec80630282055403d8c35006a01141108bbf181e03540bb80f4824702c404c80251712018c0738c33029a011403d8141187d02c60918cd902460264058802517360394031814100f6011c022903717f9048e81180b10132414403185f30b42165407483a50b1a0ecc09183ef08aa094c022807b02820af4675821b19bd1156074843384de0a3a091c2d504de41447ec8063004a179c5d18bb3024614d40c0880d1a162e841888025176614d41e880e904de0a3c10f820d0d161c1436f83a887df055403185a10b2a0af47c143b3813202c4828802517260ecc023804517ee05845e643b3804a41445c980e900c601ec0a08cb0874f06840e643a581320c2c7b840b1a04602c47bb439786c610c2058cc6518d2026413785e7072e0f8c2b784eb061641447ec822501ce0e94147821f1826098c1d380b118da319c63a80d706220dd45e183570bbe1b4462c874b033a1a1480e40b184c6087c1d281730162190c32287490e961b84342901d000a067407a83b307da319c1ba8c748767321c1238bda874f0c2c02d805f18450e961e68c8c872f3ddc04c903b06170f8462842fb80c2012403f421b8bce0b5417d4123804a048a10cc0930be6179c7dd821884130604217415f8c9202c204cc099204505560248ef682a324a44954099813205447c3814d030217c41dc8051044a0e4c77841518132032c0a88f76829b17c41de4099813217c415483bc824718245d640f59fa2026a04cc09901ea057c62040f582e605c460f40999fb2009409182f501ea02645cd8cd918ca039c0a0818c813316842ca82c30436179c16a809919423094692805d033e03cc1558a5d0ab6423c0ee40998b421654161821b05aa055407380990bce0c2c16a85e705560534819409985aa179c3e887d714aa29741d1814d0a6a0e940798cad033e10ac09486570e5218843448015041200d404c821f01422f92185ccad05f714d48194155804a179c5c88b870c322eca07ac12305ea16842ca82c3043632cc65c8c951832331415583d101ea10ac0128b9301ce01842f88cbb01ae2f3402283b9072601fa07accc516f216742ca85e7196e144407a8a5b151e2a84169845d08aa1814299852b1dc9048e012827302462e2403080e702aa0f8417d80ce824709cc2f8839702aa01941f08ca704e617c409180e70615048e2d08595058600945c88b871736121c091439784e600942f88b9300c2039c0aa83e10617327406741558b2a167c0aa843485eb3bac2194225804a2e3210dc21b04c6098464d421b843632ca0aac3e302a100960aa802482bf05dc607414d829a30c2012c0252045056e0458fde804b00947bb414d8a6a306207accc509f23252012c02505ea057c1d382fb044a03d401282f518a20fcc623828d02b503d607a814c844b0d4c112815085f717c41784225804a0bd41f980e9051a056c619421b84ce325207ac02505ea03d40afcf95188103d601282f502be089407a802505ea0c2c10d8c511f2a311a10dc5e7044a03d42f881511e42327411280f502a2019418582730436098c04582f500b20fbc06782fb17a603a405886430e921b8411283ed071e31d2185c22501ea086c131808b00b20d4c1e3837702a20c2c17d8c62844b009417a80db02bf3e5462540f5804a0f8c17d83e107ba0f0c06380c10436098c04582f500b202c432387390caa08941cb80f51896057c61380ed01f241fc6034397804a0bd402c8c4702be308c01680ed01f2300c0968121054e411a07ac02505ea016407a8c4902be309407680f920fe3012112c21b0116098c1f182fb0786016405886450e9618741f083dd01820ecc1128ca3072e34721d9c08b004a194417a8059188e327c686815f033e0e9407680f9002a00e46014225804a0f8c17d83dd0786030417a80f5189232840af8c2501da089210dc02505ea086c8288f9518710eb67dc862e8437086c139802505ea0eb40a8806506a6332c7e48cbb18723254661808d078a0244133838f1a160bec66743ad843609cc06083dd07c60f8427183ad07660bec1338397811a0f0c02c80b10c8e1ce436980f5072e3fc21d6c02505ea179c62383ad196d138e01282f50bce30dc1d68c948767009417a85e7189232e41d6cfef02bd0bee0bb817b185503d60468377199d009607a80d901b6) (ReplayFast.packedGroup 6 0x12c426e4c87859e172c0bf8c86991b36bc0988d94990f065430a82c709e5320e032842c990303846d643ad875a0d6234ac5350d2931de029811898eb140c0f64c71a06a0fb2636c6890c6531a606d83c518b1319e0498277019d31962a48f2098bf036c1c6806e98bb03bc0798d9698b71afc1824c5980b63eaa629c0570065314625f85d10b5130fe1ec8c3e98973cdc3604c4585de3b24768860e988311d43004bc788ea107208ec0f91ef1045e08e801b022d21de19f8f2a8b1b09e42c6478d8f1a21dc3098bc6987f0c741b44bc78f1a1b2c43b487185261a4414f485d8cfa18ca3e2c47f08d212623c6c85d0e7a313c3e2878d10e114ee2a8853a8f8b1f1439e885d90ba19b45e3485d88da2172612c2e705b5219e2ac860a90830d2421147c58f8a21042de8c2510ce110c7a44c3b84fa15ba427c5d308691f1661288670f8a16f47a48439109e30d61a18c3387fa1082618c0e9094606047804c2f8c2e12b2615c475184f0ff420f4c258f8a11dc5fe8c23108210f442783490849308e23b833f07720e54795835f06ba12dc572478d8a421e323e2c7c510b9307e1a484e68f8b11b40828089010e05ac42e81050112023433787c50cd5306e2e982bc8f8b3d0479b84650b0e1f1260cc4b70a55305e3388632982b174c2174c1386863caa607c4bb006530362fc8572980f11fc2314c058cfa1d147a44c038dfa1bb42094bfd8b7a3d22385c7090e161bac39f84130afe3d223e2c2a10f892fde25d84b900652fbe1458cc8976711ac5d94be5a0a60c125f0c10d02d519e633c862097b740243354bd78e9a0a5480482dc97a70a5416e42178346085a29dc08d011614ea5e6d0411e912f2e2388bc78112021c0b44bbf977e1bf25e1c6b1177f1cfc7a4453b896214ea5d9c3f708c92ec613b902c975b017436b8ff91f363ff400581d69753023c07080ce9747006c0e44ba18bfe0ee25cdcae5062e3bd25ccc357075b0eb403843cf80b60f3c78a81288c773f4c31d4b958b6e07325c9c03d01b208041c48070972312f42954b8f807a0dc41ab83ad00dd12ae0108f78894b12ac2fb84a4971b03e45c4c17d1ef12e1e7fb86588d2b088434a46f584c2067c16a82ab0de90aa626282a89703131c2d44b7f83e203da190c0c903190c7e190831f0b512df623b83b884370aac10d8fa503a92dee1fe841c96f33d841684b0996f6083a37ac6f5041d2a861388f3c9523066c7fa8f9d03a92976138828e92570e3403786390c8e0fc2494c0e70e91249625b8f2a8e93011c3a4473984c2067c045805d0e7123d6139828e91e311e430047fb830e1fea42dc4bd0a9520361fe86aa8ac7158c06747ff84b613bc2af47fb84fe3bfa3aec4b70a951d6614a82d68eaf178c31482d68eab11e420f47538c5e3f4c3964751853e1a6c35f83028e9f092c300474b8bf215ea39cd03f1f361ce23a4c13f1f7d1d06343817101e60b0239cc45303a91cde1f08735862a0da238bc0d9071a1c5a398c0491f7d1bd637a86868e5f0c341ab472d82e203cc807472b84fe1ca61f080ce8e4f3c2c26e4725862a0d4234ac259033a1a5410547218bda1c7e35183048e3b11dc0c9431b86360c642d4471b80da1c667cf86068e2f0f2c1f6470f84fe0bfa386c62f1fa6403a383c0e50e0b04ec37fc0471f7d1bde33d8f1302511bd680b80f68ddf174c16142c19fc604a215dc2bb0b360b02373c0f3025103d604380f4839f01740e746e18b82409236fc3f91e5d1b760b888f48c37017c30d46db81164072215c26708550f3e1e78ff08db316d478d46d380a63c7a367c3c720f914de043853680e30164038406d80b201b2039c05900e501be02c806e80eb016403a44db8b5e136a26ec5af09b9075602e81d48137021c04d420b8116082a0abc08902ad0d5e02f8356875302341d4435580be0d521adc05f06b50d6602f835883b301740ec41dd80ba07720ebc05d03ad076e02e81da8253016c094412580b60492093c05b024d048602d8120875702341d542a38b660a8a150c5b305410a962d982a4882f16c420b44158b621052209c5b108250a7e2d9829e841f022c10745d98b5a17622eec5ad0bb910462d88410841b022c10644df8b5e137a26bc5af09ad13662d784d88d9716d478146c78e821cd2362c7410e391aa63a086a88cbf1d0432f46bb8e821c5a311c7510c451a3e3a8868e8cdb1d4433646b98e92314a35ac7490db51a8e36386c48d271b1c35a46918d8e1a8a345c6c70d2119ce36386728d131c3c38646858e1e1bfa33ec70f0ddd19c638786708cf31cbc39246638e5e1c7a32bc72f0e3118763ae861c8cab1d7438d46518d761cb2326c6bb0e41192e35d87068c931aec37b46478d761b9a322c7050e55190e39486f48c831d2c36545ed8eb217b2319c7570bd9188e3a785ec8c431d542f6461f8ea617b22c4c7370b11187639885888aaf1c9c2ab461985aa05cc13182f681ef017407b460781e6016c7e2460581be01147df45e580c6411a2f1c5b3206117860498f328b9316d42f245a18b6a3be22c6c0931e4d13962db84e48a9f018c76c41e580c607922a4c5e70a9107b603181ec83d3018c0f441e780c6079a0f5c06303d50876049821c842b024c10a42178126085a2a6c0931dc5107e2dc841e8a97179c2a6436980ca0da203ec06100f9020e03080828143)))) (q (q (q (ReplayFast.packedGroup 6 0x32c61378f3282eb05d47784ca38b7234da649c3d5196131d61388ca298ab11a46034c498c2e15ea36dc2630db5311e2d68ed4818f30ac0634c398aa2324a61bc27d18e91c3e1748f588b2b061c387453781a614da012c0251e0d144604485e7011a31247908c47011630e48288c371f6e31542ce85950a213b7e0228ede8a9b09d42a6506789f2186a82ec08901162f4a288c4f90a221e32825c1bf0469411e08282a4a07f06840f2503b881e043a81bc02d003607325ccc1a103d107665cc81d8a06b16942865033896e1392818c0d90c3540be2d382be8c372e6430d502d87c640ae0c3848e9dcb067c772502980a6046a812ce991d4a14d47404cc9999238ca80ec0e909491c761bb871ca033174425a8506a02728840868b22a01b174c15f50079f4a049a802c19b04ce075208ec18502393eb606b83cb01e93dae2368f6a9d7313040194eaf89860ec42954d83803e04526b6c5cf0a0d359e02880a089af16fc25784d70bb1358e25785130bb21ccc39e4d5b88d60fdc2084d538c163b447a447bb820a30aa1d9c7bb0765353e238849c9a8b1a243614d3d8b32169c1614b9581de403a426c179201d0ece6a283b28e3b1c741c183891d711c76755838f1d5d143e032801700462e5463f43b38a1e01940308d8700c201946a780c3016a04bc426840f1af6356c38e806100ca2e7c1d98d3d0c02065c2508c829a7b018403280c3004240146a9806100ca353c00b80631ac602d404481611a7a0ed40508d831b0a090c12483c51ada359c06e8fac909b018403280c30042354c0828fdd109a054c3fa4d5b80c201946ad500580c201946a780c3004205c46a9cf791aa5400e2d184229acf096c1308d66886b173c21a4ff78456026a325c4890c96196a7f2c69105493f6623d8c829e33176474dcf6705411eee03280610f763c6474d83731b191eee1bd87ba9d3701940308f191b211eee1bb837d1d79143e3dd84771fb23fdc1bd83770a1e1eec30b8fe51d353fee0cf81ce89bf1a7c26f4ff79fb235160328d449fb709847ed4a9183e22a427f5c2051d893f663dd850f1fb2185c7f54ff58eb6313a7f5c4771fcb12b409e8fc49fb301940308d711aea0dcc6b943ef87fa2f1a03dc07b07dd33c62358cf08f773f647fa8f9710d63fac43285190f753f667ec850e90030b9c4004fd588f22dea75dc58105411eee7fa8f9710d63e343dd85d3189e1f846a3c73d0d3634126a2cd45071a0e3c75d4d459d6e0e4475c450f9a8e0184032850f1a89351e7f28d4690c73f544314d4780c235241b98d469feb1244063c0c701860194247842c9fe712c42a884d89fe312d42724fef8b46165c2184fed84ce33927f5c5cf1f193f961be837b1c15381e34d82a48a1f381c1c88e048a17143c2cb850a9fbb11e46134fd98042005c08d484187fa11e44204fd58b9e3dc27e8c5bd0c153f261738f689f8b008400b81149f7705c47d644ab818612aa7d5c73d1f471a6c14f4d119a2217727cfc69d20792e66009800517312e3e234862c8ea30a4c3a8430d861a2e3a7cec06508613e6634f829e9f2f172c7b04f938b963e3603283fd0861384670880611ab138466f0812d1c211bde37b81dc9f17008400b81189f130ba47ac8f8786063e0e35187648f6f1a6c15047678f6e1d9a7baccdf207939660fa81f11cb13dc60328063096a1432799cfbf1e5f00740f240078c6a1b541bb8355000e01ba793c5d3063d3c7e12d81ce8c37186c0eb4f1b8b46169c0d94f03833609a40eb40df808a037c03e4eff87c20da2299c4bd0a653be60d581e49de3116c0ab46e782e21b9a777c0e101413bae20183250b513b9e00e81149dcb09840ee4ee382ee04a276fc0df00fd1a36105868d0ca2157a76cc34f00a6139a761cbe50bb937366e68107021a23b26e6c8a7021228b23b3c76f021a1d9a3dbc109020e1eda69cc06303ce00a406744d78e7a1c5426b46f988c205a637c81689a6f0ff42e985a89a6b011c0404d318962135a677c57f0b0233ba697c17f18cd163625b875d0b1a14aa696c4b51e5534a6234847f08bd349619a8347006508de2aa81bb050608da691c2e90609216e04a809310b533e62d98cf89a43398c73785351cf1347e25a8d1d86c6143268dc5ad088611c45e64d19821a1f3a636cc6d0931345623b82f08b13162433e84109a231cf434d903c9a1b0a8434887471e91342e0478019012600a40e682528d3f195c34f4d098526041c1504d0585260a82680c5cf072d33f62d682ef1da933ee43987890a261e3a439c51b0a4221ca67ccf090bc533de39e869b0bc533d625884d899e30fdc2094cef882633ae1508cdf8d221bc266ac47b08c1333e310865709ad333625a85a89997094c33cc0190052073229cc6790a71332670181611b9932fe3488cbe8c5718ac3a34cc7852a3d2a662c47f08c1330e01b806f205614da158c5c1052e0b8c15846c78d8e1d82660c85d082132fe3a385d8997709d40d481e6997309bc65942318b661a6c3118231054906c62a982070e9a402416b41af835e06c42d44cb78df61c2424c4cb58116096481f4cb38342079a658c4f906b132b61008e769957099c0bd8ffc995304c40934ca78b861832651c0e902fe033a650c0e9193f06040674c9d84da08e40d182148e6303943984c9b809201f23adc75b0e75325676f85d89927) (ReplayFast.packedGroup 6 0x18328e8c293083e04147a55171a2e213628e7c5cf0b523ae625f8eb8a3830cf41dc46bb8aa216bc0df861f1e6e1aec8e051cd888222228e5c337084547262c3846089bb155426e4bcd8b5e2f3289ec4b10aa244f27ccc80d14191d6e2de875a98733e6461c44dd8b5e06fc30f86bb1e6e0a9414f81050b0a1374211513d8a4244f28e3c0dd07d92f360df8bcca38b148449751c381ba097c800497d8a2614844be51c19872103c15251bf8aaa15444e851bd8df61182119c283046546ee2bf8ed689bb0ca426e51b99e9e444a8dbc5b30c5a16047a544f3858a13ca8dac1bb10f933d67cc8cf4a3670c148d8cc4b054146be152869b0cb91ca60328728a35b0ca45bd51ab8b5e43ca8d4c42f08620f7c2474ed39da63d228d3c44516510c9e201835d064d41062d69040a34b100c2d451a39e8211828d0cd251e5513d616284f4a33f12d48cb519d84fa07928cdc363073946661498f4aa32f0d8c6b64497892e3d228cac3f71dad33362db8ccc979b17b4348829f0b022f328c9c3f71989463e8c785190a36257221dc43b11fd464621c843d0882237a8c7cb250a4a25ba8c6c5c10b7e2a1221dc43b087e2cda8c5ca9b086e29f28c4c2930b820aba8c2d18515f5461e14183029e673ccc5138a45086e28ca799d1871e66110c50d5187943e10f4515518588862baa8c1ca81087a29d247fc8ff11ce10dc479476d87661db281dc5ad207531a60468c689e9716cc7a55181852216f46864e9b9d36313a828d05108c1434e1fa858721a53e1e7c3860ca2ff06e414f50d3a1a6108a8bec1a7039145ee0dc9112a2f3170487e51778d7e0c228bac22b054945ce6278ee10e7a16147d151718b023e628b7d0a90bb945b61708626a2d704146134c178b66305a8b4c47102cd45962aa9164921706fc0de890aa2cf041c8575165837e21c28b1c5d1098216a2897c5b3225d458623c841ca2bf06fc0de8910a2bb11c42368b6080d701ac09c515b88e211b451a50858b5a42128acc2931a19455e2d68bcca2ab147c4a649d78aa6275a8a9c5f90af11ab63568f48a10b43f430f85812109454625d81c509c9453e0dc897aa273154489c4f5b87ba15da249c2e921ae124c7ad514d80ae014c21148718b6621c28a5c1bf2265452623684711681189e31385d8a28f15648875145892e17723a8c2e90ea132562a88c951a61450e2aa8622920f06fc0de89069e173c2c69851418a3625d289fc3f7198144f60dd8ee0a27710e454a51398aa626f289bc6170ae543e682a90f8a26b166c2d28506a26706e44b651318e7a041c7034cb181ce32c2675cceb082d44be319867102d944b600e85e48cab195439d512b8aa2154c4ca5129964214944b54c0f89d213941a68c0e9a37154c2de8d1aa24f06f4484512588e22bea7b2cf650aed415682a857aa0c7418c2bd512389c62902666c5d3199933062d88cc09f573eac7645121821a0a942398f098b623c22881c5bf2205447e2ac911aa23b0a4c794511b850215da88cc26f01ce0a3a88bc43921f944560df911385260a7a7f2cfe50bd921c643885eca22310e487f51078526441a887c2810ae944361748720a2170a0412650af85d242ba884c4392169441e0da829ea20b025c12a51038a261762880d051082943fe08690b4a1fb16cc5e6485d90ba105a85accef216943ee1ca804b073943e61ee856ea1ef3da438fc71f0ec943d650484e8a1e712c42a890f19e1613627d5c2931f5543be13f8578a1db12d4875c5cf0b5143a68618ae4a1cf40f4150829314b1439629285191301438e8548f48a1b711e486d50e18afe183a796c4991e5a175a86fc5ad0b5e292286ec2e32115436e1a4841ca1b30ecc42348178766205a86bc2e9211521161d98844a1ab054c5e94d459a8a0c22869c105054143462018032a19f0a0418450cda09a3d22865c2d118f543262e282e90c19431e0868f668c5318a43ac4cc78b66331a862c4770c2e128a79fc2e7189e3cfc3ac4f67a07a3d9c62750c187ba09e48604e2d82a638b2192cae5064a0c5c79550c387ba15ca860c21d00622b92843d0870ec142fe2028032a17b10e421e8b34a177341485ccf4f0c1942de19f8d2ca16b3d24835c73d0d361bac83550b38d121272858cfab0bb942be34e8d04a15b1cf42ec4ebb8c46187c39e8f371d761762775c3dd1dd62b92855c85d082942a6703873ca14f0fdc69450a5880a16a2851c405109d42862028102a13f11fc7fa509d80ae07325b5cb6b16e9426e6828c4b06112dae23f8b6a98c7037463150998612414c2ec4bbf8b7a2efa2edc1090bb5425e00f81cca12b2f4c31485e2a1272fbc12a475b8eb63d22848c4b30ab614f2847c0c50065351e6a38ec8a11b0a4c0868e9b1d91422e5f28ec8a1130d340e384e6a10f1cfc62750859e6e0a82841c5ad0b6228ca840c17d019d41fe311873d189d1ece1d987b2a0fb10dc21c8b3aa0f716f47705079821a0a9283bcf39054941d6086841719be0a92839c1a904ea0872838c0f9023541be13c8578915722ac306506b882641462c382a0a08316f45e6503ba08217727fbc17d03253ede1648ce29e6710dc21c8a269e0f10e421d88ac8df311b437c4c458b8a3112778c0412075135e28984d6800f036c0034ed581ba0a22655c05d19550f3e0bc83ce8437099c10d4d3781d2064a01fc03f1fed)) (q (ReplayFast.packedGroup 6 0x2922955d2ab13ea06e44d152ab837a06ec4c3517d809245f2954c20100e94a9e01d806e83d707ac0f382b703554a960168114842715b41098548835f06bc10a435786220f341ab52a3806e01ba7c8c29705b136e604580891b713b5612f8f911da91bd66d28d951b2e367437a8d9e853b00c4017829c8513096414452a180923cac0e64f03835209d40f2464d808e0462293cb6d16a210e45bb41cf89de3c0c33f864d0a4d004e0068013039d13f628984fca2e704147b35171a2e615f48b8529f821a11cc85a501f878a0fb2286c3630b9e12d46968ff1068e407c28646158c2a1b2a94ec4bf06ca1432363c6c70c1d4a6e2d3859b085d4a6625e8508a52f1014218529588da188a949c057242d355606c80dd1aa940c612d9030a52310a421381ae89530164254528f8126023c1278770a50f05e45ca5285812609d40674fd9879a0c441aa4f4f82f204a2428c4b70a911f2e94286be8edf036403845cb8c6a01ba2ddc46f2211065e94382c2818f172c0cb87870b761f2c22384390042005c2e98851022a031c3b7485180c20b240a448239e9e40f23e5c7cb1fb2174c3f390af10460434428528d8e1e3e0c90d45bb8b763f647cb80c50186174c3f382ff05d20b247474fd98b9620ba2ddcfd90f0e16ec7a4928b8e8a1a247b65289874214aa943c2e10eb54a16357886490d704346824865852a0b62431c297055d208e2e5880d21b1200608d81428d5b11bc21c86ac882f11cc20b47e18b4a165c15f47878f0e1f847cb886a8fc31f844328c8308f63fd440088228fc31f8429088628fc30194031850b0ab2311c17092850fc20ba4411528580ca018c2e8918b0b4a0b0a8e0c3431a5940162818f6e802b066c00a9004800f0f1c0034ed584be3b528a4c4792381430623991489a63150c86040d58aa234c201fc0d5007d437e2d990dea507173430a84f2a5033c8401a4f578b5a3d5a6b1c5af1ac53f8602d8fe0a2ef0e0c01e806e9f7702247dd5175a2ea08be117823122ed45d6311861f0d7e3cdc8ba8308a28716bc8a1485d8b62217293fc10d207946f60a991bc9e8f3dac79ccf3920792f965f285d8882711b41fb810908263d1c7b551b184e6328285ed1b12435418e83185729c3742f45938443169935d66fd8d75025a386a93ec47f1eb149ee0258080a4f3023c04a83bea4ef30fc1dc5275886249ce90e842ea4e3481c908526f982a49b62d38c1aa4d70a54173869ca4d30d9c933c5671ad949962b48576a4c716642cd8102a4c30d24795525f89720cec795513f88d644fa92ec2e713f9423e05f908ea4b73ecc01a52598b4a165c15e48af85ce22ba92bc18705f9495618a9206a31717442865183a306462a929d0730a1215842b4821ca4a30ba44f451a58ba6469275fcebf0af1493e5158d5b146948de12982550516087285cc2e72172178a7f4c565246e15e21d2cfe90749493614a923c989706e4625524b86760ffc21152498ac21522923c5810c1d49161108758a48708143ac50a58b9e4292920c2e71895461e1739186a47f3afc2bb5217812a485a91ec2e705b148ee09f82d0a47302cc05f828ea09b41345fe523784da09cc2a45235896e3fc42b08c9d0a9148ce1368214a463015c795522fa31e10e421e8b33245b146c4af48f59d7e23d25d1c02d1745485e18b80329c27384c55c843d1589384e21c92169bc7384c6f1522b8872230a709ce131abb04b46ae522984ee0872913c47f210d48965de8034a307460c221920a8d3b1a7414f44598d5e1ccc22c82d8a10716cc8415223a01a306c910c27b03cd487e13f856ea43b0f7c1b4521b85ce0c12625d1871896178a907c4b71832152c0d1920ea4333bfc2bb4e9f9d3e1824751520b94e229d421c8a7ca3e7174490385a891ff47cc47f4e5985ce29420a8d20b02a135ae6b58d5f1cb2395290bc443156948560dc85e2a4272c0c1738acc9ae30dd41c78d70a423174c852520f8a96159410a520d938a10e44e15207853248328f2c063018a4792760c9c913be10dc4e94ebf817202ec2b74d6ba40e35aa754cec11d52182475f520d853600ca905c2e905de24f2904c3b30efd3dbe13e81e69da73dbc01a48df91be23742238b2091bf110421c88de9d0b16f47694e399d0a3aa416a8e38a34f182c30885c315ce0b9c58d4d538b7a354a47fcab305de29ba21dc43b11fe469c5a7520783f607bc6b04e899aee3a240fa8e76a40b3494901c5d3080a0a6c2d451fb8c1a47ec3054931926211fc49952018a3224628ffcc15085a100c1b451fda05a1bba8fdd0c905ce295c23f8a5496e718446538b6908fe2dca455c2e711560b6a5ebc5b317ad462e8c58a88a3f310e45295185a30a2bdc5818437162546168c2843d08722bba8fbc2e705ad35ae7338e591ad50a7614e831aa3eb2a9c1778a62a3e70ba41738a5ea3e32c3423f8b12a3df1aa43b051ed81f603f42d451eba3c6399c0fc8d6a8c53178c1738628a3d30a541498a5690cb1e1c28d8864a3cf33dc62751b9a37243228f2c0c305fa0aea8f1c1f704023582843d0871fa1102e2de85af192a102c83f43af9dfa2e6c1d78f04a3c322842248a1aa3470fdc23591a2a3bf173c28444df89be0a7a8eec39d21f63efa8edc1bf22e5476616882bea3af09c417f51d58ba2142226bc32909ad449e0df9126a347468c3a651d39f06) (ReplayFast.packedGroup 6 0x20a440387c10f12006401481cd0f0a023c04982e718961e74127828102a61f2c18148098fe642dc404482b905642dc40d485985ce3ba241bc0bd0166064a3c2c2f1259621646f788370a4a1e12965c2f10a421e1293cc10d259538d671a82f0a34711c42368d1510ad3e0e23c834924f120f6178883d0a421e0267dccfb05e138d641485210ef938a67c1870e9b8b0d0c5bd48678b86219a178cdc508f20bc26f7c095011e0cfc1dd4dc59a2a030405e8dc5091e37bc9818597085d37be2d193029b8b3e5c68a887910de030405e8861091e215423f85b1012a02446e2881502a638d429891a29b8b023c0138019012602447148dc502c2046c6f7531184c63f82299c095012614ca987c4710e414c360968df4a17b0a5485e530b8bf21b2a79dc5f71e754c262f1869b0d7e18a482782d506054c1e7fc8fd8a06b166c81a53059b36134c6d35303812a024c2a553018bfe17e419f83c109d24bfe504857aa5fb14840de90a9a152313a801c4790692400c60f52fb88e211cc56252c98bd6148496452f988da11cc56152f588da11c456752f188e211b458252ef812602543ae51d38976071460f50f385ce424e8e9921a9f3b11c43114f0785ce358e3e5921a98e717ec2fa84ac975f2ebc6398d2a9a1f0e241c7837d19fe4bbc6874d17885e0f7c2184c7386ee345a206c17f18350b4e4398ce7081a31cc16982091a6d346638a8cd39f46161426d45ab86be10c2169cc7305a605042d5812b10e616d45d78c2d19a600e407780d900de18bc7e98f07024916ae2068c7305a621cc2c585b50b7216441b583b31e660824218842f07be16ac0a08baf071a34aa479c0ef024916ae08285fd028e039476f8d6300fe31ec00c804b19b6103c84988f2881b162c2c8842f08f6103443985b70b6a16e497892f90b562d548f38ac68b5721cc1698c730312062c7ce840d0b161644217843107be11ec97892f90b5645c497a847b0b1e17d42dc908725a215643fc80cf1fd215e45f791be8b5721cc1698c730312062c7ce840d0b161644217843107be11ec97892f90b6a16e42c785f50b5634645a380cf08da43cc7f48b58a5f316dc2da85b925f22d540de8972a5f316dc2dc92f5037a2bf47fa92f785ce2b1a97ac5b9129e3fd4979c2e712814bc6086840ca4bb170465f9112881b21cc2da840d237b0b24673440d98e60b4c7ce818b031221cc2c58591085e11ec2da85b924ba283c50c8a1108121034627873d237a27ea92ec5b50b161644217843107be16dc2c785f50b72497468c8a331492033c20792f1060a1afc38a80d51fd22932978c5b505ce282a92ec58b0b2210bc23d85b924ba3fd417389fea4bb162c2c8842f08f610c41ef843d24ba0d8c62787470d46162c2c985f506120c1414082e1058634e413e8578a4bb49747fa514f923e28fc0dd89929217242c8a789daa297161414f4f07854e0b22479cf070b6e16e447989089e0f16dc2dc914a98e721cc6394d638b6e01240e681a3039617f476f848704a123ce0de89cc85a721cc63982d301ca08240c642d390e60b4c0998bae85a70b4c2da85b9072f23cc08688ac85a721cc2db85b50b724bcc4508f07114e2294204840d087a227c97885bd08f6228c1cb88a9189e3fd46b1873d0df6226c1698460a5e721cc979810d0b72221496888c2a5e716dc2dc8dcca5e317ec2fa84a2a5df015c96e52ed821a2c82975c17717294ba606d9176a5cf0ba45f252e58312123425349018b6a16e44808b289e1715447854be58b822f9283ec10d169d2dc65aa907d16e12cc621e92e496472cc483e8b22a5cb110c5a452e3a0aa12b42bd848b19414b762db85b90e4908262c58591041123be5a5844711dd23ee21c844111f54b6e2c58591085e06040a14d198b6a16e468c88549f3b162c2c88f9c924317ec2fa8920986346c42b94921989230c46174873a5ba21cc96d843d25ba16dc970810d12420e5c2898922a5c3043448c52db90e64b742da810d124d21ce43992dd0a2e148429192db0b6a0e5c0868a4a872f162c2c88396a5b716d4480c10d144d21ce96e85b70b6a21cc21e890090e74b742db85b510e624060868a4890e716dc2dc851b25be4b84809806525ba110428d85b70bea16d42dc83630a4e240443992db091a3c02970c5fb0b6e17d42da85b925c20d8c2518526a5c316dc2dc9012a5bf16442c58430a5bb16dc2c585b50b72164496f92e116aa146c29292dd08614b862c585b50b72164428b85210a462d5c1cb8b28a5bf16dc2c585b50b7216444b689730a3e144c4ae839712dd4b762db85b916460d8c5a852db8bf617d496cc18b09594b5e1b3842c9dab037476a52d58ba20b0a969c4bd0a914b460de91e6a59f0b8c7628303259b081488552cb88e63d2a3abc2950ead0c8e1918ae4a5774aec61352c9837a45c2938d271006546c61f191b08c570bbc2e0851b10c618ac627486383a6218a6b2c1fd03de35928edc5bd0aaa476a963c3fd258b174c21852c388fe3f42960d225062e00d295fc3fd182932562de8c94a57b30ac23a92bb80aa107295cc2ef052e0b5a924c4bd24914ade2b08b90a56b3a342788e6883b7099c0ed4a6b955e0bbc535506787aa419a959c0d300e146ee13c821c8c1711fc7678f412376182a7c1cf831a454ac62d884730c454abe4c18927037e2442956c1b90376))) (q (q (ReplayFast.packedGroup 6 0x143e09685b505a20b24153812b073208f4011828d043e0b4c65e8c29033a03bc05581210ca63ffc69b8ff702fe313436d8cf2825b0e640478023041216e41458c611256143c4948c1d03221c64248812d007617ec2fa8ce119c6128c4158ca1078e019466e4719892204b401d83c319c220ac671450f8b7208241cc892b00ce051a1ccc399179e143c5db82d317b9143e2da904317810e661cc80db107a2eac2da812b05a216e428743998b6a16e41cc812b05a2143e08b8900873320f410f8b8517b1008e41e8b9d01b60e6442185b70cf220241458a9110b204ac0118bd522ee18e432383ed07860f241e38bdf0a1e3282011ca910bea15cc1cc88430b6e015c0e681a117922e742fd83bd0046216409580db0cf220241ee8be30e3231d40fc8bbb02de3fb45e84b9d907a2e725d5c21f19852e761cc8bd9152308244218a91043e2e160698cc2952316d42dc812b05a231dc480c9290266338a42cc5b505a22f3a421c399043e2f14069883d108604ac66148438b6a432a1ccc24717560e6442c836b0706210c63e4859813e091c647839900ca2eac5c28247011e202410485f5173a15cc1e491b119150e665d58b85048e019c10485b918fe0ddc6478baf07322a442db85b91202404c2908858975f0ddc1e3824700a22e762dc83ed02361b8c5f8901100722e725d5c24719092e1612380db19092026145880901a6315c2ef8bc0901320f45c285b5043e2f044048cc2974f015408d4b85848e315a548cbf11257013408d48098256202238cc5b70bfa0a345f784f7011e332a104c5b70b6a40dc4958a9105a204f462b892b0b6a2a44168813d04122e9c2dc85b70e32006c0178351125616d454882d1027a0dac16482a70256082407692a70c5e3f4c0928c108e33082401d85b515220b24153892b05a204ac09e80f9174e1c645c281ff1a0d2e9e06d8c6a8e3316d454882c9054e0b44095892b027a082407685fb0b6e16e438c8387254e18bc7e98c2f024a30b40ff84d312da260c21c897a8e3316d454882c9054e0b44095892b01f20824626883d18521c649534ba592ba10e44af4b8598861c6c6104a919256082414685b7206e31ec01d8a910042009c5f78c6107862e14095819319c612444158ce0970b16e408b4a91925616e4548812b022d2a4606582090042009c145802d125616dc81b8c7b01f230f45488c7518c12a4660e858b0b260af466b81e5192e07c40cd821a925716d454882d11256338a548c12b1256082403385b7206e03b4644803b13020a9c0a38c29015604847898635107a01cc0ff8d3281570a9c05580a702ee2a4467982b5194926062da8fb6925708240338021004e162c2c882d312524b6c68b8bee925316d41688bf8916321f408688849057036c495482985a62fe21f4c1bd12fd0826146801b07d201fc2c7858b041234742fa85730b161644281843084130a2c1f4802d0b16164c0f3820910e60afc494882a84130a2c01681e70bea0a342b985b7206e00840138829116231e42788c7f07c2033c1048c5691630a2c01681e710520a3400d8baf07d222c44c0858b0b260afc4948b8509e232941698bf2970b344c1698c00930316d41648cdd09e2325a458c02d03ce17d42b9812b0042009c2c5859107c2033c2178187116206143a48c1d192e335c61e819b03e6086a414c28b005a079c146801b07d201fc2db90370042009c2c5859125be0e4c490842f11621d2463d8cdb09a616dc2da85b91302149c0f98ca487d32e9400d882917160a345d78bcd170a0a9c09580ed0042009c2fa857323622eac1e481790242196c32383e9092a2e9a5c1c13d174e0b4c5c14bcd8b6a0b245cb4baf9f7e22ba5cec5b500de01c409581ff219522c601080270b2617d42c88f01030a040a42cd2e112b920f696f8b9d10b222c4414836b0bf617f42fa8573174a33fc687884304a620f41de4b9f85a2306a5cec8291a5522c64588387071234ca458c82910b22e92457c5b505a22e5a439c5b5237921661b5828d00fe011c025882b10b22ffc4398d0290b30dac414828d00fe011c41583851a4d20ae60582d31a6520a6414838106fe34ca414c36b10523b7c41588431a0e0e3c5ce484380a24b72415cbaf06ea0e3c5cf48298bea15cc1b585fb0b6e17f42dc828b105620a41de82530a860c5c1a8801d043920f62a1858f0b160c5496e8eff003a494a415cd070716340a414c5fb0b6e16e402b83bd062e0d42404c2d118c1201e2b0929886ab00441aa47cb8f96397473b81f11aed1f2e3e581f903e6357a3e5ce5503fe35823e0c189094d1ed68f58e888f3f22bc458479d87ee300c22f479185ce0ba452b478f85d239623c2c917120e2552279c5cd09e51df66a284988ef30ddc1b68d808ee7039c3b8c04b00fd0bc63b887910f0a0bc43c7877d1fe206d43b9879d0ef10bc617887710f22149440482f10a4a1e443b8878510561f043cf8def0f691f066f788428f3f0a547f881b50bc61a64804815324791e760a9904e8f230bc428d87710a3237bc3c0478987fa43aa3c1c2e70fe51dc617887890a421dcc17887890a42024c67d92490f221e743b8851f107a468c289879f012a2f3435d91490f051e7e04985510aaa1e84924879e8f3b38d4178821f0f1214842d68019012600a40e68cfb251e492414091a30f221de42a888588f13) (ReplayFast.packedGroup 6 0xf3c6ca4bbb8cfe095c0108027005a01b4067821d1b3e098c6d281e717761a0a33fcd9d04ce369412b806d05f9193624a864c886713bc13481f903ae19fc323843297e714d46cf4be3879609ac7fe476f83ea1dba0cac12b03292f7e13f8bb580da0bfa0edc2ab200e076a303c38f1b65086e0fc8db282eb036c404406d901236cc0ba8d9d03f236640be817f1b2a365c6d282ab191a181c10d8f13000a18d4036490581b22022036c06d01b636b2303c17d1b2a181c6cb4809824634ea0bac12302e908a65e78da482eb34ec6468d9902fe36940c08db102ea20240e741759b3205fc6d2817d1b2e05d45da81a10352366c6cf82d510fe06244a1893d08e205b433986710bda1b0c1148905219e093a0bac1231a7632346d98d3b01922ee45db8bdf03fe08046d88d9b1b46368481f8cb3056a0acc15382b71b2a36946cc817d1e7a365c62e82390c0e49246cf865305aa3ef40ba86091b563bac6da48099b5e20246d88bdf83023662404d0051b520f4c4048d94972f366c0ff8db2901305bc06481e703ca401427582a71b5236cc09383790e63196c82f83588e5700346cf835b09d632ea38ccf030116367a367c2a703c90c7603282f1019e319c13d82711b3e36746d0808b033e1cac06c8f1f063a12161c78dac886709a40fc83c307be0f646d88dad1b560e3c06d8485172d0d4e5f38da080230a9c033805f078e036c008862f20223ee47e084331b2a07646ce82b5197636941a98d9e83b30df40fc84f103b100461bb80db02564aa403a92a71b4207e46cd8d9d0342406c0088d9488670f1c69d84eb20d1004606d826f06ea0bc4031812b078e0a9c15a82b70566079c6d284eb02ee0c346d384331b364a9c3178fb91fa61b3c0088120886705dc5dc8bb7035a015c0e480ed047220246cf435382ee070a091c0291b31020e1e2830f075100a601483531b5100a60418db30052368c0a081551b3607f46d08cb1056e2de2014cdb30106018407280291b62060417883df019e09f41f98576805300a409141cf8c1236d2014c08307c200a480241239b6a020c5f986091b49020e6ce8db301ca10cc6da87191b422f7c09180831f7e366c1b5804b03e6073a38ccbdf06a636a46d981f701ca020c398836b0726366c0e7d305039d10ce6ce8db301ca1c641a98da908662f7c041873107264c142748be28e3336740308db305e209cc6ca8f3d043e0d4c6d483e1086631d418d8d9f1b4a05f40cf82ab0e32365a5f9cda304f60ad47978ef6978b0dac1c48369062a369a219c3e101ca01840498d2f04f23694067826702fa36546cb82ab0dce19647cd8bc5033610cc0ea472b85e213c42778da90e5636d25e2cbc51b352fc66da83cb01ba13ac12b8d9500b605dc5f48d9d04ea14046cf8cb50c8a2fb62af853518ca36aa5f4c17700b60aac37b8ffd1fbe405c00781dc8def002400586f697772fa45dd8d3a97d3140c6d48db301a200ec1be81ff00e218dc5f386971b420964110828697cf03a46cc445d9f722f3c2a7845d1b5213ac548ca9106b11a0e6d18fcf1b3519d62778db2886707cc6d9431b80c2039c06741c38116098c7fe41ad8636314a0ccc4f11b65010e0728c811a762f540fd803b17b900a601481a11b362eec0d4801d00fe36cc0d6839309ce4c145f183f31b4e010c6cf81990866087c0e186750d0636640bf817d1b4a1b6c6cb4433834206a400e8bbb00fe36cc0d6839309ce4c142198be39b3e366c6d0824f044207f44864bdd81b601c21a9c0e506a62f741ca808317bf05046d144518c9211425eec04b1dee368a5ecc0dd07e12f561b98dae97a344b403f468d84ca1a32191c3db06452f3e15a8da2979b0e4c3b84bc981163fea5e2c1551b452f060fb8db28fff2dcc6d9465181ba09a40fa837720cd0c7605384ef03ee3f6c33f86510ffe14d418e8daa977703946cc47ff8ffe2ebe1e58dac8dcb32046cc431d815a36b45b98da9063a0f64572852907da1ffc32286e4975736c45cec1791b29121624283f0972f02341e28c90970736546468ce496ff07ec6cd4b7389da0dd41e383591ff21b8c8e34a9186f636ba535c6091b61237e46f8d7f06ee3ac246fc36d06e2362a21dc43b11be4644224844311d524a630685bd16e524062208447169113f6881865509f922be97b8afc90b3210c53482ef1559210e17482e714b120f653582e905ce296a415c427085206aa414c82905ce1e4417491f8905347d421c874994ce0bbc55544fd895e13f23a0c1310266374a38cc7410db519361e4882a8b17008c81c450f8872043450943a79606043450c42d3936e26ec21c89c08413481c60d4023804608244578b8b1706008c5cb8209841216d41d382d102822fb41698c6e874f338c4148209841216e414687490c9a04ec630439986c2499a096c047023502ae2db83a68047008c2da812d05a20e6403382090b7224ac0a140238b6a04b416482a705a204ac1cc823d011e008c104858b0b260a34145821f027a143c0c487191f5e0b0c1f983c305a630a40558cf31a4e03bc06d8cbd1013022c988471997ea2f9c38c8f7917d11c660ce82a70c0e194c32c8fff1f361b6c404450f825a16d4168813d05920a9c1cc823d00460a3410f850f18122fd45f3819d0e3120265fd82b516fe2fca38ccd371fee05bc0bf8be919522fec3298fff0db5)) (q (ReplayFast.packedGroup 6 0x8408f8da11b5a004c6ce8263000a36a427c8027005232845ea8d3b07b623f464981f11b561b5c6cd864504722fcc2af414d9b5a00146d480131b3a19fc1318d9900522fd208fc0051b52004c6ce8d99005234ec3288dac81ef004c6ce80051b523654131867f01ee36d427c8be91b4a09c46d087ff1b5903de0098d9d1b2a098c076827f04f236946cf81770556056a009cd99005234ec07b84eb1b2a016c009826f1b42241413182751b3e022c13d8da502ee3ff47fc8005152236a207bc01304de36844828d9504f636940bb82751b3e022c5ff40139b5a00146d48d9501da00b40918d3b06ee0c0427583590daa3c4c0f282a71dc608a2006c02d0026367408f827b0d9e004c6ce811f04f636540bc80051b5203dc6cb810101fe098c076802d17722edc7a7865b20be19fc7ef808b011a00346cf8dab06b613ac83981ed0a8a0ae42d4411f9b4a00146d480ed1b2a047c7a7865b20be3f8c0098d9d02f2016c131867f1fbe070c395411f80263674153800508f603dc6cb8101005a10d40f440139b2a047c15580131b49047e0028da9023e36d427c8d9502f2098c076867f0dee3f7a009c0131b4200146d4811f1b6a13e41448d9501da09b41388d9f1b4a0aac0af8f4e823f004c6d08273023e05320ebc12b039f33446cc411f805a022c0468d9f023e36aa0a6c67f1b2a05e413180ed1fbe0a9c1558bdf1b49004e40489051b2a05e40028da904c607d40cc8012823f150c10e4013975a004c1ad40f78296498c94b8005824634ec0a684eb000a0a9c6ca82630042009c07b8d9d055636940e780a702f205c408f8db11b32365c1ef8bb118ea367c6d0819f03ea075c7e0862f03b9073e07b8d9d1b2a00141558da504c6053427581cf024634ec10d8289854e2ed210dc27104ee36846cf890503ea2f2207bc1231a76073c00282a71b2a016c01685e51e0607946d98da11b3e09ec48282011b4a05dc07b8cb505c61a5c14441cf9012086c64681ce84370f0c00282a7004e00b4036821b017236cc10081f91b420fcc6ce421b83ca086a0e7c1cf015207765fc8074839f02b46ca80ed0e1905366d6802f029a0da46ca8021004e048c69d8c8d039e02b40bb8d991b4a31d40ee8da0858305d41f641dd9a7605d41b58db318e24aa20e7c02f029a048c69d8c8d02ea0da41b58d9504c603b480781dd18d23c4c6d58635039e01d410dc21b1b390776017814d06d20dac6ca826301da32348078c591e2600042e5414d800a0a9c6ca826301da00b406680bb07860f7c1ec81ed1b6236ac6d68d9d02f202340ba82ab1b4a368c62c812b190e3662002cd9504c603b400283c307be0f646d88dab1b5a05e404681751fbd00166d6802f07460da4275826302ea36bc0918d3b0aba0b04646838d1b421964789814d1f3618d46ce806f000a07722aecdaf05823c4c646838d0c6a09aa1d1c36b07463c4c31a81231a7615746ce814d1b42323413546199726369a135c905255236ca0e7cbb9176e0f2c6da826b1e410536016814d04de073a2aec1231a760e8c78986350cb23e6c1b582630c3215746d080a9029915761b5826304361574038461983ea1dbc2aec00503a90e8e6cc80291a760b066ca80ed191a04920a6cd9500b6098c076814d04e209b46d28d9f02ee022c160867f1ff9057e7d28ee4829b0084013806d029903de013806d01ee36840af8d9d02ae0bde5f383f2839f2ebc6da850303cd057e0ab8d950556067c07b8da102ee022c02d826301da0084013806d05821a1c7fe820f0aba36d4139814d97ce033a07bcd9502ee022c02d826301da03dc6d5814d1b3a0aac1608ffd078a36b20a6c14d02af0f7c1f081cf1b6105365db8bb902ae365c07f81010a8203dc6d5808b005e00b41b48c0106d60f440a68db5054e30da07bc1571b2e040407f808b005e00b45dc8bb707b203dc6ce854106d230041b586db029b36540bb826301da3b8c32986591e263ffc0a6863505ee36640148d3b02be083c1068005050601c20afc5290aba30ec6da40f79b2a05dc13180ed033e0aac16086870d6e3e9c17b828301ee19ec7898ee282af0b84102814b02be36740ab8dab1e4214a45e086f482af03b46ca81770c32055c131808b02be3674155819f1fbe1b9c1d18b0882bf022c1318d9502ee016c102814b0cca057c7898cb50c8a00b43348db5180213ac2808bec980336540bb8bff84c603b40168fdf0db70a9c0f4466984fa140c3344665805a199461b866785364282332cdb507ae0f446d88dab18ca169479246199b2a05dc045805b04c619943338fe302be18646ce86db04fa2ebc6da4bfb9a762e4e5c98db28db70f0c6ca8021004e00b403680cf0cd2140c6da83cb0dc919a60f682a70dcd1866334814d20ca199480b819f05561b6c0ea82830c312fe62428db297eb2f548338d3a977736cc03681f703f2368418d8d3a8cff05d46d645418a0214142d44301805a079a135c02d186e14fc90142638cfe2eec114829b06022ee45db826b04c636d46cf854124212eee33f8257005a0792180c67f04ae00b40f2867f060236d4135822882532fd409443018cfe095c076802d17760f841f183dd1b5a36a46d88dab060207b41538bd51b2a3d3c5facf151fb10c065dd84eb07ba36ac1f18db107c236a412b80ed005a01b410e8d9f04c6369418083cf854e) (q (ReplayFast.packedGroup 6 0x34ec30380748013004405d80b901662eea000c01106a600040918d3b001207ec0fa80eb1b3606846ce4009802203440918d3b00b236546d2817700123ff480b8fe3001636741558121001e3b8a005c001024634ec005803b1b3601c60d08011005302e40f2400b800236546d28177024634ec02c801101a2002435c862f01723664640903f00e2366a004c0011b4a365400880b9016a0014045808d0016367c6d580091b36068c9498da701d600a43178fc1024240fc6ce412185560752075c0110172048c69d81f503ca3672014c011024634ec0ba86e4801300046ca8da5024634ec0fd80091b3a0aac3ba40098e3200066d280110052367409480eb1b4e1b94002808b1b3e06a40468dab002202d49498d9b001200041538d9500da3684038862f1fa63b8a038c1231a7607ec00880d10c0e01c2075c01106a604a40048d9502ee00443728281054e365400881231a760e0c075814d1fa6048409581570c72191c5ec84910321055e0918bfa829b048c69d862f172504a66ca8177002203440918d3b00b21ae4317814d00da04a430c8da0829b1b9400841299b2a05dc0918d3b0022034405a80b3000a2ee45db806d1b42368c15982b7014e366c01d81fb0c0e12a2053c1a1035901b65f38010805300446ca8da501a20014036842b1ef2365a008c0a71b52055c00883df175500460ad8da502ae04a40538da900ca048c69d8011005236740fa806d1b2a05c40bc8d971b6202443fd814d1b69056e0af81579b5a04a40538da900ca00440148d9d04b6048c69d81f5120a01b40ca8d9f02ae369c01e838302ea12a4317808d00163f046d581d507b2319c6d282ab1b29055e0ca8d9f012636b409480a71b52019400880291b3a096c0918d3b120a0164036831502ae3ff40468dab07b2319c0678da504f236d45f880291b3a19d43c64157832a367c0498dad014e36a4032801100da056c0ab836918ce033c6d2827917e1055e0ca8d9f00da055c7e58da482af029c0ab8da8832b36b409480a71b5200440148d9d04b6048c69d81f5120a0164036808b033e2f2465a8ffd09d6419480881751b4e0c540ad8c3f1dfe0da46d58db5019a14d476a820f05ce1ce46d2415b824634ec00880291b3a0dac0ad4175807a0e0c5ee415f82ee36520a6c31d1b6504a66d681291b6200440148d9d04b624140918d3b03ea047c6d280a71b5201941e583c51b6a36ac04a87fa82530f246d640a79b5a00440148d9d04b6048c69d81f5120a0ddc1e381990c3500a6014827d22360042014cdad00c6004414081231a7601b46d982f104020e3c06780a703ba36a45b98db503e20f8c1ee81ed1b6236ac1538b9d1b2a04a47ec800320be18e401440a79b66004414080a71b52140c2bb40a789d60f0c0918d3b071e0044482806d16e636d41ee8dab20da3fe482f86e30c722f649548491032a3662008cda1002236ca014c37717b900460918d3b05e20044275821b014e36740af8cb90cfe366c01d814d1b5213b41be8db500e20f7431780291b55053609181db1a75029e00882f100da13bc2788db51b5209cc3944011824634ec05380631b3a07e43c580a7029a004403681ce802317440328063206a0afc6d481231a7600446d6414d814e05340628bb4829b048c69d80631b3a07e433f8da504ce047a053c2f1024634ec002806d17722edc0ec80a703f207fc6ce8d9b1b460fcc80d81a1056e3f3c1e182b30cfe06b46d3814d1b52075c186414d9b4a36d41ef8a6a814f07646da82f1024634ec03681751b3a066c27b80cf1b3e029c7ed8fc10c5e053409184851a7505d611481d905e201b41f983671b5244d46d681231a760df4178800517722edc0ba82631b36406c0d085d1035a369c0fe803d20be18e45ee422985e2048c69d82291b3a057c65c8d9b0cfe098c6d481db83b636b2134c1ab03cd098e0918d3b06fa00ec1e183ac845307646da82f1024634ec0368269033613dc0678d9f014e3f6c7e0862f04c636a41ea822884c7048c69d8bc50246053469d419b84d2048c69d83c30cfe08a46d48433033e367c64e819b1b3508a61be861a83b30bc4036827303b2033a10dc1231a7607e40ff8d9d1972366a0ecc06d1b5a048c69d83dd1b560f846d4906d20be18e436b8f9b1ff202341f18db107860e3c0ba827303b2367410d81d700dd086e0918d3b000600ec6cd83cf203507660918d3b00da32ac0ec84531b4907f61e3836d0e5d07c66da83dd1b560f8c6d88bd50622023402f8175078606a46cf8259173a3ed20eecda1120a0f841ec8db51b56079c0d081a91b36367c0fe869483b7049c6d883c902ea32e46cd803b1b660e3c0ff80710c72191c1f884951b5d049e03683df024e09bc5f38d38824f36bc1c68bb9176e36844158d95191a09ac3178fd303d2079c153827b024e05dc6d2415f80da0bda0adc1f5120a40440a6cc8d00e9047e6ca8177170503de25b84e6814f34ec6ca8c8d120a36841378d9d04e236940fc82731b6a13bc05381da80533ee47ec400d8b2a3692002c0051b520034009c3c71b590036010802700da00346d880f7023e36d41f180cf0dca36640028da9002636745ea80270042047c6da800d1b6246c46d0814d005234ec0cc9030829b047c6da80131b3a00346d88021004e366401491b11a7607d46d0411f9b32053407b800d1b62) (ReplayFast.packedGroup 6 0x3d607a8c2b1f8a0f442fc85ff0c420454251802707e5104e0b981711c3d0f462ff85f90959048e09188e9021a228a07acb7f091a17fc2fc80f51efa063425642ab87a23f7a07acb7f091a3e5408b85ff0bf2087c256818d01a2039407080e91992104c6ef8dd91be6352407a825d1bd20aac0fa8b870dcd104e31f82e7082619a6083879e8827284444e8413141d18fe5d585378f3a226a07ac5fd0be6377c6ec8df31c123524000817300b6097401b8fad01ea14dc70683c70c7e38147f1882b0cd12eae083810913fd2e761e280f4972f11b40b3866f0cd63cdc7a0905097271bac6784b839eea33c25bfc5ff0bf2128a1cbc3970212041c5194b7393f6409c4f54b099e6e290a548c1ab0ddd29ae5218a4d85ce491c91e4a43874e40f450c44fd8b7e13f231dcfcb049d026e31d809a8edf17f42f9876e91df17e44774a3b929e06f457e4a31937e0b9c97d4a258b4a0e8a303c295037a181a4dfc473224924167cb82d091f72d242a88b4c91df2fbc2ba48df95fe156c58048638bfa17cc2a082c29047157c4b6480997fa0e9a3ffc9450aa225223e4c48517f91f1e79c84528f3f0434469479d821a041c461478b88de0434565478985260b8c8d9477988f638a23b7c541057d1ce61c68b848e5f027c08a40c7818e3e32395c59b08611ca64118fc88e43337c151471985ce1d6a386c2e721ed1bde5028ac715b2157c57146f59f220b5c3968fa51fb51b9617790ba8db703fc0ae46d78222044c01946cf88ea128a215c5c308551ae6235879c86eb0dd43bc46b78b721e2234fc52125a11a560fd8d6481b30364954468388e62f8233fc1f51959055e2e781568cf7039c5e8467588f2472a109c4c10425199606992a28cb300dc95946578b9e4a72328c12f250d192e03192848c8b021c6dc462187fa4af230dcced006a179c790440b8aa2102a30ccfd1234d16262d885888c0f154467a45e58796470a2e6c5552095172e0978d5c8ae311dc256456588d6464a2b1c29922c5157e23991108abb147c872454f8c962e522a2c0cb032513e62d685b31479014e0298f5e86f709bc650427984f2150c10b436f8b3240ba038c07111be0dec1b9836f1af901c603884f9070e0dfc6c244f99d560e346bd407180e23ab226fc9710a422d4a237c46f1486137c23f8a3a85ef486c82982f689eb171c43144f183ce32e425d84e489bf11bc5218f97149a137c2218439144a203451844ed8ab2421a26fc46f14864a2c5fe44d9888e354c2ac8576897f12d460f44a98b5a41fa237c46f218907562dc81d4890b414c90d446f88ee185c3e387c925c511761a48d2c80e301c475b4417821a105a229c10d08e6059a21ac5cf086110ce2a88555137d10ae259855b09f50fce618857a87db156427d43e5852a0a8a1e7c5cd09e90eb61e58c6287470af415f827b04d10db617c8e4286b73d5415743598b820d4e2d6904486430bbc4d94301837a0c0218ec2970e650c5e2d98720860316cc31085ed0cae1a44180430d8aaa06fc38a869b0603452c26c413780b6016409b42f7888e2ff2163c6a324350b0667b8bfc85732c0c27988d2856f11bc88b42b388862ff2144c1cb20c2073213ac2a90a9509ce36582c884db15c4300426b8b4a0a6c14c91a084cf049c2638f351dcd098e14a84de84b7110c1f284832289096619f84e884533da43af86af0df6472416c412987b604a2113c0b90641086e2399074841f2b941dd41ff896e1394795805720b107f607e90d083f3185c0d441f1832239220f6d2250b510776234847f196e11820edc54b076a094a0bac1bd02ea0a920ecc0490101075e30b8eda83ab185c62041cf8b663ba20d4c5e70c01066e2b2856283330d2c21041958bee0f020bac69f09b5057e20183650861056e2fc85ff25c9055e25f83650a0d05360298049028d04ce15981e11f9e4b0490881ac82530c5c5724127805e360a091c109020e28a2090c8fb11dd047e04a83db193d00160028dc91b7e08846e340eb9aea03ac6ea81331a9903ae098812f1a8102b67b78548814f363c6c986091af101c646f83831b0d01b603180a680870ff486d4013867a30ca008c5971825003e2ac8850801b441c7f8400b879205ec35c40098f3e0ba417788be800b001473f82271cb5001611582231cad000e79083ba80033664000801101d2368412e8da504b2367c12f8db504b6367405781231a76000c22e862e800700440748da1000636a4000825d1b4a096c6ce80430d05000e000825d1b4a09646cf825f1b6a096c6ce8bcf0a9d000600880d1024634ec00080090006366464083c9079600146d88db51b3a047c006400380da36840918d3b03ea36740368da10002048c69d800316fd00260088be700020a9c0048d9d015a365400880d1024634ec6d081f5191a3e82004c0110dca00160098da9024634ec1e483cb1b6236d428181268007068400880b903ce2ebc6d68db5078e140c6d44001800200246ce8003179e048c69d8f85172d000e0048d9d0002000c0958da3056a0b1a001c0031b2a05c46cb8001000a3ea2001c001001236740058d95002203440918d3b00b23e3c001803b1fc2366c153807080170014044800a8013048c69d8c8d0011002e7d48d968013002400586390c8e00446cc8c81058200446cc8c810246181c69d400b8022366464080d10246)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x630a8000829b1d0469f40019a2a0002062c51f127d000600083d080b72fdc228403795ae282c5718ae908da15448db4001806e0314000805b03160b4202dcb7f006e17e47804037800217fc2fc848d0f820b42000c5ff0bf2000424684a725361032000c14d0ba617f42f991e500020ff43108c2b07de049c22892071fde1dbc1d140018bf217fc0a6805b0946122c7ca821f022e18fc6ed808902b6350402c84ad1bf2063406d838d1efa03840748df5000237c40b9825d006e2e746fb8b9b0a5208a411f8deb041a1a1c80880eb00dd08a66f88059043e379412781fb1a6217946ff415b822e18fc80a8de0829b174c2fe85f302b617241148739089a169c14d929b086204b42458243019e05340a34739802e0084030879e825b051409681488b9317fc2fc92d8889b306c7e3900c8453174c1fe862118560fbc7c6811108a23ae451240f58be603d4114844d0e361854615810507de18842e482a10d321a4480487470f5a3a6c58688330e711eb66278ab28e370a4414982951946293a2e4c0f50c2a1c6c55985c9155a147c3cec80d15491c6e17880f5185604142f98615045211341f78621207a1a64804871b161a1ce6417815310ca114447f471b81ea172440686458c8a18ea37ccaed15e2054c881855117a62bcc57a864b840a4922322c5210a4a2bc231dd15512a9172602180f4889b08a407a86151856113408282f10fde3d9c419444d81ea165c7c6844c88d748747f74229942227ec0a9846d0bf217cc07a861514321ec43d683ef089a1ec43d686210d9e11ec11482ef13d611469639255194511362cb83fd0bf210bc246848b17de15ea172c153021a1f1a132c153021a377207ac0f516fd058e5fb81c709d1042e8a891a081eb016c23d80f50216235457c84410c2a2c32085c10b154e283c4698153020e2e5a085c10b117e110430a8ab282170fdc235815308c21bf479b86151486110493f889c81eb17e424681630bfe12b40c5812b08f603d417285c9027a050408589fb15524be455382d5021a0fdc34c86a11e8219c422f816d0742025c77e410b843e016c24682f91f2a11ec248826523ea2be4507844d08a2054c321810b1c62354431a8c5e84cb18ec4f58a65021a099231dc2ef08a210240868a1102a61be471887391aa111466ee8e011bae350c396838d08a2196a172cab314322c345818a6f02a6114c5ed902685ab293c15cc86b13f503d607a85f90572018478042b981ea17e413d8f00855b1754164427b80ca0e7440b41638bf211ec279816304f50a2e0a9846d045109ee5598a19161a0e9c132c153172d058e2ff85f9095a1234245818b018a03d406785f920a903d617887b10fde431c410405b8bfe17e407a815b094612b4245818b105613cc062805b02c6099455989fb04964a7c553424b817e188461583ef258e04f418a824a84cb03d40ad85f90bfe128c256848b031620ac27980c500b6058c23d8f950256192c1328d530ab20a2c2bc42658572286458683a71705058e5d4811f1df903162e9806300ca031421882fd1a79016e07a815b0bf217fc25184ad0916062c4158f9500b6192c121847b025609ec0a0816305fa0b9c1328e0282c717e40b1823b20dd058e07a815b0bfe17e4251848b095a062c415805b1f2a192c121827b055a0a2c12b85ff0bf212b40a0815b1f2a0a9c095915302c61914172871b0f3a0b546f68e171ad23a0c31d8e648f3b383c6ab8e271aaa07d47d0471b9c560b5473e46459c663a9c7018e1f1d1635e473d863b81b600e40fa871a855b17e413e82ac84f703d40ad85f90bfe128c256848b031620ac7ca864b0486174c0a38645029a10c4936827b06dd05360a6801f06ba01fa0a6c37b029a01dc022921d03c60aec7d9863a8c8b062c322464b8ba6062c3108c2b07de3e34963813d062a0dec322c2fd019e024c1788e3880b703d441585f909e6174c2ff84ad0316128c245815b00b6041409e91e5048618841f792c7062a0dec17e80cf057a1eac8c0881486f702fc125d2070f39090e09e91e504863ecc17e8fcb04f6403414d892b2052093a121c13d0bfa17cc92c82bb2406192c08d892b205200641bd824e80b703d441585f909e617fc25684a308f6056c7ca812b043e30ac02d88e9175615643228e211c6e3a9c396816105d6194c6e78fff0486092c7418bad1cbd2eae6a98b87941604345664645843e454c11d8249048a19145c383cb17562ebc0b08db6975f1cb40b086531992370c6de8fff05d62eb60ce8fa6975738cc7078dbb05da0bac07780d718b12e1e6e881611c7523a67d990ef05f9016e0958ddf1bb2382404481710e5a3f8c789805b1f660bf46f9825704fe03747dd83cb1c19016e6ec805b0256380c4748d49028237ea474c63501b6001c5f18e051c1a019470582f1071e46c406c8df2905703d430a882a8c2338a4209c9e9021a294a132c2e7243638cc7538e1f1af21afc35e808901e2104c06d86af1d9e184430783cb0b02316413282d6905717e40ad82f90bfe12b4251847b1f2a20ac5c38a4f13f62acc14985c111d21d6a5c3ce2914be16f46a99147219920ae415928d10561c641738a9302a638ca415c82b14de27ac2de875b052a23a66868105021a30ac8fa482b905604f461582ef188a0e9c701482b85de3a3a3cfc11b028d1e762e98fc30411) (ReplayFast.packedGroup 6 0x54c3de8a130f0e04948ad85ff0bfa17cc1fe8c2702221074089810f02b61a9c35f873d02ba11444f982971eae247a0aec7bd0f0e2fdc75c8a3f220629020adc6af0df63e4416c89f30b0e335460a410f8f7a1e1c17082e3026e27ca008c5d501ea043c508815d002211ec0ad401187fa4afc4f882e321160c1422186c1085e287439f85cf002228e48818a3682bb043c50880010bca1f22087c00122b603d4087413782260ff42e992c708a20c542d28a910dad043e7b5866f0ce619c437687110d86043c90d8a0f08fe12642218f98824b000407a81251136228c452889d02a604dc8b44125800204945018447041a27ea092c00101ea04945098a351ed604de33886c324350496000915b01ea048c17b8a108247111c0a98f6b0cde19ac339873f0cbe3d0480487111e92177409b81391eda12742bf8581071e036c240847d08ca0b6416e808d195d043e21c8cf08203039417d40f58b1a082c000840d03e6175407a8f330202043c0c881231c45043e07a858d020200042ea820b081a3ccc0f9819f0b92043c716410182ba04040178182821f054c0958e231c1e050407781251aae194c01c864f021e0fdc3e481dd1425005e00b8a230a4a248a07ac20b000210340f9844d01ea179651a8439145103d62f28439141e0b9c07a828a8bcb284c48f82e7051611ec21683631482146c0b9444d800210340f9844d0f92284a226c40d03e611342e4c7c9142111360f9840d041611340a98bbf0ac91136514844d141d16361058001081a07cc0cf89f313de27c421c83f702a607720c1c5d30db63e540658185109e060c43183688a5f481c01984c51945115e2d6851f1e15103608285ff184e14bc000840d25e207cc14a819f0baa16b40868afb15f220744108a6302a6115c8c284a3129e2bfc28d85bf0bb21cf435786fb252a14c616e8611180d115e0f9840d00024bc4297810d15f62be42e4845702a611fc65b846288af15fc0a982950b5a0e8422b858d16022f0c16e853118d916362c690328b93103408681f315f2054c0008afb25e2172439e85e48c230e8410285310eba2c022f2c5d51011172637d8cc48a5f0434105840d03e62bf4287c69f129d103608281f30bfe309c086840d12d2054c9798d62881b04140f985ff184e043420680210d3e2d0a26cc1b524d512ae2df851b0bb11036980840c894f0b9c0b944a38bfa17cc8a88d2d096a4812226c47f0e31103620687c903e510362ff8105184e07cc000840d25da10f45a08153089a2194358873f12d61494627444d85ce07ca206c5ff020a309c0f984390886008458f41f3820a17fc61381f2841b000497a8a031402226c23f877d050213620f9c1f300024bd42068a03140227fc1fb820d0652104437587090f8908362068001140628040f992f50baa083437b8d2d122a281c2df851b08fe3cb2106c0010bfe10345018a010bf224541e0852104920832206c10d081908361068578881b25040f98ac300022b142068ab526022b1c29083d10bb9103676583d18e8a1a243e241f380020f4408285ff184e25045618ac50bf207cc56385210ae608362ac922683e704142ff8c2700024c04709419f8002067c10681f307a310e40868a0283e717fc0cf90d703e508362ff819f020a00046138ac5158611fc2ff819f03e60a9c30841f3820a27ec0868c27154d067e000819f054e04142ff81f3184e143c57d8af923ea09f20f9c19f03e604345088153041909f623f828a841b17047a48f5d0e7907ce000819f0bfe07ca105c5ff22d507ce08285c11e921d143448c2715f61f1457c419f85c6422c17182970b8204142ea85ad000217fc10f8c272182083434d86af0c463b147c88be5060a0ac436086bd025e1cb43548653055e3ffc130819f041614bc30e83f5081209f428d81f322263ccc6808a2e84fb054c4b4426585920512106c2e318b503d6515847f1451030e4ac8f90816b083478340178a364802000c0f50002002617485c500121c7c30640098bf215645bf847b221e3e22000c615000203d400b8009020a30ac20940098bf217fc25180f50002002430a801713d2297c52a846d0bfe11ec246848b21ee02d47e885590fae23ba05ac5b30ebe1d8434d86eb0c461cfc15082a5189e161c0da84d1108613a47f8832914b6105428c8a531b8a294200bc2e716fe11ec06180b50e522a4c2368153002e493205ac2e70186041461580b4818727c414589f8816b043453f802182a63c1a00bc6b30d261a143b290e108c1002600080f5002e008425582f900123e4c08d80b50fa61e943ef87dd05ce099205ac77919050026641847b000203d413e83d10002030c17c80b500c230ac0a38767031a002213ec1051c5209f21e8c001059109f63e987a50e521f9a004c2cb1c2200246fa423f83c615a48ef4001847e17e42ff84a308f6138c00080f502b61eec00080f50bfe17e4251847b047e138c0ad921b0d7e1af434d86af1d9e3f241068a6a847f08fc216848d0916174c21885a70bfe17e42568243058609f4137828d1a7109f603185f90af209f46598ba91976093a121c2fd04e243ba11fcb7f047e01943a5848d1a2a2fba11fc5ff0bf23dca106c153041908a617e926e841b2d1c0868a3c82e70c148298c4e82c7058c795415b85ce42f418286bf0d7a19b47678f691ed628f2091c1530245)) (q (ReplayFast.packedGroup 6 0x182c3af87610e261abc399816b0d8a136c81383fb07f213ec0e08014841717e4365840700220004559815323e2465458486fc83e728440a989fa80d33e5c03441dd862a10c20cfc5af1e1501a601b80110bf2000450c8a0b147a054c0348a3d148a0b9c0b586bf0ebe0c1c14085790ab224a2034c001002228f423f8a44806f0044000930b006e291451e847f00224c2c01b8a0b147a054c50c8001148a01a462d816b8d5e1bec16c85871dad02d60c28f9480d3282c1738a18806f0004008930b22ba16cc01b8ab3161a2c4c0a98069074e2c0c1fb91f1232a1bf43428f370dda0f9420a81b51fe218cc26a8b1880d30044985803715662c340a980011626457405a8069163a15849698b91040a0e845e98f4518a902d655985b317ae18cc3a682050d0a182c62a85590a6a4b4c58e40698aa2117458c403780224c2c05a816b006e00ee8578a5e806f4c2c008816b15ae000456f8815102201a405a915d0be6087c01d88cf006e1a8434487c5088a053e4068ac0806f2b5c23f8b97029e203c1fe85b3054a0a842c382910d6e333425e8ae315d200dc0e0855105d618cc60b8f510d0a05b406b8b9d1a5105ae05a90bc82473d1c5b04069816a0004008930b22ba42f456b8acd02461afc034830882470fdc2d9869b0dd6188c1528415065213546968ae2816b0044985820b016a2e1a07acc27169d030e1d092b681370b8c061406b888a01aa01dc5ff0bfa17cc1fe856302b90046091809b002200ec07a816b0886067c688405b87fa016a0cfc36b052a1464292895712a2054c2fc863b1fe206d412282a30aea1a642ac860a82d7048c04d803b002203d40008f670a4a254a0b3c5c11e31016e20e92c700b64afa09bcb930e79048e07a8011217a00ea063c0c707fa305409b902d0ae5026e00880f5007642f404d801100760a5407a800125e2048c81e8f4b22121a6434890090e8e059c4068af915fa054c2a8910317a62c043258afe82cf40f434887470d32402437c412d828a04b4016840501f63404911412380024bc404d801100760a5407a85ff0be640f434c900902ce0ff46e2881710362bb40a9812305b22344613811102262fdc20e845105de29820b3d109207a1a648048f41052a3d2c57c81530a61026e008803b000217fc04d816715de2c146e282e515f5059e04d80010f0e004401d80f5207a1a443a3816702a62cac42b87891516128c5ae84ab12e9059e00880f502ce00ea04dc011007603d4000809b161e2d6c0a98167a07a049634c90092499026e00880f50002026c97e89528137004401d80f5000240f435086910ce21d1c881809b1ed62d7204dc01101ea00ec81e86992012026c2a880010bf249340a98b5f0ac215ca04dc01100760a5407a80011e964304406846d165500ee00880f50b5a000497a803b024a026c30f815b1e6e0a940da8167101a2ae20b3c5190a3e2b6c7f88ad8813700ec000809b1572059c29289428137049401d801101ea00042ff8dc501362b620b3c00100760dac0b38ad90aa205ac56e418382da097401f8fe70ced05ae09283fd000200ec3c38803002203d42ff85f3083a0ca41a5833702d647a42e98451097a49cc7f7416b9e3215f40ba894282cf010c092415b8b5a3aea09ac33f1249049600080f5002200ec97a8ac5216a384c04d930115b1026e97e89428077004407a803b0136049421c8135215e294a09ac09b007603d40088125087217e409a8ac90b7e2504255851b0e7a1d0c78c90990d36198c2c28281054a07bc1f68574826b00ec07a80110002026c09284390fea1fe470985d50946250497e86f6813700ec00092f5002203d48848aa680b70c5490e403b802203d402d815b0076351c527403b80024bd407a80110be617fc02d815b210a1fbc3f5821f054e05ac55785bf21c63d24686873d0e8a1c6c33686610d1200ec45f8c270222044c0ae8bf7098a2ab42a88ab0807704e409a816702da127406d803b01361b9a0b5c5f30bfe000497a805b0fd61fbc1fe8c27083a015419484511fde12d425e8363155a2ac422b8aa482bb0ff461392c70dae0c5420e415b88861e7202dc01101ea016c092c0690612433435f85810f6d01a62fc82810af5016e22181250bfe309c223844302b6044400080c707fa107497a801101ea16b42f980690502426c18486bf0d821a6c39f82a1054a160431185d909a2203402a805a80d317fc61384470886056c0888001018e0ff420e805525ea004407a85ad0bfa17cc03483050d7e1b04336869b0e7e05b468282a1054a025c2c081b5261e176412784d102ba016e528805b157505766e2833321ce1b5c95f9291258d056e40688c0824b20343f9406985c20ff42ff841d184e17f42f98137101a1e3a008c0f5000217fc2fe85f322b604940088a0313f6280403489ff07fa309c20e815b088620344fe415b82b60c1484586c313d21a24087c10f257d056e3d587a705c204dc928410f88f63db2034c4390e161f12008c00122b603d42ff8011146a054c087806902b619ac0b580970781056e2ff800101ea00440878069146a28ac1fb815322b63d045d98461074211ec0ad873d0cda05ac04b83be82b705740ad842c82bb17547998bfc82b70d8c52084ab123d01a651a8a2b07ee054c8ad8329082a1ba43788f410ce62ecc0b583a100d1043e0008011146a) (ReplayFast.packedGroup 6 0x15640e883bf16711e2630b85708f0f0a5c2e0830502e60ac410586bf0a26148437ac6af0de91dfe55287791c511df63b6871d14a2482c539828b0ef311ec862476d8eda2ff439e86af0ede409c86b815315d91dbe86b8aa48edb29443e48a608ecf11fc5c7473985de054c39484d120151ca60a9846d0e511cc678191de8e57043478c47298e9a4024813472194e21104459471f8b8a188c31686a70ebe11ec157860d03a215641df456d88e611b458f456b8ad615b4067471d8f1e29843c782ef15491c6e0a98b2c8e27146c59c471182d21192385c329020a109237ec47114e91be605c8ef2831b02ec065818c8833069c84e406180c2106222bc06108ad02ae03080aa88d70184235445380c2114a226c06108991116030844486b701841ad415d80c20572297c0610a5d092e030824a80a7018402946d780c21b5a091c06102450dee030837a8217018408543f380c20fca13ac06104e909ae030826a823f018408f413380c204ca0fec06103f91bb60308eb88db701848e7419b80c2066a0d6c0610359082603082088d8b01848f946a980c22fda350c06112411a5603091b08d0f018490b467d80c2481a33dc061181d19de0308d2489ef018427b465f80c23282325c06118e918ee0308bee8c6701845d4461180c21fea067c061019d00ce03080328bfb018476345e580c23b32084c10d0212227a2e4c1071f3d171e26a84cf2161166e034801f803e02822c6c477218a12b41d780e11dde01a400fc01f1e0915d62aa8551138d132e23790ff167d0c7618e84cb1ab514d639e91028a67148428989628a630d3c76c8422855316a403082a88767043459442ad866e458213dc1e123a903ae2d3872a80cb041c78c40638bee15e2030c0eb120a14c407582ad058a0ecc86c877f0f6601941d981bd107606d413d806300c21a542728ff10b4a165c41f82c30a3616fc8b6406581d60ab43d982c521b20ecc3bf8065107e12ac39e869b0bc61fc2032c3b300ca018c2e8918b1ee212f441d88450a424b248d542ad876614c41568f97108d059e1498166855b0ab4075c0eb0a630194030839c81d703ac03292c70a661ce40758065258d03ae1d987d904f60184298876d01d6041485787b28a6701843b68f8b01d514c61d987d900c2051c08286d921b2170413d806300c21ecc1498f192136478c90445178c2e15e213dc06104f51416282851716ee148c59e45178a3a145c59d450592ce260c28a898486eb1c741ba8d8889b73c241508587215510662dc91ed0832014a251c4bb0342139220ac04700fd1036485914e849f17d42b940ab81224202002c503000a17dc2b940059dbe0f04014804b07260c54002807f010202ec09f840d06d100161c98315015619ec90c8415072602ac33d804b0052018418a83fb0a0a140c96e83fd081a04447bb81ab0066485c049808f05e214cc1278005204a1e8220ac39324f510367ee83fb9fe20d42055c04b072601fc18a85d30096018405992071efa0af2014c0610092068405583fb00fe00a405980b9017632cc2e8840d0a02105418a81331efa0822240c417021a1c82206c0610092068405583fb005201fc05980b91966103427f84872046073420a833924e1103602483fb00fe02e465981a1081a00a223ec731201d11ae2e984311fde167c2d3845288af3b1c2114453a34a49c2228cfef25410fee1fd81a1072a40142bb84151971113636b8420888b340420190be882b01240e684b5254110360d0901903990fee02481a1067e073207ec0fd20510fe602781cc87db1314108854887cb4c346b743bf9df6477a1adc4c3098a1b5a199c5b911e10c1e7648ed121910a8e2358efa841b10f421c89c48367393c24a8e50805300a403f4163a55a252a0a7c933127610e449741258c2e11dc2bd83bd01c601a2091c16322a2349207ac59b0b4a1422034c3bd1ace0ee201dc5f91fe209142bd4037a1b6168c60f4015842213140d94001800200447cb801500d200dc56f85ff0076048c08280f480772d840a9812524fd00de0088f97002a01a401d810d006e42f456b403780760fdc034810d000200447cb915d0bfe00dc35086710cfa05b420a809706520f0201bc069002a053c0a980111f2e252c01d810d080e00048ae80371a0a0a841528a5f052206d40de86f7041a1bc43518673060a0c240b682e10502025c1278cbb0ddd08361fb8415065213a20a7c069007600447cb84530cde19ac79b8f410aca49fc56b40c78b8611fc307403b80223e5c03480370bfa17cc10682a3129600ec46782d1020e031c15086a10cc201ac0a740c787fa0a441498a5f0ba60e8a01dc5ff184e04147cb8011102a005400080690bfa17cc2fc80c700750a8e2f985fd0bfe000401b8f97002a004403485f9052a0a8c5b4886112f20c1c47b80c71526171c0e982e304150c1e08390bc818f0ff406342a380d2008400a40c7984e031c20e420d802a00447cb8069168e0084566420b86b60c120e0c1071e8d005600880010bf200543658b12802b00542fc80110d962c3200ac0112616082c581801506920044985820b160617fc5bd4015a61600441058b0307fa17fc20e801126162c6401b8b1b04162c0c4068af70a2a2acc0a980690652303458d84af0ab200540de860b0e26136a00acb1b095e0a5441688310b6615642e1847f0c32))) (q (q (ReplayFast.packedGroup 6 0x19dc3548f2a814f048428d80a70eda111c44240a788724732036c0a7048e01b23b6cb4b0a3625aa208cc0508211d9e1dd820f11fa3d6a3adc0a1141248fa123c8770b2e16742d1833f124a096485b82f104d616dc1cf839500520b0c8be8003048e15dc1f0921e8e37174c93a471996662c948888a22832f19f4651406d80da065a389c3391e55065e2ea80a7008610ec0cb4545841e430c1dd40fd828e04040a2406d814e010c053806d08aa3cac19c834d05e219f4053845509ca174c2db922f01fa11ec90e875b08d60b8425182c281fb47fc60a80bb019603f417d81930285115625c82a283d709bc0f5413381761512036c5d5014e174425a84df1a5a3fc402b82f106920ce433e8133087601b496084551efa326a036c4b50ba216dc178920300da4762099c2f11a5a3fc402b83390cfa16dc25a83490ba2137c099870d199a114c07e827b0ad23ebc7bf81428e1b17bc2f88bbd048615ec1de8247207104ce2e88c1b02660b0a381cbfd0e8e1a8c39e86af05ce0b049228a16824b185c89b90f902491a7647c843911d91346268869c8def0a04624424f85e2093c267819b004623d2053c6f70ab2029c2de87030e1a146c58a90f315c11c3638185bd0dee15644a290f312a91c0e2de86f70ab2029c2898521128e43cc4ab46f7a26e029c27f87030a021bdc389851b162a1c345704713928a1c344aa47038a2614844a389570f92203437a46f788fe25dc28d8b628abb10e42ae85268deb144c290897d087225ba372cb150a36255232bccbb196609322aec51b12d91406280897a8a6726544e6855f13b5140628d8b6c89ff1574299855d0e26258207ac0f5127d137e2b383670a0d0e962a8890e83db16e42d485f1083d029e0f682bd014d01ee03d83a4886b4aec01942bd86c60ff421a41ed814e07b415e44258682027c1dd439ba2a6055a0f6c5d105e20d8c372842d1a023fbc20281ed231640840f08181088a01dc0a18ba707350af60538363057a169c21a42bd814e0d8c21283d70ba2137c28385d10baa0b4481682bc89bf13fc26f80a689ff174405385d506c640d48ec44df8a0213fc1ce90fb1e4615da212c425014d133e2fa857a884b0d8c21643f98eda47721dfc9170a42285215bc479056a107c20e83370dad0ad623c83ff0bfa1b5c1a5842482af09341fc825081eb147c4a240a7814e03d42ac86571aa611ec95f40f5814e175489b8767257d029e053847b0cae03d42ac8d5281eb029c23d83d70cae19142ea85bd17fa1d6c38c873d0d3603d4148870314621bdc15a90fc81eb195c053847b0eb60b842e881ed02ae03d20f6c5a3084e141a0abc157086a0d9c280824f03d9065e16881f081eb029c32b85d101e9029e1eb8657014e065c2ac8561052219142de8bfd1d0a1cf4173871b0d361c0c14f83bf056e250c2908ad8877f1ffc26883be832f029c2b0855907ae195c0cb8503109e0fd45fe873b1d9e1cf437585ad2182188c26f841121fe133c37a92c3146d137e26f88fb0aa24b0c5a143bf8a4a2aea0cbc0a70ab2195c2e8819705850ad6268829e840344ac23740a7877e0bc43b792d7085a001405382b5029203163258576814f0efc21680050cae0f5c32285d50b7a029c3e490cd0dee0804062476f8cae19142ea82d117fa3a7c3a386a31ec9065e1708e8481eb03d40cb46578baa0bc41eb872907fa1dbc3b385690efe195c3be902123fa060414c867d089a1b5c02581428efb0ff43bf82d10ef91dfe28184348efb495c15d476785e2055c3be92c706ce1d9c0f181e1000a057436b81430cbe018a3b3c3fd0ba21d9c0c391a88efb055c1fe82f105a21df421a850108f216e420f92bb1a6a02c4362477d81ea40323b7c3d70e520ff42e8842e8e5317543948b230a422e923b6c617203a15ea3b3c0f50ddd1ca6292851f087a25b21ebc61705e20f5a38fcf3d0959125e220843d113d0f5e1eb90c488d316f4234847f092d1c6e457851f1569065e23d81968e0727f428f8a0486c3159c1b0850a8deb287c28f8a3e8a5f179c29746e585e234041b185a3085a462c246848b03c6033c03c919a8dbb07848c546db96a2157c52346bd88e2287a1d9c4030db505ae177927d08fe054c0b5875e80130a2c53e8af700122cdc714847f165d00261458ac115ee29f459d85af144e0ecc2dc84750d7a154459f800903f10ece1d990ae8d7b29f43948b2e891311fc14985c10b5a49f43b38ff50ebe13447d143d787e61e2218ec32907dd0bde239847116410ac61fb831c85171c7424486bd0b820a2c381871b052e0ac440d8af115de11c422383fd0dba23442a8855515ea26d47ee9161066e041436b8a0d07da156437242b181360a5c2e0830502e60ac41eb820b0d7e144c29082f70de91c6e5528ab91c5211fc55b470397fa1dbc39e87470d5e1a8c7c8815324362bb2145c28b0d79026e38d809a8d7b1c742d68a770fb6294453085bd0d7a29d498782f70aa2155487988b314f6266c2ac8fdd1d5e0fb436b46bda4361af476787791f91122638e876d0efa0a2c709843b230a2c8c095878685171c743bf878f0912431423d828b15d91b762d684a90a261c7c579448989220f5e14b85c1060a05cc71490f30562026c10586bf0a2614841eb86dd02a61abc24492b90e06405c7ed478f95e20a5c2e081731c5243cc10584ef08f6) (ReplayFast.packedGroup 6 0xdb62d9917486c316bc30f425f84be0eb2183c26f09e10836760920d041a110c4e542ff88e22d3217bc47308da29fa146c46d1519093e9588a82840f0a2c8ce919e83e3247c21c891a82df104421c8447116905464f9843913dd046e54a8a83222227d2076cb530abe2dba053c33d08f21aac00984010e5e0f02001c2f7000501861a184e8802f01dc1cf40118a2620f2001c06100060a343a58577013a095412881a32375000e00b800301da00441eb848d10ee0d7c7f7401180da000c06680ed00c2032c17f8011007604cc05340118006032c03080ed049e16f40088433226e0f742b340ed80da000c066801706c207942608398814f175403682c901d900462de8f490e763b3c39e86fb0aba31242bb8559060e0e541034003802e004485b8501000601b42ea82cd216e029c0f8400380da005c00890b70baa0b2417c8003032603b6721806d107a146c0a8400380da005c03082f90baa0b241788011024604ac8a890b703d203b41b580c902de15bc08d88291d26386473484ef00063a341ea847c8007005c00890b7019215bc001411b85f239cc7478ea309de20f2001c259067e15dc2ef80028023018400b811b0ad201b400883630a160e940c8806d0baa0b341df836c82370184008801700da1754164811b0ad316f421985018c2e418a219c55d00da12347a4873b1d9e1a94219851b0a26140449a44338866123436d852112464a7c4b7411b86c6142c68084050bca10b400e818102360512285c2f10c76033c2b48d6d0a1613047818156882322e42208a80824b01b42b6406180c2049420841f383e62dca2b6ca970a262a52208c41105ef0bdc00b455d8dca1436289852112ad140617490c90ab613bc8c4846e88272a5c21c8a848823018400b841108261232208c061002e1044209c76709be0962208c06d0b7a104c20844df809e1d6a265c9010d39123637a85d50aba10ce4be85008823455c20883f8882726fc86b8473040d104686b90410822268c2a889a48823154c2aa8a9e87f310cc89c8b16877f01b40a8852110b10e961b1848d07f10e5603683950a422a3454a8fd1214e116c2b2439592623f42169d1bf139a154c5a94061802e1434030428b8b9e347a030c061002e0a2c29082f707ae11c42398b488517005c1eb82f708e611c44b5406180c2080414582d30a42005c1eb82f713b644444e642d3874a2432145c0170aa615541eb82f716de44445a9406180c20a2c2e080170baa16b48ab83d705ee4434169428b80da268c290890280c3005c2d686230c3e1afc79b904105ee0184145852122f62fac50a428b851645941498f4b021a25b2145c5ad221a0efa030c0610516081a17bc33d072a4522145c06d05161484955912113e90a2e48986bb1269081e03691c5150501860368a9f0a4224e200bc01700c2010c27f40fd8c2e0d242bd90f51de9005e1eb801700c203f200bc061002e01848c7806100da149428c843d211a24da07ec017231e0bdc888922d0e310186103845d00da018407ac5d505150186103806d00c2104c103841100c2147c036885905f214943c780f50c8a43741bc861b00220752030c4cb0baa01b416482070a4a0be492f8ff11a5a12d417885cf09be4b0403080fd03220544721437d9ae235cc1be8e948a731b5c61344cb8a3e14943c78645099625ea209cd2d24be3fc417884b50b9e30ac26f806105f24b02208c41108ba081a208c3d70a3e01b42088413137a276c265c2e90886422a209c20708f201b428f84110826110c51f8b6f07fa154c8e8846d16b5104e036851f0822081c20990d71429104e2e0916b22b110464d18a9f1a362a52103c72900da3fc40da82070822104c2b68aeb14e2286c4ae85390526132c3a8456d8a4a110c01d896a882701b42098bfd0a4a1cf434d853888231ca41038ff1036a104421e8439007601b42ea9183230a3ccc4af82930ea2444c265c1f709031a643528f2888231ca41038ff1036a34b4194803b00da120429282f70b7a2ff4208873d0b0e1a6c14f8a0d21ae27b2240c06d08e616f45fe84110e7a161c34d829f122e435c4894207840e1ca47f881b500da12045388b271386286c2a9856d10e1120624082070a4a110c1eb896a89031ca47f882071a5a015c25a81b500da07240d091df0ab2104c2928aeb060e29c2209c91b1f5624ba103c72900da160c38e85d505be0be47f881b51a5a015c19484b50b6e16b40e482c9034233640eb91df05ee12042ac84cb040e104a2c1c72900da149421e8ff11a5a015c25a81c90342477c2ac81511d0914e65389113143512062ea8f33041a386c17b8e130aa633e2103c2070aa63eac4c9899102d62622103c5ad0902081c8bc913f132112068bc913f1401104e24085530825120624089988827104c1038481930e0a542404207840e33042c185388827104c42e47298e521e1c32290d70f1f01b449a852514ed1e1e036851f0a422464496895d12ca0a4c2a892788e530f5c394470d99761c323bfc93d02a625423bec47308e228aa3b3c877067e12e43b3476f880a1c6a1cacf2107291db627084528e1b079c137824c8077185c2db91370af611dc01d856707ba418c819824503f1159e77e8ed30492075a01dd1370b6e34b47f8856700760ce40eb870d244901b61eb806c848f16dc2f384b7240502b665d80ac8243)) (q (ReplayFast.packedGroup 6 0xd46017835086ef0ddc1df8381070636421dfcd8b07123af21bec5610e624922098ce73026238521bbceb51d620e3c6bf436180aa0d421acc37d1aee3a741bb8e9685ff488415f41978d52065a17bc6550bb10b8e8018f83069211e492583c1009e115c8e980a101762b94798417b88e611b4514411b98a21bb4362400d801a046c0bd8a6d0006313c3a386a30c2e431423d8309228e421a0bdc00d02362a64536846f0abe2a1c23c817b0886203453d417b8abe2a1c23887e30fca000c2ee8ec30e8a1d1c34486a3093a3db418483c901ba05ec12e90570c7a45ac171424f88e212a208dc11b0816093c01d811a851b10f494f424f85fe17ac08d800d00060bdc627873d0e2a0a3412742f78006003408d82ff05ee0fbc1948c9486033d9c52c42ff800612a42a8800d14d2000c42c817285973e0c8018c1f0222044c354411b82360034238846d1515046e08d82ff001a0b2c4f98a810baa4a7c8c190b70826053c255873d0d3609640da907885970bfc08d800d0006175422a918302a210e485b918d0bb21cf434d8259036a178c529411b85fe003400185d502360b2c0a885510602053a08dc2ff001a000c2d685dd0e7a188c2a8811a85ff010c006800305fe0d6454a819f06523f521acc443095215444068a7685ff003400185dd0e7a1a6c81d855113ea3f7408290e685c7177439e866d22de00fc0b642cba2762a0a032c00309510036006846f0006497403281b90b820a4c78c82cb021a25c2165c00d08de0a4c00185c11e32041461582e280cb00342378293000617040328f19020a0b8c08682ca85c7003423785c10006176439e869b222606d41498f19020a0efc171900310d60bfa171c00d00ca0efc23785c1000617641498f19020a1cf434d9113036a0b8c1ac8361045a000c84c436193ba157c80189d085c72c442af900316010b2e61589d0856b176439f836085631bac15840658b82003400182cb0bb21d1c351846f05263c6403283bf056a043418282e315950b2e032800d08de0efc15a82930b82000c16543bf801a11bc14985c10006176478c873d0d360efc08684fe877f1704001846f05263c6416ac1051fb90b2e3958b0082df400c1a491d3038e115a053c093011e094a006c16f00060034053804307ba102c2ea9185137e17042eb873d0d360efc2a9903a814f00340328003014e11dc3c490c50316166c1d740a7814e0b2a006c00d05731e2430b8d1507e64312006c41f0006170402189bf0bb20d4c39e873b0d361abc767800d0c1a33f416a91f4801b14b400692b905710036507800d11bd107e00080650006342c20f87890c2e43140c4847b091618ec2768578883f107c00182cb937e17042ec83530e7a154434d82ca883f000c053c47907fa107c08280a688cf0be401a44558baa0b24219440b8c2e16321eec87704b212ec7eb8766856b3e0c8e982b521b50efe4c5886b136d0b2e50a886b15f9029e2e085d90e7a1a6c2d682cb1a0a1544311846d1421019622a8065014e22f4224844114f6203454340a780ca029c46c816f8b82000c28240a780ca170400183bf0bb1019622a8065014e0f7420588bb116a10f44598c2302dd102e053806508aa0f7445a800308150f760218065014e000c45d85bd0aa20d4c23688b6814f019422a800308921104053816f0e420f742a88c2315050f7617b84a8814f010c22a84470892019400180a707de0ca44068c9514ed029e54a8a75014e154423383530b7e0af454b40a7952a29d42a882bd16f6135c54b4065800616b42e08065014e0f7423e85d90e7a1cec76784f10aa60d4c23985531f3a23ac3bc870e89e3170400185d90e7a1a6c44b886b112511f61ee80a711a611cc03288950aa60d66001835887bb000c97384550882029c03285c1000626dc2ec873d0d3613c450740a78086029c2e080030bb21cf438a869b07fa3f748b081050652341428540a78086170400180a70bb21cec767873d0d361c5422a844907ba0fbc6158329020a03546828a21057a43242ad8a4687bb11540018500814f115422380650b82000c2ec873d014e17042ec873d0d361c541f78c2b0652041406a82cb9a0a2852053c69b07ba2c3a032c5c10006019405382cb0aba176439e856908fa154401d88a68ad317042ec87470d461cf4357869b24ba06d44358001259e230a2aec5c1113a234c149872a8597170400185d90e7a1c5416583ef00861572165c5c100060a4c3dd8f18814f175416581910006392a032c4550006029c97380648a0b17643a386a31a45019622085c100ca283a053c50508aa112402185c10006176439e869b0e2a0fbc6158329020a035468280a71441141622a844708821704001850500ca28aa282c4550b82000c2ec873d0d36140423c85048a0311e42804065852601922b3c8a1087222922aec3290a1703544534505888e11246e28a1f22d63412280c4470b82176439e869b0e2a0ff4613841d020a0ca468280d5147d0efe39e869b077d13fe5a98971037a444a0fdc107054a07ec09c44f1a2f6253a23ed2b111410c7639e8715063a035222ac5d5059e10ce0018ea0882307d47434401920e1e140dd898a851b0fbc19480d505190f76509911513750f562a98f9c877f342423743ad896a11521d2c4ff0a090e7e1cc867a84f7130413d439989721c4a1cac3ff0ce9) (ReplayFast.packedGroup 6 0x1df423c85668f0b486c58d477d9636292c85e8105184e159a3b8c023099d136e2d884da8edf168c2d281028ecf007495245638ac6265a3aed2af0eba4ab48af89968ebb260c95689e2855f171415791ef1eb11d6e375869b2562135623984d483ff07fc42845998a26129a2cbc06d23b513b6001907a8677169c2cc833a8033006427641c5838e071401941eb8b2e16940f5925886430c844d3474b872610b23a0c95b05ce252a200c4010f0a28540dc89bc8e733c742164733939a44cc516405180ae014491b45fd8b663f922e5c5cb088e11044b545cb910a10e444444298852109c0d343d38e7a1cec37d8ecf0d390d567e98fb907a60d54426414d9bc61d040a685cb1a950d4600d8350884317f42104729997e0a9230dc06d188d0d1e7e58fb104a10cd61a383350c3619da38ec63304a91c6607b92368e1716dc2d1859d09721872370d1510066071c1cf461d8ba619f41d1461b89860dec0f345df8bbe1f12304d2c706ba1b5a2efcf5319e1130e2e984c2895b11d425645c7821a05447a18cf08ad714b402d44539e56139402b845286730ce41a6867c84eb0e8413a4567821a2d5a2b2c10d12e5158e08689d28a9b1744924854d100d08a694180c1017e02f424782288a5b0ff42b1815c899b133443d81bd112514ae0a98a3c8a1b054c43244c385360afa151c4c3054513462368886899b06fc8da44018992100224dc56b0a9105262f38718828b052420a81448927177c0a34489830246a223ec80d08f2016a204c09f06823bd21d8c0c9019615ba19ec5a708a50cc61be83a4864f0ec4019431787620cc42618326856300c4029427d8ace11042238a2a806300c484b420b8a5a14ac56241f3a3b626b20a8c1530ac904960a98c5481eb0a4c174820a8023054428f84c901ea003422b8151099207cc09285130baa004428683d704fa0a4c28985af0e722d7424984d1062d09f6569848915b504960a885130a3e132407a800d07ae115c2ea801114b62a3c13e812483e70544006851f099203d428983d708ae17540088a39140e09f452041518eb607cc0a885bd189e1cf439d87450e8e19b476786890d460ac419e91fb08e2486c0b98bcb21320ba4176860909361f4438e8f6c867b313c39e85bd08f216bc978870b067a059c92e8293020a13343ae8732867b1c6c52742b1989e1d1c351847d060a2aac5338b0502a61b820f9c5bd0bb21d1c351873d0d5e07cc90d925102e505463ad833d02a200048608c4f09521d1c35182b108120c142af83dc8813313c3a386a30e7a1a6c2de85af23d2171c78c829f036a1334394873308122b12158cc4f0e7a1a6c30e82b10abe21ac53342b187ba2bec2448a6282a31d6c2de85d90e7a1abc0f987470d460ac46918150856316f42ec873d0d5e07cc39d8ecf23f61d14344874b0c3616bc51a8a2b13e60ac4501461b82e618247b645c7989e1d1c351873d0dd61a6c8f4829f0b8e06d4394861a86670004199423b8c2e179c2b092490af2008c11d81d68e93179c398c00103ae008c624461d95f221ac532433d8e6211e42de875b0bb21d1c351873d0df61a6c39d85af0ede1d2425487710ece0cf48a490d307421df492e8293099a18723bec9a11a52267a3b3c5d90e8e1a8c3b8874909521d14344873b0b5e1df40b3925d0526041426687668efb26844cd899f0ef3110c3e247718ef2261a3b7d1db22b6450a398c5bd0eb617643a386a30e8a1a2439e869b0ede1cc43bc886b0ee11de6691898a8ee3348c4db476f8aaa476c3a547678c3a1d761fa87548eb744dc2ac8779210d1d2e3be84a88e1711e4385469da5861a74694474988da11c44ea4731934226744cf84390f891636195858c8e5f0e84694472b80da129a394cf3f259a285a393c16b160d1c8600082de826f04dc2ee471d8886097a38dd16b1ecd1c2e15a870b02b5135608682a509aa440238cc4bd0d891c4e03684a88e231d1422190b2856b16b415a857d199d122e0648277091508c6118816c8e1f0f7c8154497892e478237ac10d02b50ffe017876e855b0ffc15646ed8bce3c8401a827124ad1b962368710845f17ac11741eb83d60b0a36dc1bd24b91aee21e85d687230e441a9437d897a0df2355c5d3080a46a234ec559251119ee1fe844c8ceb11d402d434f819a3d3219dc1e10585065e1a7833b032d195695f92c7243a0eb419d84e68c8b0ff461381270e350c664ae855f12bd077618c81dc8c372b3c6ad8ac48baf0434677906b0bad17960738254831706240c5819a8bbf1dc407281448b374bcc4a7458d887a356a2c1d0330005153e0bc854e8553179c154439d8e0e0e722b6cefd0c6615c22b4cc3f1dfe151a2aec1a7170114b6223922a8a571104463450b840a0e843ae44a3894607a2282c46d08e625a2280c925000513fe2388b7489e30a0488244ed816601f226bc5af0e4d07f60fe842e8917066c2a443918afa0e4223ec7910e91115e2b084bd232d018e03183b888ab486c87986bf0ab21abc7f58850883f30fc39b852a8097012c03e43719ab20dc4722441396b2156c5ab43e596462cc45b843dda3ea0b9c1748a528023216400888fe86e30dc472343918b5e43c218fc31f08610e061f28e1886ef0e041bb8391070a0e2c6be43b3a14a0ecc01943bf987e3bfc60c438186ee0e041c3837f1b190e066c0838d1d65)))) (q (q (q (ReplayFast.packedGroup 6 0x4c4739404f87c6487a022c0071bce03bc01e8e6f06220f3409780b30da21b541898f13075223cc426872d25d60a9c73a8e251cd202443088bb11a4100fe0648e711ac2036c02c80b3007e39a40bb926501a213dc0e18e62807f09fc062403d807a370401f8e751ce6001c6f3812f076a39c4735837f092a103c22580071bce1bcc7e98072807f00f46e083b5007e389402280071bce39547398e6b081e30cc73b84e909a62b1c0a98b42808b00f46e08045076e02cc64b8c990e9e390408f84a10df101160038de7007a37041da8e6b1ce230cc01f8e2501e202cc05080071bce39cc207804106fe04bc022804f1ac2395497486310c82193c19791271de100fe03a803d1b8239c473984950792001c6f383b51cd60dfc01f83eb0dc63f8c039c6511c2900fe7388e73007a37041d0803f076a39ac1bf80071bce010431284950792052c09780a501460374733823d141238547318e55033a153c36f86e4807b390401e803f1cea0604059800700e638940ac8f7901fe051c0c64073800e05846f3403d80e602a41ec8097000e379c73881611c4a05f470a803d1cea3bd4247403d81ae0f2401e40a981662f32039ce731cda39c41b98e6d1ce6001c6f3812f1ce2035c0b08e251c2a02a40578e75092a01ca057c3db1e2102a6097849100e601d605a8e7480e70f1c1aa8abc807f39cc0038de71ac200e4097864d1ce100f604380071bce04bc05980ef02f2316412b80ab1c81001e70a803f1cd604bc00380f91c4a01d41118d61007a1d4c0394075807e39ac73983851ced001e01f8e6b1ce602cc003836b070e0592003ce4100ea38947398007092204bc059872d0cb63c4c32486350896101c05487051ac102a609780cc80eb2e34720403f9ce200fc7368e73025e02cc1b980a90dc6404403a8e6f076a370433280af1ac102a601f8e6d1ce60dcc1e380070922088c0548d60815f04ec37f40a981b60faa03ace7306e64c1a01fc03f015e358201fce7100ea37040978e73071a199431c86470c6218f4069800709220fac1e583c51cf239bc04a803f1cce034472040759ce604bc73880af1ac2036c1c680a90dc6404495380751caa28243da40af80aa02cc1c9807e815339c473980070922036c1c683b50cb20faa039cd61025e01cc332811c800f001c1788e76800f38540548007073a3902054c0071ce2063c7358e41028a0dac09780af01520f2c1e383c501a239e47368e6f1cce0e4c73b87b51ac2036431886370c7a1a5c01f8287044a37020a2c1451cea06040c78e6b1ce2001c09780b307260f7c73b8d6105e2036c0678257056105167388e7308f6063c73580071c8238540a2821d0e96358210ec36b043905160978144843b036c1e484951579063e72087071c823854738812f1ac24ba431781459fa60de208ecdc10f6a28243e54007823a39cc36c80071cd60fc46b08387028a20d4424843910710516739811d0db204148c2814523063ccc14984811a09051608e86d91ce646141f8821d087604140598c971932051426185d3057605fc3f0836f1f663ccc17e90bd042e063c6b5848b0ffd087608e86d91ce63ccc0038e73023a1b648c2821d075a139a10ece73023a1b6408281b5054a1a643529029098644748c1418fa1823d2c8cc8291201a460a0b2c4151ac1001e003811d174d0336332892b1b81001e0668e6d025e03e470a8e250e5a3c4c2a1812f000e39c2066c055023a325c64c872502ca38945d3802d01f6385406684b52149033618a812f187e0da490e8737077e39bc06683c31cea1cb422d865306260eac10e8d2082cb047402a9070823b041409784071ce239cc4068e150be619cc6b080db023a287c22586f30c863f4c31a872d0cca4a9c83b8164823b0e2c7368389062a106c73886731ac2036c739880d1c2a17cc09780b3192e326424a8e411cea060408e8e250e5a3c4c31a8665254e370472a808f085214e40c743898ce635847388e15025e39ac974862f1fa60e22339c80d07e117ce059837f071a39ac6b0805500fd0e2e738880d1c2a0e2c2a1cd6107e33c5c720438b825e001c78983899c820de63968b8d1c490ac67dd8ff71c49088e3838e40827704ec720413186f239da097c1311c8204bc3838de6825f39cc0978e14842f19e415840d187960f2473c86951ce902ce2f980b301760e2c05c8e410cbe399c3398d611ce60e2473883f10cca2e1431c821f0456088c3238e551cc61c5c10b8e790a86034432cc3c51cdd0fc6339813182623582068c3891ce20344638865887170e2c7388e75092a39ca1c5ce751ce20f241c586e320220fc473380e91c810fc61c483f11b8219646b0867381ca390232cc67f0cb117ce6e083f181c239021c5c3891ce203441f843899ce239cc1c58e7684f30e2473b403f970a00fc10f82231caa09e473145678372490210cc2190e8d142e0368ff4844f06d42c142198d462faa084c10911ba041c50d418d831a089c055810280f71674844839909ca3cac19f92ff0be601ec03f877301720864128407b8bce43a401a807b1f9e02c2278d27f0d323d048048bb30a162f4a241c6a30ce60c24278816c84432b9c1108a4a8607120c34642218442178c34d830284432c6c17382210eb21abc181c6bf0f0908860da8303040a08844f2877d0bfe442c181cb1b05ce0c0c35f869b207a) (ReplayFast.packedGroup 6 0x51686086bb015d047608e8a41028a138c522806d0291051608e8a4106fa052c5228003028a284a0a5d123023b052408e851b123d05265098f97148a051662781218e8e1a8c90d80ce807700ec08ecf97148900ee0908a410b7e264c01d8a3f0a2615548ad835280770474492803a8243048451f80110242103448f806d132628fc2aa85bd189e44f439e846f0d1e492410282331425048608e8d2c8077264c8ad803b08dd047619485bd0baa0cfc1a48f33180a493a081c5d504b200dc79940d787321b82067c0d712863e5c56f80cf02422b62067c0cf14ae280c29086da81af250c0678a0315b63e5c08140cf81ae04740578a03019e2b6409dc131025f1d6c39e40cf819e048685b810a819f2b6c2df8a03021604840da8259019e2b62090c06d0bb21cf434d811d015e41e4501411d94063d8c56f811d025e2b64090813180da313a097c10b1ec62b7c0368a032382018456d81b50b7e1ca208ec1050026042e7cb8adf023a384c55c810b15b61464860812f015d042e08e8f9715be384c09880af021634b4194821b140504c60da80d7023a4304057810b1c26160c097c5d71405047e23c816e823b010c085c80315b2042c56f8011023a231c08f8e13056e11e414c805b258e4afc0f0870f25a9047e56c810b15be2ae428f85dd0e7a04bc56c811f140504be5018105021a3f7405741218e7a047e0678e06823b2ae456c8a0302162b7c224851f1556177439e87470d461d14330869b061207ec4a1410b89c62ae456c8a0312862b6c0858479235a1454257916b02e9042e28a84af015e0cac086817482072b7c28d8a5703a613ac164925d000e06f42518ad881af3e5c56f40cf837a250a066c2d105fd03165b381bd12f101d625b8c1280af3e5c02b88ad0b7a03147a4405780ea227c06b80570886229c00f88a480eb3e5c4568057114e007c03a804304f901d603a880d114101d67cb88ad00ae229c00f88a517fa01d425b80db114501d64568057114e0034168809080af175402b889d019e03340b94057915a01d402b88a880eb11bc4568011113a156c03a40cd8a26033445440c58e8e1a8c062889c81c70b1c2f640bf91ba175c44f4069a462139201dc55300c9007e05f84a508ee00ec2db861702063fc400f86010b3a01ec273812900d1007e01d80bf094a040c7f8861708ee0004034810b01c6007a085c0bf094a00ec1d74103817e129401d861725fe0eba05fc0bf0b6e185c862849f07e615ec2b9809524b609b41229238817f43147f8803b0c2e44dc1f980bf018215ba01dcc4900761e2425b86171fd23cf207fc15309e103e62088d6e81e716dc87640f1a556244c48181bf1269029626680a480d30ef403480e381c63afa077c2ad0869039e23985d681b70fdc1e940d98b720fbc31083fd101a0cdc0a4867481af3e5c45640d383a6001a067c2e71135015e066800d0006175444e82d100ae3fc472e88a7099a313c3a386a300ea156413d889b05ce285c748828124520e6a02bc0cd08de06d402b88a70aa212c427640578baa033400182d119ce33a4006889d0ed2015c2ac80758156226a02bcd2d00ae12d411f85d104f6141c28481c9062a01d420281c4819b158492480cd0346033c69680570392034611c8576819f21f444e88a70a42129c44d40cd90fa16f444e8ff1114e14842ec87470d46031690d889a8177256c879894a816b168c2708422816716fc17b84fa815f02bc30986cb015f02cc0578b4881672d3c0548a810b8202cc2ec873d0d5e2b145a08153204d02ce0018925067e44a2057cb4f01520042055c2e70c3502a65a78afb00da129c56240a59132229c0dc888a81474c3c4bf4091814602442e9826b057d02460518007054e01cc0488093010a023c04a82f11b9635dc7408e991c5e034c13080a51c3a3a940b880f30555029697780c1017e028c145856e814709641b581a1014613ac1b18207054e0294048809505e23a6474b8e2f06ae1b5478986e71c3902962db80a3096a09640d0820700e602c490186771a59028e12c8b99196602fc0d083351e5609645cc8f8124b1028608684da80eb1b1477c407384b200a4145807300ea02fc06092ef0add020e0d98e5280eb00fc02486a910ed01ce01f8029051601247cb8def0d52042c0908f2b034a068c1c985490aee039c52e86ef001a0b2402cc22111fe0102022c027005a11aa01fc33f007d010695a8e90807f00a41458f97124a00fc261804500f200341108f2b0b4a3bec02c80290986010472584ef1c9a1654037c8ff1c85016620280270e0e0fcc08184a11fed0116492802f009218147df80bb041d00fe4928405005e009c014828b00923e5c01f835f008a174c33e8c150586061c02782d100f2033c1388576808b05547cb82cf2476099201fc02d08a100f629b82a4807302f40c2876f0065001e09780411ac200fc1b580071bce00e473880db00de18e4323803d203e39ba01fc0411ac200fc7358279025e001c01f8c331bce39ac739840f11ba01040a3403f9ce2385409780411ac239dc1c780071bce00e406d806f0c5e3f4c80882f1008a0c5472080b3172a1cb40bc8e251cea0f7c90e803f0155010602280a91ce639c401e8e6f000e379c0978e6b00820c3c1bf840f065a1b2436686b50c86020c2948e770006113a022ce15007a39bc73680451fb2)) (q (ReplayFast.packedGroup 6 0x46a405e8609044d033661a80cd00a201ec65184bb01260004053860905a103362dc85d300a20ff403d80f30745024e02885d307fa16e4066809309e6068c16282bf0bde06ac0ae4093819a309c1fe92bb0126037e0ad8114819b174c79d40938ba608ca028cfd500a20a6414d8093011e0cdc0194093805e0a6414d800107fa11e40778f830cf248da028c299005e0004028402f805e169406f82990536033404a854b012600cc15b8126812b025419340df819a01540268479078103361fe8199005e0a6414d8001019a029c1ca803280fb037c2f2807c819b00bc2d29303005e0a6414d85e7019a065c0e640cd805e0a64210402f805e0ff461985e7194612dc2e980010b7206940c283451a160aa2017c5d30bce328c01784b700020ff42dc8217014e0aa402a916081032cbc05f8a2703822b02017c5e7194612dc0178027005a0ff42e98081030a11346808f61019902062e9823f010208ce79d8b7a8103006c0168027005e08fc33d808107de064481b85b9019a0b441198e4506e2392c71e84d3013508fe1fe815b0ea906162e9822b080a10bc0ad802f0036340411f85b50bf6061478283bd0ee23bbc0a180cc830b08fc3b8823f0b1e174c013802d080a34040ad8667085e061414d82450bc215243509020848b163c2e980ad058508fe202815b0ba608ac21784050cce009c2e9823f028606141f98617235108fe013801b0cce0264202802f1a02241430e422b87264a5a066c29b005a174c0668b9e82b708ac0ad85d3005a1014680829b047e3d84066423f8ba60a6c5bc8c1a8147028c4ad422b82b600bc11583610ba616e494b84790c8a006c040823309c60b42119c4050536130c05885408457056c1a4811682b700bc013802d0dae056c1a88233043b006c013802d045201ec5d1415b880a0a6c00d8027005a174c21785ab0456087426186ef206e04f4270815b1dda40aa10ec22b0ba64a5c1c9823f0b6e091c2709203043a02c211fc02d00360734115c5d3252e10142178027005a006c222822b027a08fc14d86ef0ba64a5c1ef8789205508fe0f3900504de15da119c02f00360fec1ff422b853600bc00d802d004e1b5c2e9929724460d8c1fd42298b6e0ce43b641dd83ba0472113c4b5038e0b44385422583220e5c6f041fd8ece01540fe4223821a27d2107c5eb22e107ee81e80ce83bb178c067415b9e5616dc90185d303ba00ca07ec349124a003206dc615007903667cb803d81b2232446780db119a00f400f80ce81b7036446488cf096e036c43b80bf0a4a06ca06dc0d9119212dc07e88c3119e313c0ad80cf01b623120adc0d9003e232207ec0d91192233c1a480fd08f22034280817d019e177401e873b119a3b3c07b88c525861564428905b0781036646781fb189e1d14344873d0ed6015c008875b1186203405f815b0aa2233406c80cf08861f14462415b919e015c462846d02b604147ee863e83f7000c289851f1196115c05f41ef80da1762059c5c11e6e1cfc88982270bb100f611185510a52000c62787470d4600f4464921b11ad00f6294800303f61a6c02b85bd036600f410782e308ba22fc4658105213212cc2ad80b303de0a9201ec529000607ec34d85d509220b4401e81b504b210ec750403d80ae479c01e42238a52000c127420f80ae000c8b9884083f716f42948003215902fe0fd88e5044a239c46881b3017e22cc1748be50a360df447140bf80ae0894473806d03f62394107809b096e007c1118c1f218210ec05f4223844a239c03681b50445089646881fb11ca083c04d9033036a08a2107c8d1041e089447382298c26230402b81fb11ca0b9c98485e30c520a0434c82051d9e492447189f7194d08961148225041f083c02b42298a4206ca112c0570447479c46041cf8b66073c67c85ed050206d43499243049908767e6928083f73e5c0fd420f837a06ca103c55100c907ee47388d10a52000c6278485118107d638a81bd19a506ce2688f97112206cc445801100da015c0fa85f703f61c6c43f41fb83ea17e42fa85ef1f2e22440d9888b002201b402b888501ce075c2e541f590fe3e5c44881b3111600440368057052a07d415a8f4b0652041461988b083eb22040d9888b00ae004403691db10f6154444785e703ea22242af8333110907d60d9888b0aa2223c02b801100da476c43d823b0b3222320d9c01f1f2e010c0d941c9836a041480141c3820a21020d9c891110a22242af8056808b006c02241a5897a0a8a0d1c2c50451067626086dc823f3e0c08f418f88060c7a0c6c5c508a905f65bd843a82f3120c378417788e208ac116912e82eb17dc2f7856a82e33e5c087c10f12be259c0b8806d002205ce00f809a82e3259c627894d090a24fa0aac5c10ea20ba40da8154821f124448c896702e2010c23c895f0f02026c008810f088e220c2e983fd182a11f40ae847b05320784161816f85c2142a087c16f189e1d14344809b0022043c4af41718632259a0b7c06d000624b4008837d013614042c18349036a48bc7d5407b8bde01ea0b2c1b5090505662428aea82ab160c313414b8abe2ad2080c09b1f2e29844968a7d059216f4006903306fa29e45cc851b000e426472581f5020235da04dcabb1442052c57882e70b9223841e78a7701362bc20a5cb3b001201b47b381051fba404a0a4c55b2171) (ReplayFast.packedGroup 6 0xeca01fc3b1044213bc749402b8b6e114c37784b503cd009e00f8027096a49a424740279f2e009c27284b900024544015800d05f2096438682c9243a0162015c00122a2009c028870d0dde3ec40278576804f00040289151036a071c7cb803f004e00ac047814901b20d1c377800c807f3e5c8a8803f060e3dbc2bb403f803e00fc02886ef069e40aa01fd151001a0be40f482c911fe088400380590732035c74885c307be0da401f84ef017618ec07c4051803e014405e80c1091d01462d28f2b1f2e014419c82c880a301442d28f2b0122035c07d84928123048c03980fb028d01467cb82d100a2048c048807301f6003417c88ff07020082028c2d1003e06440b4800d00a105a61688005010a10ec21941619276249c8dc895a8293088440a88790f9e20cc2e18148811725e4045891c826f3e5c5818161136e04dc57f8aa7129e12ac39e869b242a283a0b0c15d015e058423f8af882c33e5c581813715fe253c28d84ab210e3fd439e855911be1a6c1f68aa707ba05a40da818502c22bf20c2c0f71832091c1a6868682d3178c507415d82ba253a0b0c1bd141d057630a8b03003e2bf40ae8a0e826f138c5078b03026e007c57e894f02bb1a7c553413789c62a9c09b8b010ac2283c581850f15fa48d42bb4137941e43042948aa702ba2c0c001806523ce15440da813682bb283c86085a10c262084553815d136e058467c855115fa035c6968ff1043a09ca0b0ca0f036a3fc451d415d8aa633e40da81bf026f3fc457e41298b5a187a093c443015d018603089aa823f07cc4ff40619582026c2cb89fc80170184005411b80c2097a08ac0612001042608481310e8e1a8c624828106122832084c109037a05c2084c06d02360424098873d022a450c2368a1c821304ac036811f1436125c08481371439047e09581310e7a0424703411ba262313a08ac005131903be4c691e7135503964da921b1355036684781e6813304743ab80ce811b2d7c2af8b448117157c4b44089821a42a2023c04700ff0394725404780fe011c00d8edf1bfa372c7258161171238ba043c565124d008646d80d911ee008402b408585a2045c112406181de021439e8131010e1dd403082e9010a316c0304087810a1cf40c2408581320454357868f010a021c045905d01121e5c2e6815d096e04a460f4089822a1abc0428089036a02340ae834901ed023608a80890d5e417408d40898d5e417407784070df61a6c044808d054a0a7c88981050b0a161c2c087d5023e01b40ae8ee10bd6049a08dc1bd0eed0456357811502d21fda04cc6af00c202240458098822b022435780610116309408a87a8813330943d44085810a03bc006811b013214ea08dc0ef001a068c357811a810b03bc006808502621cf43368875003e2f2c434408581de003404280998e461cfc098408581de00340cb878d0112022c042857d0b0a07bc39e869b0d5e02647f881b505ba0a7c3d4409980c2022c8fb8804810b03bc00681970f1a0234045853d0ab2021404c81a38e7a04c204cc0610112022c3578c2510090216077800d010a12d47f88d2d013201a413d8228832f02340459090830b03bc2de81310309063e0da82ca830b03bc2ec84ab00060df43c64169a0ba1ee208ac66d011204520aec7bf20ba20120adc1b5206504a63cb86fb0d361a3c044808d010e022c0da8235053e17ac2c3812788ca1ff208fc11f0fed046e237905d10150186044808b0f5e018484a87ec80c31ebc0308825003e046a030c1b50f5e018408dc827037a1dea030c7af01de157c40f84790922175416584bf00c20d248018191103249dc69a82d106e103be07786130d9603be08d886d179619ac80480ee8237217c30b8089010e11b40b4846d011202345d9846310a611ec36740998132144208ac0870d0503be409905d0f99037e008806d0aaa476c06f81bb22b60ad4194806d22b63f540f8903a81bf004403691db0aaa456c1c840d383f60472049c3ef000211d42dc90c503f204a4002800108ce075203ec2cf0322392a037c52b1415014617c806e809b001400840198f26034c3f4400587fa174c02880cd000a009400c859d0da607b200cc0050b7200bc02880cd004a006402685d307fa1062026cb7b186617c465182bd04cd006601285b907fa174c0178051019a001400c8093009a0e940ec82f4809b00c42ae401988f200642dc85d3000a0ff40d380cd229a073200cd2c70be20ff41b28367083a009402682f100320bd2026d225009a40ac1fe859d004a01442e981fd03d901361fe80050be2453401280df1855009600280cd00a24b1c95f83df101a00941b2804d0bde48948158bbd030e15b41258570809b4b1c1b285d307fa16e40d38679206e06b433d4025a57e4b1c1ef85b900b60da42f88f26800b013496380510ba60ff44068fd50eaa11f41a58025027e001415f404d901a3f74017800100fa0074026923680fb0334028802f0ba60ff42dc807d194603bc08a81ab098e1504218411580a201f4651809305a21f82077c05100fa174c2dc818e80fb000403e802507fa17c420e40258002029c02885d307fa10c460a831508f60f7c90e80ef0bde1bb49128025049a09dc81581870ad903be1fe85b902b6046a02ac05501bd0336028807b19460eb4028807b194612ec1fe80930ba630d41a18bc7019a))) (q (q (ReplayFast.packedGroup 6 0x5bc69e405798660e4c96340138116015c0a0813f0f12047421c81310e8e1a8c009808d826e486c4ff408b8baa04ac1684047801a0024066801f01ca01442ea837d05920234023808a81df0df400640e581fa033600880cb8196036453440cb81b2033406580091346008c4fa800d14b21c0c2218a9508ea1c840fc40cd8196002406c8a59090a0acc0498a948197002406c89f5051a2a0a046d033036a002404685190a3a249c4ad926b1295023681981b5001208840368525126e3eac491408b896e21dc0048925083e0d6203ac2b900e90226195800880d7041c0de91af00d501d67cb84f9011228445828b0d0abe04dc0468075160e03d406f808a80eb28442af8137096e01d460f8009036a110c1608aa8811b28442af8137001a2c2c098873d07aa022e00289b88113022c5b08089011a0032062c1b504b102260458b61023a022406580f5011b04840984089815e4a7c21e800908ae2d740448b5b0eb614d2044d033036a4504044408b818a2b5c06280f7011603d4568855f01be2b0c00289ae811702342de84b701ee022c03a8c1f001206d422181c321c5022e04680f7218212dc264852910ee002422182b320821d143a386890d46157c1828f6d093a212c17583e70016155c5f5808a811b03dc062808d001a04c439e84f915aa157c1ea8ac3019a26ba046c471001a04c439e80f709f2188c04680e501dd023600680f90aa2023207cc00d0abe00145a140f7940203160628a3d01f203dc253818d00da27c207cc003094d031626c926b01f203147f88221058e0b9c85e85c30eca1834307810d0ab611ec5b58b47257e063454940f981ee160c25340f78e5603d606c8011151903c6008871102610236002808c81df27642cb8b6481db4bbc12384b707fa11e4298852e81cb17ac10389d681bb096443b90b7067e0e6425b84df032a151206cc023017e0a9c008800d0bce1c8455681d70e4e2c3a05fc2a7001a036497382a70022175406e80bf07490376153837c81b3036489b855905d2170437b8f8681b313ac97385190012435c406848c817f0ba42ea83d72116203429340a581ba1272011c023099d02861118a8280470284011858b0b6a0b242db81cb18f6100407891d705d2335a050c58b0b260284138826f0ddd028601188fd1e7a48e418d8b8b00463cf42c880a11a0200242db81cb050216d462b8c6b0eba10041c6904c8143028401185f520aa16dc2da85b9039621cc1648f3d18f631cc3ae848d13010286011859301421bbc5508c730bea16442b9902d182902860119119197209bc01185b70b72079c00e802d1e7a028408c814d014a315a050c5b904de3cf4400409b8b6211fc1fb86c680c3170c0e980f480133e5c00480610142026c0b985ad002204c439e87470c46154457a82c7157d026e00480610142000c2f580bf01360044098873d01b211bc07292b11435039618e813081b3002405f8103013502fe00f80a181b21af40048061000602fc04d80d9218203b405080050df9028603080bf01360364860800901ca04c439e869b01de0404171810501420a92077c6bd01b103b692e81c902cd0366004806101b202fc04d85ad01ca04c439e869b0c4603b42a989c5131a157c02189c281db026c59a846f138e157c0b88b270372411c17140e58012018400640d9817e026c03080070086002409887470d4603bc00481310e7a1a6c07c927f02b102fe03080090b5a0044098873d0e7e02fc30f85750aa211bc3ad8005164d02fe087800880c3036404d80090022036400480ed026203943a380bf136a0b1c03040bf8012026c08480bf02621cf407b823b0c2e15cc00481310e763b3c03685590c32311c23d87830316129207bc6170136206c506875b226e03ec09b40e58136002409887470d46039400481310e8e1a8c07b921b13fa001407c40f78012283407b8aa4824704c439d8ecf0e7a1a6c03685e31f923cfc0558599036e0c0a087c6bd02074b24087410188e2271207dc18b095903de34f810e81db04c439e806d013616b42aa830d252a287206cc00901b203b407b801f001204c439e869b02e245fc2c39215096e042c1e98ab681f3052c08540f7803e087c098873d0df61bac25b80f901ee307c08183291436356c50e40f9803e047490789fd0742049450e40ed8012036409887470d4603b4077ca0d243627f2076c01f0012036403684b701da27142af89c3183e06d407740ed80120364098873d0d3612dc97785b70bce454427281b5053e0a4422940d9896e4984264810101b2056c00f8009141a46147d540d989920404004801f01b202cc3b08155223e432206cc0091e66435a065c4b724c102860dc810e810311cc05040099582002406589c9144e2b0459782e50102009459440cb95ee032c5134009965e29f4004801f02d62cda065c17103720a0c9848ac0818303b423740bb815e024693f80ce80b3051408e4051887a049a027c17b0c4500fe21e80e6805710340ee401985ce00040e74007a2a200ac17c82c903d2001c00682210032000447f80591d2200fc2778e9323760f8431d824d1d0e06d40fb816080570b2400680270b6e12d46968ff10b9e49a417c88ff25823a4414e82f1038a10142174027a2a216dc0288027017a03240658187064a00d47cb802b001a23fc16481e5000e3a4401f84b500d2) (ReplayFast.packedGroup 6 0x178c3c58e0680ef203401e801102621cf439f85ad037a019c2a885050c3d019e3ad8970803b019c027880d007a0044098873d0df61a6c03684c90baa17fc23b807500ee381c68c832907760e8403c840f003a394203cc0a9053e161c6944077901a004409887470d46008c0da82550502017c035c01102621cf43ad803c80cf004403681310e7a00f41e0832903ea20340978137090a2502027c80d009e00f400885d500ce19a4035802b05ce18fa035c10d0151019e01e801102621cf470381bd02621cf434d903d2182033c10585bb01c204da027c067101a00f400881310e7a1c5403680230baa01ac20482d100ee035462483291e46013c058808280ef1a6c8248e07207a06f44a4406b901a1754860801100da0b442548191022e15448248de080bb04c43a386a3142e451c055403d80d600f40088131004601d4017807708ae0044098806b00ea008c01e802f00ee0dac08e805d02621d1c351873b1d9e16f401592c308fe029403c846908720232052c2ed05e627ea03cc11b0d5a017e184813680bb017402f84fd0f8501de08e87450d12175479987c480d700f4033c5e70e62008a01ec01108de154401e8022809f3bd41248c48807b04c439e85ad000a013a015c06d213e01d2011c01102621d1c351802b0922037c0118077002204c439e869b0046178c483872b0021008e00881310e8e1a8c015849101be26244d483050612097423887950f32019c16f87450d121cf403685d50b5a3e74176855108f220344d880790012008c221825b007a0294035811480cf0044098873d0dd61a6c015849101be01b42d690c10c46154407d80bd00ce262205ec0110056124406f81310e7a16b486086230aa203ec3a386a3017a01de90d898a80570044098874700560b7c23b80e90aa21554264807707f20b1c4d840e9802204c439e85ad252a01d2015c4c9002200ac09840e182621d1c351873d0cda01b47618183061102f609d801080cf135423986f480af30bc016c01d00ae127c25080fd0312174c03382df005902462d180bc80cf000476e8079010610c4121928080af431400e402d803a11dc30b80790815007600e8091020203f403686f91f5e49b4680800900a23a8200ec091020203f4098873d0d361cfc2e98141027a057c09986f91f5e489400e802d2492085419d8056805b43040818128803b174c00e85a709124a6a00ec8370df23ebc2e9815f02664894016801b003a1c8403692d500ce064c0c0842d06c6140c00480511d51019e07080e90e7209541b1806706ee0022016c5d302be19f401692d503c200ca081c20105a6157c084409181221be40f386f91f5e03f4099811f0232000408090c102621d1c35187450d121cf434d86ef1a7a0a4460a847b0302197c3198255036a077414f81030119024637c80fd053202440d08faf0ddd024607e82990df204cc08f81190002040486081310e8e1a8c3a286890e7a1a6c09086ef0cae0a041848075026e024423f81028123024408e412182fe192c38e411f8232000468541198202430407e81310e7a19b42ea811900ea047c299847f023a02a40868230823f11fc86081310e7a1bac34d806d0baa048208cc101218203f409887450d121cf4375869b00da175408c811f0243047405484d50951047e06f90c10206263c484869f1359046686081310e8e1a8c3a286890e7a1a6c2ea8533021e040c4b68beb026d043e08e80a90213103483c410388721262080c0fd0ba64afc1fe848881fb004406c8a69001a033449a80fd08ae2a7207ec4ab090a296207dc13700da263c091811e813302641f4811c81ef03dc58c40f9884a00ca07ac0f506da44ba07bcae3149203dc85e40398072073207bc10d05aa2d5207ac5eb045e05b433786711e6e1b0c1528177061103ae0da817881cb00741a6809f0e31008e0118174817b008c0f5408b804614b2029c02300a5020e01181d680f3008c0d44077804607e2039c02304d9019e01181ac80af008c0d740458046480a01cc023034d00d601185a880571cf434d802a8027175400982d08053008c2d1833c8027050409f8029002610b402b807708f6008c3c490c102621cf437d8457258a01147f7930307ea01d4072827508bd004e0148013028204fc02b807707261e24492806d006a072c71f890b0872449c3994035804624942f381310e7a1a6c03685d306ba0004685867d005a0aa42138072805b008c01692030d5600e477d40298026050409f802900ce015c03b8f2106be0d8c1ae8079084e2df401185d32056123c01a80bd019219f413486ee80f304c439e869b00da1294039c0830175019e0148fef1e56008c03b813f00ae00a42168045258a100c191807300ea0fd423d80eb00ce04c439d8ecf0e861a0439e86fb00da2df41dd8ba1218211841dc85f70c4a1c4c04580c9030e1bbc19d81d100f2195a045d0c10e2611ec098873b1d9e1d0c340806d2042123c1a786ef0af2074403cc281040603da039c0331e1e02f45be848e8053174c09f805700f201dc1c9822b00e610b49628403005200cc787808f017a0ebc247402988f60504033819d01ca03d4014808a81eb0fd423d8f1b03be03d400081d100ea04c439d8ecf0e861a0439e86fb00da195c140878904064304389846101ef1ffc7e4877e81eb102c147857707624082072ccbb0117)) (q (ReplayFast.packedGroup 6 0xc005802f0baa0024036802300221d2402c83e50056039c45740238016000c0118025006900ee0168142806b00442f3802f000228b4041806b00e90096001800b004640cc4929151096e422497785e70451008e00d801d0022008c52389f50c562812011c0490005002e008800b0046009406c89f4804b008c0058011132a0074098873d0e8e1a6c3518a05230e00f2011c0230016007c627873b1d9e00ec0018075258615640ff40238016006c00e801100da146c0268a468017006c00e80110016072c0118025037200fc01a806d0a36036454e403f8022175408b8dcd054a379434882cd0e8e04c201ac01d004a06e400581cb005a38fa012c0230016006c00e801113c22734299851b01ce110430b8899005a15c2011c00b0036203423e80cc8017007400581b9000612dc00f804d02621cf434d829f03ba161c02f400b803e009400184b710ee01340058c1f1ef603b2005c01b189e1d1c35187450d12000c294801d00221754860820d253e273c4db879b015e16fc7b68305213212a424e82eb050a002c2ab401b81de006c0118299000600c611d92490ac2185c91985788037006c098873d0d361abc01180032492081403a803105360a6495b80950522169c3a286890e763b3c008803505422854502847f1f9100d600885d5020a06643e28d0107c900c608e90d5019d008e0018023097a01d42f386b70ba200d41fa81310e763b3c39e86fb0d361a740284023800608ec00184bd0036179c35b85d1006a0fd40118031007e12f498180b90192084c0f1849b0bc24b5201fc003006f11dc2b086170e3e15e2018c1310e7a1a6c2ea810e8047000c25e807507a604c200dc003097a3fc4924806920b200367f892490ac20342001c05d009e000c08e8043001a27fc01b8074801b013c02e800d02621d1c3518003023a010c39e86fb243604dc0a880748007013c021802300ba033c0278065007e01ec8a8800d02621d1c35187430cc6000c2af81370ff20c1406b82e100360a6c01486ef199a00c2011c00d004604c201fc00d026203740048071007e008e39e869b24fe008a01fc003007e26b42a98aca80e30034098873d0d360b8c22e8105054a06d432a406b806e0472033c7c5015d01960068713009e017400681310e7a1a6c86082e3020a11c4069405d803e013e031805d000612a423c806522d6013c1008003189e1cf434d82a508161032032c075101a00240018c4f0e8a1a243bc406388da01d202ec00300c60074027805d08e612a202ec00300ba313a031c04f0816004429985530181017600889cd043204da02bd27f08dd013e006804f0006313c39e869b00ae0024031800500b9018e0088a05051a0014563405788ee01d42de8011101a017456385db00ae036a02ec617002201740ae927f1429013e008804f0006313c3a386a3019e486c587404f801a01d4001909f006e004400288ae807b00444de9215142900de21c83d117f90096036804c803b00f4008804f003a208c01e801d002211c402789450b5a255406c893502621cf43a3869b0c461a8c2f1903d0612041c116888b004a243200ec04f00ca007402381310e7a1a6c01b81b5054a041414f8587007a11e417180b500bf0f4c03a4037806e007602f804f00c600f45fe87470abe0072032c05f009e203403180650b0606d416040658bba1cf434d80c50bc5018e027803d0abe250202fc03d08860024406803d0872013c24885d51282017c036814f01660bbc3608305026d017e01e8443001203148f3404f80be203402381310e8e1a8c027891480bf245401e891b08722ff43a386a3009f486c48b403d809e00f4098873d0d36017c031811d01a6033c08385e3031e06ca031c01f009d017e027803d02621cf434d801f00a302ec08e404f802200f4098874712aa0b1c4a2404d81ba011a01ec00d007a012625b8877008d00f60088955017e24d2018c1d1159610ac5644023890a04da00ec2c7026d0046026801102621cf401e801d0d36008c2f181bd0062081c0334023807a0044098873d0d3600742f181bd009a141200ec0230022001400881310e7a1bac00e800900ea16340188acb0aa24be40324031804600042f3808300461324027807500a2090411c828900920044264803d009e008c098873d00da06d468c801d0d36178c085803100120cac37d85d500be486495b802f074201e202fc01d00120044036803d041e04c439e8d190652017a028c01d0012008c00884c9007a013c098873d00da06d468c83290d36178c2f380830216083c01892490ad2014405b82fb00bf0dd40784051a49200c42b4867900a2055c12883ed013a066a028c009090e01c2027c02300220014027404d809a008a027c04f003a0024140801102621d1c351873d0dd601d42c6805e809f312400e800900a2175400881310e7a1bac03680750b1a02a4730801102621cf4375801d001201d42c6803d037a166c015401d80ee008c00e808f009e00f400881310e7a1a6c036806b1a320ca4052829f0b0e023403a81310e763b3c39e86fb0d36077496185590e5e018a052c5e7049208f4041807502621cec767873d0df61a6c0ee92c3053e15642c3872f0a8d023623b8c2f0316145a035c80d007a06f400881310e8e1a8c03581370b360c1203bc077101a00f400881310e7a1a6c38a806d1fe6) (q (ReplayFast.packedGroup 6 0x172006c0bb001a005614a805c801b001c06284af002a0034023809b00c9005602f809b0021003e0058007018a154401f84570176170c2578555007a02f40168023001b0a5c2f481d309ea0abc353845900e9002e00380c50aaa002c009805c8017001c0008d0b018a154401f83170bce0034022800b0a96084407c400b800e03142a8803f0bce000404183a100ea003c1f6821100160684129824d076e01ca005c29900ba005437781b505c2002c34c8f412012143405a400f800e03142a8803f0bce0004041800d008a0214685831700660d0400b400d8b46179c000808308ae4b1460a835f001a027c1a083bb032a14fc2478579030e01aa006c5a3258a0d7c60a84c50b4a00042f3808308ae174c01c870d20561bba003c00f001a04d443b8007004e0292006c00f22a20e64000806d00f600a401f92ef096e00344929033015a02ec1df822901620be416480408053003c8a88399000201740368529000e009c014875f0d36002c0da80a71fe20e7c274870d0cfa428c39a834f0ddd00a6007805d0a52001c00f915107320004036807b005200bc06780b700de177c03a4029812a02a433e802901e602ec0598ca6805f003c02e801f0a52009c0039151000201b4086802f00de305404e8028805f01745c18074801f01d406e805d003e003c01a80cf016e00f423f806f0d7233c42a983a10dd200fc95b8c191d9e219c05d400f81ba017400f802f0aa6003c01f402f80b2014410685c6801f007c07f80af00e2054c00590950d320814007860a803702dc2b38086802700f402780bf2179002e2f180b70549002600180d2800b3e5c02180c5101a0024048800506620f5c03c40099f2e0024009800500f900267cb800b00c6000400481b500860314406800507fa3f747ea8337022246ac01f85e71a160adc02982c903420fb42e7873701620be402080ba8027024c005c043039600261fe800906524582004c00b1fba04147cb8043018a00140048555003600b2005cf970026010c06280630002029c7ee8fd5056e0ca4005401b8aaa0174857804e80273e5c00282cf0036064471e8f9700860014009802080373e5c00282cf101a012c1f7401380fe01a400991670035002e02680a704220d6c0ed40099f2e018c02180c501723c32002c04308f2309c0028b7b079e0152002c063018a309c00283fd101a00245bd92bf258e044c194847b062a00bc1bd800b24ae13740248208805f016c6138005039604fc05c830b00ae216c0174009984e01541f7880d02fa00840318005018a04141fe807722861374051865d0e1204746a78009027101de0828025007a3d1c03a400ba1be028400580768147018c06280a322861c243e28074814703142aa811d019e06fc14a8263187203041d2407780ba1d3476780251eb218b403b85810b8602ec05180c18a9a00fa05bc10d006902d606790a7006902962d18c1480e301c402c81b90021028e06284b10aa2437c26b81b1018101fe06281bd00d101e6062803f0aa216bc05b80a280973a740258d7700f23a82025c07f0095019e7ce86bf00cd00261c180088123148c004408b887e002203cc38d001101be21b800880db071c07240298b3e00a2003cf97000d01ae2ce809080d301e4031808d00ba01a486f80e280d3018c02e8043011a420c071807880cf2fac00e405d80ea01bc03c808d00ba0b1c380405d80f21c8402e803f0aa6154401280c500f6020c021811d02a201c202ec079011a0b9c390805d040a492405d85c300ce1564849406790a2151c06283a10aaa2ecc62a802500e2024c08e405d8bce01e417382db0d261d94033805d0c1e11fc041811c80bb17ac2bf860300b9019e17385eb1156329c2bf80bb0186119202ec4610e021a1434987631499015e045805a809b067c01f402f85e200bc01f80c50142181c02e403f807e015c049806b000a01a201fc04d00ae01b423c846f007e019c05a916b01e900fe237806d003e03140df926b007d01ae03680a51c51015e01f806b00da486c35f869b00ad000e001907c8133000c04c40c5800603da060c00302c502160018084810f000c043402180060082051c003014501be001806e817f000c2b140bd80060c8205dc003044102e6001875c816f000c3a040b5800613fa059c003082502c600188fe8157000c1d340a98006484a052c00316d5028600187ce813b000c437409580062152047c003156502360018a1880f3000c5054077800627e2038c003146501b60018b1c80d7000c5ac406980062a8a033c00316e901960018a8880bf000c4bf405d80061e4a02cc00313a5014600189de809f000c4e0404d8006279a024c0030f45011e0018a9a807f000c574403d800626ca01dc00314bd00d60018acc805f000c40a402d8006269a015c0031295009600189968047000c488401d8006249a00dc00312b5004e001893a8023000c4b9400b85c20822001c003002204d40018011124a40cc0059151096e422497785e70452011a008c023003600740088013004a036454e851b0601009600880130196203406c80a08027000c005802f0022004c6e681310e8a1a2439e86eb005e00042f38011010601d42658cf100cd004e01281310e7a1a6c001800b005e01b4000802d025a00ac01d80131ca100ae01180030bce0044082903d158e157c04180ce804b) (ReplayFast.packedGroup 4 0x1f2e00140019083000e000401a806301c500060348001000e0202000c0010007023409b9083000e018c2f6869124fe023a000d083000e018c00080090006002c009801b01e9002e03380248013002400080630652420c003801f018a002c012801d1dea17b404b868b046d002e00f80b900c6043400385fc8007047403180070006331c06740098002018c8418059000e188c35f8beb00210006841806900c6001c30f85ed1e6e002405b82a500020592004c06900c60064003c00d00ba0a540078007018a154401f85eb0016002405d9249256e08141d0807501320b5c23f86b30d261a143b290e108bd002e006800b00ba0a540078007018a17ac05482e7011246140558cea80130034004815300e90026006805d052a003c16c86b10d263cdc3b28009018e01d2007c00d0016001c0628551007e155468a800f00b201d400a808b0f1200840c59136802b0fdc06280890aa200fc2f58017017612bc2e180150b11005e0188213006d003e00380c50aa21d2401f400d800e03142a8803f0bce00340418001000e03142aa803c801b001c0628555007a002c00380c50bd6023c01a80cf011201bc02e80b70436105c00080ea8017001c0628551007e179c00780010106002c05884570176170c03a80bb001a023c015803b00c2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31762 : (runProg 6 (evenMask 217) (s31762,get4 s31762 0) p31762).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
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
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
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
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h14 h16 h28 h30 h63 h64 h75 h78 h84 h90 h93 h96 h102 h104 h107 h108 h109 h116 h120 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u38 := (R u102 Z1924 102)
  have u43 := (R u107 Z2189 107)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s31762 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4394 u93 93),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z989,(R (R (R Z5332 u90 90) u93 93) u109 109),Z989,Z989⟩,⟨(R u121 Z2119 121),Z6142,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 (R Z3210 u118 118) 126),(R Z7140 u104 104),(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨(R Z191 u84 84),(R (R Z4755 u84 84) u96 96),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1182,Z5466,Z1182,Z1182⟩,⟨Z2405,Z6376,Z2405,Z2405⟩,⟨Z3512,(R (R Z7650 u28 28) u116 116),Z3512,Z3512⟩⟩,⟨⟨(R u65 Z431 65),Z4889,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5613 u96 96),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2655,(R Z6612 u104 104),Z2655,Z2655⟩,Z3741⟩,⟨⟨(R u71 Z740 71),(R Z5178 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1830,Z5950,Z1830,Z1830⟩,⟨(R u57 Z2941 57),(R Z6861 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4144 u84 84)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4432 u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1077,(R Z5357 u90 90),Z1077,Z1077⟩,⟨(R Z2186 u108 108),(R Z6202 u75 75),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3323,(R (R (R Z7283 u75 75) u104 104) u108 108),Z3323,Z3323⟩⟩,⟨⟨(R Z294 u78 78),(R Z4789 u90 90),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5499,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2490,Z6428,Z2490,Z2490⟩,⟨Z3569,(R (R (R Z7764 u28 28) u108 108) u116 116),Z3569,Z3569⟩⟩,⟨⟨Z514,(R (R Z5082 u84 84) u90 90),Z514,Z514⟩,⟨(R u65 Z1701 65),Z5665,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2681,Z6664,Z2681,Z2681⟩,Z3800⟩,⟨⟨(R u65 Z840 65),Z5215,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1871,Z6004,Z1871,Z1871⟩,⟨(R u121 Z2960 121),Z6890,(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4240⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4495,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1108,(R Z5398 u90 90),Z1108,Z1108⟩,⟨Z2258,Z6260,Z2258,Z2258⟩,⟨Z3380,(R (R Z7413 u16 16) u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u71 Z326 71),(R Z4814 u93 93),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1392 u75 75),(R Z5530 u93 93),(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨(R u121 Z2548 121),Z6484,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3616,(R (R Z7851 u108 108) u116 116),Z3616,Z3616⟩⟩,⟨⟨Z589,(R (R Z5105 u84 84) u93 93),Z589,Z589⟩,⟨(R u102 Z1751 102),(R Z5761 u109 109),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2758,(R Z6738 u28 28),Z2758,Z2758⟩,Z3861⟩,⟨⟨Z884,(R Z5245 u96 96),Z884,Z884⟩,⟨(R (R (R u102 Z1976 102) u104 104) u118 118),(R Z6042 u16 16),(R (R (R u102 Z1976 102) u104 104) u118 118),(R (R (R u102 Z1976 102) u104 104) u118 118)⟩,⟨(R u57 Z3022 57),(R Z6961 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4292 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4644 u109 109),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1141 7),(R Z5431 u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2318 u61 61),(R (R Z6310 u16 16) u28 28),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3437,(R (R Z7562 u108 108) u116 116),Z3437,Z3437⟩⟩,⟨⟨(R u71 Z362 71),Z4843,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1553,(R Z5572 u93 93),Z1553,Z1553⟩,⟨Z2596,(R (R Z6550 u28 28) u104 104),Z2596,Z2596⟩,Z3689⟩,⟨⟨(R u14 Z657 14),(R Z5132 u84 84),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1797,(R Z5821 u109 109),Z1797,Z1797⟩,⟨(R u120 Z2852 120),(R Z6808 u28 28),(R u120 Z2852 120),(R u120 Z2852 120)⟩,Z3883⟩,⟨⟨Z958,Z5298,Z958,Z958⟩,⟨(R u71 Z2022 71),Z6092,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z3120 u108 108),(R (R Z7072 u16 16) u28 28),(R Z3120 u108 108),(R Z3120 u108 108)⟩,Z4342⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4404 u93 93),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1044,(R (R Z5336 u90 90) u93 93),Z1044,Z1044⟩,⟨Z2140,(R Z6154 u108 108),Z2140,Z2140⟩,⟨(R u63 Z3231 63),(R (R Z7163 u104 104) u108 108),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4761 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1207 u56 56),Z5471,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R Z2423 u43 43),(R Z6386 u108 108),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3522,(R (R Z7695 u28 28) u116 116),Z3522,Z3522⟩⟩,⟨⟨(R u14 Z453 14),(R Z5063 u84 84),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R Z5627 u96 96) u109 109),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R Z2661 u116 116),(R Z6624 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3759⟩,⟨⟨Z791,(R (R Z5194 u90 90) u93 93),Z791,Z791⟩,⟨Z1834,Z5968,Z1834,Z1834⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z6867 u116 116),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,(R Z4168 u84 84)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4448 u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1083,(R (R Z5374 u90 90) u109 109),Z1083,Z1083⟩,⟨(R u107 Z2232 107),(R (R Z6218 u75 75) u108 108),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3337,Z7340,Z3337,Z3337⟩⟩,⟨⟨(R u7 Z306 7),(R Z4794 u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1352,(R (R (R Z5513 u93 93) u96 96) u109 109),Z1352,Z1352⟩,⟨(R Z2504 u104 104),Z6440,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3575,(R (R Z7792 u108 108) u116 116),Z3575,Z3575⟩⟩,⟨⟨(R Z519 u43 43),(R (R Z5088 u84 84) u93 93),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1712,Z5670,Z1712,Z1712⟩,⟨Z2719,(R Z6680 u104 104),Z2719,Z2719⟩,Z3823⟩,⟨⟨(R u65 Z849 65),(R (R Z5222 u93 93) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1894 u38 38),(R Z6016 u108 108),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u121 Z2964 121),Z6894,(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R (R Z4259 u90 90) u93 93)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4508,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1116,(R Z5406 u90 90),Z1116,Z1116⟩,⟨Z2262,Z6272,Z2262,Z2262⟩,⟨Z3386,(R (R (R Z7449 u16 16) u28 28) u108 108),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z330 71),(R Z4820 u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R Z5546 u93 93),(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨Z2560,Z6508,Z2560,Z2560⟩,Z3632⟩,⟨⟨(R (R Z597 u75 75) u108 108),(R (R Z5111 u84 84) u93 93),(R (R Z597 u75 75) u108 108),(R (R Z597 u75 75) u108 108)⟩,⟨(R u102 Z1755 102),Z5768,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R Z2767 u118 118),(R Z6744 u108 108),(R Z2767 u118 118),(R Z2767 u118 118)⟩,Z3866⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5256,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1986 7),Z6050,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z3046 121),(R Z6990 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4300 u90 90)⟩⟩,⟨⟨⟨Z160,Z4659,Z160,Z160⟩,⟨(R u7 Z1148 7),(R Z5437 u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u62 Z2351 62),(R Z6328 u16 16),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3447,(R Z7588 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R u71 Z368 71),(R Z4860 u109 109),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u63 Z1560 63),(R Z5582 u93 93),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R (R Z2612 u116 116) u118 118),(R (R Z6564 u28 28) u116 116),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,Z3707⟩,⟨⟨(R (R (R u14 Z676 14) u16 16) u30 30),(R (R Z5149 u84 84) u109 109),(R (R (R u14 Z676 14) u16 16) u30 30),(R (R (R u14 Z676 14) u16 16) u30 30)⟩,⟨Z1814,(R Z5830 u109 109),Z1814,Z1814⟩,⟨(R u120 Z2858 120),(R Z6825 u108 108),(R u120 Z2858 120),(R u120 Z2858 120)⟩,(R Z3988 u90 90)⟩,⟨⟨(R Z967 u84 84),(R (R Z5313 u90 90) u93 93),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R Z2051 u38 38) u56 56),Z6106,(R (R Z2051 u38 38) u56 56),(R (R Z2051 u38 38) u56 56)⟩,⟨(R u62 Z3188 62),(R Z7103 u108 108),(R u62 Z3188 62),(R u62 Z3188 62)⟩,Z4364⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4414 u93 93),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1056,(R (R (R Z5344 u90 90) u96 96) u109 109),Z1056,Z1056⟩,⟨Z2157,(R (R Z6174 u16 16) u75 75),Z2157,Z2157⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R (R Z7192 u16 16) u28 28) u75 75),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4766 u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1235,(R Z5484 u109 109),Z1235,Z1235⟩,⟨Z2454,(R Z6396 u116 116),Z2454,Z2454⟩,⟨Z3534,(R (R Z7739 u28 28) u116 116),Z3534,Z3534⟩⟩,⟨⟨Z470,(R Z5071 u84 84),Z470,Z470⟩,⟨(R u1 Z1672 1),(R Z5634 u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2665,(R Z6636 u104 104),Z2665,Z2665⟩,Z3764⟩,⟨⟨(R (R Z807 u78 78) u96 96),(R (R Z5200 u90 90) u109 109),(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨Z1838,Z5980,Z1838,Z1838⟩,⟨(R u121 Z2952 121),(R (R Z6879 u108 108) u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4176 u84 84)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4463 u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1095,(R Z5378 u90 90),Z1095,Z1095⟩,⟨(R (R u107 (R Z2239 u75 75) 107) u108 108),(R Z6232 u75 75),(R (R u107 (R Z2239 u75 75) 107) u108 108),(R (R u107 (R Z2239 u75 75) 107) u108 108)⟩,⟨Z3352,(R Z7365 u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z317 7),(R Z4800 u96 96),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1364 u28 28),(R (R Z5517 u93 93) u96 96),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u57 Z2512 57),(R Z6456 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3593,(R (R Z7808 u104 104) u108 108),Z3593,Z3593⟩⟩,⟨⟨Z555,(R (R Z5094 u84 84) u109 109),Z555,Z555⟩,⟨(R u102 Z1739 102),Z5687,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨Z2729,(R Z6692 u108 108),Z2729,Z2729⟩,Z3833⟩,⟨⟨(R u65 Z856 65),(R Z5231 u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u102 Z1903 102),(R Z6024 u116 116),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6898,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R (R Z4264 u90 90) u96 96)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4582,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1126 u118 118),(R Z5419 u93 93),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R Z2267 u43 43),Z6284,(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3422,(R (R (R Z7484 u16 16) u108 108) u116 116),Z3422,Z3422⟩⟩,⟨⟨Z334,(R Z4826 u96 96),Z334,Z334⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R Z5560 u93 93) u109 109),(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,⟨Z2573,Z6524,Z2573,Z2573⟩,Z3644⟩,⟨⟨(R u14 Z606 14),(R (R (R Z5119 u84 84) u96 96) u109 109),(R u14 Z606 14),(R u14 Z606 14)⟩,⟨Z1762,Z5774,Z1762,Z1762⟩,⟨(R u62 Z2777 62),Z6770,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3875⟩,⟨⟨Z917,Z5273,Z917,Z917⟩,⟨(R u7 Z1993 7),Z6066,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3059 121),(R Z7033 u108 108),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4313 u93 93)⟩⟩,⟨⟨⟨Z164,Z4675,Z164,Z164⟩,⟨(R u71 Z1163 71),Z5444,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u62 (R u14 Z2364 14) 62),(R Z6340 u16 16),(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3456,(R (R Z7592 u28 28) u104 104),Z3456,Z3456⟩⟩,⟨⟨(R u1 Z392 1),Z4864,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u63 Z1568 63),(R Z5592 u96 96),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨Z2623,(R Z6584 u104 104),Z2623,Z2623⟩,Z3715⟩,⟨⟨(R u7 Z716 7),(R Z5153 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1822,Z5841,Z1822,Z1822⟩,⟨(R u120 Z2913 120),(R Z6841 u28 28),(R u120 Z2913 120),(R u120 Z2913 120)⟩,(R Z4124 u84 84)⟩,⟨⟨Z973,(R (R Z5319 u90 90) u109 109),Z973,Z973⟩,⟨(R Z2055 u56 56),Z6114,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u126 Z3198 126),(R Z7118 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩,(R Z4374 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4423 u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1073 u93 93),(R (R Z5350 u90 90) u96 96),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z2171,(R Z6188 u75 75),Z2171,Z2171⟩,⟨Z3317,(R (R Z7248 u28 28) u75 75),Z3317,Z3317⟩⟩,⟨⟨Z259,Z4778,Z259,Z259⟩,⟨(R u121 Z1276 121),Z5490,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2477 u16 16) u64 64),(R Z6412 u28 28),(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3563,(R (R Z7757 u28 28) u116 116),Z3563,Z3563⟩⟩,⟨⟨(R Z490 u90 90),(R (R Z5076 u84 84) u90 90),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R u65 Z1694 65),(R Z5641 u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2674,(R Z6648 u116 116),Z2674,Z2674⟩,Z3780⟩,⟨⟨Z811,(R Z5208 u93 93),Z811,Z811⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z5992 u28 28),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u121 Z2956 121),(R Z6886 u16 16),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4200 u93 93)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4488,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1103,(R (R Z5392 u90 90) u109 109),Z1103,Z1103⟩,⟨Z2254,Z6248,Z2254,Z2254⟩,⟨Z3359,(R (R Z7393 u108 108) u116 116),Z3359,Z3359⟩⟩,⟨⟨(R u71 Z321 71),Z4806,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1385,(R Z5525 u93 93),Z1385,Z1385⟩,⟨(R u121 Z2541 121),Z6472,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3611,(R (R Z7825 u104 104) u116 116),Z3611,Z3611⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R Z5098 u84 84),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨(R u102 Z1744 102),Z5693,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R Z2741 u61 61),Z6708,(R Z2741 u61 61),(R Z2741 u61 61)⟩,Z3854⟩,⟨⟨Z875,(R (R Z5239 u96 96) u109 109),Z875,Z875⟩,⟨(R (R (R u102 Z1971 102) u104 104) u118 118),Z6032,(R (R (R u102 Z1971 102) u104 104) u118 118),(R (R (R u102 Z1971 102) u104 104) u118 118)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6920,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4275 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4628 u109 109),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1132 7),(R Z5425 u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2308,(R Z6296 u16 16),Z2308,Z2308⟩,⟨Z3428,(R Z7512 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z340 7),(R Z4834 u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5566 u93 93),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2582,(R Z6536 u28 28),Z2582,Z2582⟩,Z3651⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R (R Z5123 u84 84) u96 96),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R Z1790 u43 43),Z5784,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2825,(R (R Z6783 u16 16) u28 28),Z2825,Z2825⟩,Z3879⟩,⟨⟨Z941,(R Z5288 u109 109),Z941,Z941⟩,⟨(R u71 Z2016 71),(R Z6082 u104 104),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z3093 u28 28) u64 64),(R (R Z7049 u75 75) u108 108),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,Z4322⟩⟩,⟨⟨⟨Z185,Z4716,Z185,Z185⟩,⟨(R u71 Z1171 71),Z5449,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u126 (R u102 Z2391 102) 126),Z6350,(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨Z3501,(R Z7596 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u65 Z418 65),Z4883,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1601 u93 93) u96 96) u127 127),(R (R Z5609 u96 96) u109 109),(R (R (R Z1601 u93 93) u96 96) u127 127),(R (R (R Z1601 u93 93) u96 96) u127 127)⟩,⟨Z2632,(R Z6596 u116 116),Z2632,Z2632⟩,Z3733⟩,⟨⟨(R u7 Z723 7),(R (R Z5170 u84 84) u109 109),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1826,Z5906,Z1826,Z1826⟩,⟨(R u120 (R (R Z2928 u104 104) u118 118) 120),(R Z6852 u108 108),(R u120 (R (R Z2928 u104 104) u118 118) 120),(R u120 (R (R Z2928 u104 104) u118 118) 120)⟩,(R (R Z4136 u84 84) u93 93)⟩,⟨⟨Z980,(R Z5325 u90 90),Z980,Z980⟩,⟨(R u57 Z2100 57),(R Z6130 u28 28),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3203 126),(R (R Z7132 u28 28) u104 104),(R u126 Z3203 126),(R u126 Z3203 126)⟩,(R Z4384 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4396 u93 93),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z995 u28 28),(R (R Z5333 u90 90) u93 93),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6144,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u63 Z3228 63),(R Z7141 u108 108),(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R Z192 u84 84),(R Z4756 u84 84),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1193,Z5467,Z1193,Z1193⟩,⟨(R u63 Z2409 63),Z6380,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3517,(R (R Z7678 u104 104) u108 108),Z3517,Z3517⟩⟩,⟨⟨(R Z436 u75 75),(R Z5058 u84 84),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5615 u96 96),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2658,(R Z6614 u108 108),Z2658,Z2658⟩,Z3753⟩,⟨⟨(R u71 Z745 71),(R Z5181 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1831,Z5958,Z1831,Z1831⟩,⟨(R u57 Z2945 57),Z6863,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4152 u84 84)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4442 u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1079,(R Z5358 u90 90),Z1079,Z1079⟩,⟨Z2187,(R Z6208 u75 75),Z2187,Z2187⟩,⟨Z3325,(R (R Z7303 u16 16) u108 108),Z3325,Z3325⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4791 u90 90) u109 109),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1312 u28 28),Z5504,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R (R Z2501 u104 104) u108 108),(R Z6432 u104 104),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨Z3570,(R (R Z7765 u28 28) u108 108),Z3570,Z3570⟩⟩,⟨⟨(R Z515 u43 43),(R (R Z5083 u84 84) u90 90),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u65 Z1703 65),Z5666,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2682,(R Z6668 u116 116),Z2682,Z2682⟩,Z3805⟩,⟨⟨(R u65 Z843 65),Z5216,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1885,Z6008,Z1885,Z1885⟩,⟨(R u121 Z2961 121),(R Z6891 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4248⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4496,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1110,(R Z5399 u90 90),Z1110,Z1110⟩,⟨Z2259,Z6262,Z2259,Z2259⟩,⟨Z3382,(R (R Z7444 u16 16) u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z327 71),(R Z4816 u93 93),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1393 u75 75),(R (R Z5543 u93 93) u109 109),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨(R u121 Z2550 121),(R Z6488 u116 116),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3618⟩,⟨⟨(R (R Z594 u75 75) u108 108),(R (R Z5108 u84 84) u93 93),(R (R Z594 u75 75) u108 108),(R (R Z594 u75 75) u108 108)⟩,⟨Z1752,(R Z5762 u109 109),Z1752,Z1752⟩,⟨Z2761,Z6739,Z2761,Z2761⟩,Z3862⟩,⟨⟨Z887,Z5248,Z887,Z887⟩,⟨Z1977,(R Z6044 u16 16),Z1977,Z1977⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z6978 u108 108),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,(R Z4293 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4650,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1143 7),(R Z5433 u96 96),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2319 u61 61),(R (R Z6312 u16 16) u28 28),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3443,(R Z7568 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u71 Z363 71),Z4844,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1554,(R Z5575 u93 93),Z1554,Z1554⟩,⟨(R (R Z2607 u116 116) u118 118),(R (R Z6554 u28 28) u108 108),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,Z3691⟩,⟨⟨(R u14 Z661 14),(R Z5133 u84 84),(R u14 Z661 14),(R u14 Z661 14)⟩,⟨(R u107 Z1799 107),(R Z5823 u109 109),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u120 Z2854 120),Z6811,(R u120 Z2854 120),(R u120 Z2854 120)⟩,Z3885⟩,⟨⟨Z961,Z5301,Z961,Z961⟩,⟨(R u71 Z2023 71),(R Z6094 u116 116),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z3121 u108 108) u116 116),(R (R Z7078 u16 16) u108 108),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩,Z4353⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4407 u93 93),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1046,(R (R Z5338 u90 90) u93 93),Z1046,Z1046⟩,⟨Z2147,(R Z6162 u116 116),Z2147,Z2147⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z7168 u108 108) u116 116),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4762 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u120 Z1212 120),(R Z5481 u109 109),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u107 Z2432 107),Z6390,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3524,(R Z7701 u108 108),Z3524,Z3524⟩⟩,⟨⟨(R u14 Z457 14),(R Z5066 u84 84),(R u14 Z457 14),(R u14 Z457 14)⟩,⟨Z1659,(R (R Z5628 u96 96) u109 109),Z1659,Z1659⟩,⟨(R Z2662 u116 116),Z6628,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3760⟩,⟨⟨Z802,(R (R Z5195 u90 90) u96 96),Z802,Z802⟩,⟨Z1835,(R Z5970 u16 16),Z1835,Z1835⟩,⟨(R u121 Z2949 121),(R (R Z6874 u104 104) u108 108),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4170 u84 84)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4452 u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1088,(R Z5375 u90 90),Z1088,Z1088⟩,⟨(R (R u107 Z2236 107) u108 108),(R Z6224 u75 75),(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨Z3339,(R Z7349 u108 108),Z3339,Z3339⟩⟩,⟨⟨(R u7 Z314 7),(R Z4795 u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1358,(R (R Z5514 u93 93) u96 96),Z1358,Z1358⟩,⟨(R (R Z2505 u104 104) u108 108),(R Z6444 u116 116),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨Z3579,(R Z7798 u104 104),Z3579,Z3579⟩⟩,⟨⟨Z546,(R (R Z5089 u84 84) u96 96),Z546,Z546⟩,⟨Z1726,(R Z5680 u109 109),Z1726,Z1726⟩,⟨Z2722,(R (R Z6682 u104 104) u116 116),Z2722,Z2722⟩,Z3824⟩,⟨⟨(R u65 Z851 65),(R Z5223 u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1895 u38 38),Z6018,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨Z2965,Z6895,Z2965,Z2965⟩,(R (R Z4260 u90 90) u93 93)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4557 u109 109),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1119,(R Z5410 u90 90),Z1119,Z1119⟩,⟨(R Z2264 u43 43),(R Z6276 u104 104),(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3388,(R (R (R Z7451 u16 16) u28 28) u116 116),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z331 71),(R Z4821 u93 93),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1443 u90 90) u96 96),(R Z5547 u93 93),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨Z2566,Z6512,Z2566,Z2566⟩,Z3633⟩,⟨⟨Z599,(R (R Z5113 u84 84) u93 93),Z599,Z599⟩,⟨(R u102 Z1756 102),Z5769,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R Z2769 u118 118),(R (R Z6749 u16 16) u75 75),(R Z2769 u118 118),(R Z2769 u118 118)⟩,Z3868⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5270,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u7 Z1987 7),Z6052,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R (R Z6999 u28 28) u116 116),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩,(R Z4306 u90 90)⟩⟩,⟨⟨⟨Z161,Z4666,Z161,Z161⟩,⟨(R u7 Z1149 7),(R Z5438 u96 96),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u62 Z2354 62),(R (R Z6330 u16 16) u104 104),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3451,(R Z7589 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R Z386 u104 104),Z4861,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u63 Z1562 63),(R Z5588 u96 96),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨Z2613,(R Z6568 u28 28),Z2613,Z2613⟩,Z3708⟩,⟨⟨(R (R u14 Z677 14) u30 30),(R Z5150 u84 84),(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨Z1818,(R Z5833 u109 109),Z1818,Z1818⟩,⟨Z2863,(R Z6829 u28 28),Z2863,Z2863⟩,(R Z3996 u93 93)⟩,⟨⟨(R Z968 u84 84),(R (R Z5314 u90 90) u96 96),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z2052 u38 38),Z6108,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u62 Z3191 62),(R Z7108 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩,(R (R Z4370 u93 93) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4415 u93 93),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1062,(R (R Z5345 u90 90) u96 96),Z1062,Z1062⟩,⟨Z2159,(R (R Z6176 u16 16) u75 75),Z2159,Z2159⟩,⟨(R u126 (R u120 Z3301 120) 126),(R (R (R Z7198 u16 16) u75 75) u108 108),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4768 u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u57 Z1239 57),(R Z5486 u109 109),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2455,Z6400,Z2455,Z2455⟩,⟨Z3545,(R Z7740 u28 28),Z3545,Z3545⟩⟩,⟨⟨Z481,(R (R Z5073 u84 84) u90 90),Z481,Z481⟩,⟨(R u1 Z1674 1),(R Z5636 u96 96),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2668,(R Z6638 u108 108),Z2668,Z2668⟩,Z3775⟩,⟨⟨(R (R Z808 u78 78) u96 96),(R Z5201 u90 90),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨Z1848,Z5984,Z1848,Z1848⟩,⟨(R u121 Z2953 121),(R Z6880 u108 108),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4184 u84 84)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4464 u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1098 u30 30),(R Z5380 u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R (R u107 (R Z2240 u75 75) 107) u108 108),(R Z6236 u16 16),(R (R u107 (R Z2240 u75 75) 107) u108 108),(R (R u107 (R Z2240 u75 75) 107) u108 108)⟩,⟨Z3353,(R Z7366 u108 108),Z3353,Z3353⟩⟩,⟨⟨(R u71 Z318 71),Z4801,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1369,(R (R Z5519 u93 93) u96 96),Z1369,Z1369⟩,⟨(R u57 Z2518 57),Z6460,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3595,(R (R Z7810 u104 104) u116 116),Z3595,Z3595⟩⟩,⟨⟨Z561,(R Z5095 u84 84),Z561,Z561⟩,⟨Z1740,Z5688,Z1740,Z1740⟩,⟨Z2731,(R (R Z6694 u108 108) u116 116),Z2731,Z2731⟩,Z3835⟩,⟨⟨Z859,(R Z5233 u93 93),Z859,Z859⟩,⟨(R Z1923 u109 109),Z6028,(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6899 u116 116),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R Z4266 u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4583,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1127 u118 118),(R Z5421 u93 93),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2299,(R Z6288 u116 116),Z2299,Z2299⟩,⟨Z3424,(R (R Z7486 u16 16) u116 116),Z3424,Z3424⟩⟩,⟨⟨(R u7 Z335 7),(R Z4828 u96 96),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1459,(R (R Z5561 u93 93) u109 109),Z1459,Z1459⟩,⟨Z2576,(R Z6526 u116 116),Z2576,Z2576⟩,Z3645⟩,⟨⟨(R u14 Z609 14),(R (R Z5120 u84 84) u96 96),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1765,Z5775,Z1765,Z1765⟩,⟨(R u62 Z2781 62),Z6772,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3876⟩,⟨⟨Z926,Z5275,Z926,Z926⟩,⟨(R u7 Z1995 7),Z6068,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R (R Z7038 u16 16) u75 75),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩,(R Z4314 u93 93)⟩⟩,⟨⟨⟨Z165,Z4676,Z165,Z165⟩,⟨(R u71 Z1165 71),(R Z5446 u109 109),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u62 (R u14 Z2367 14) 62),(R (R Z6342 u16 16) u116 116),(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3458,(R (R Z7593 u28 28) u108 108),Z3458,Z3458⟩⟩,⟨⟨(R u1 Z398 1),Z4866,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u63 Z1569 63),(R Z5593 u96 96),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2626,(R Z6586 u108 108),Z2626,Z2626⟩,Z3725⟩,⟨⟨(R u7 Z719 7),(R Z5155 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1823,Z5845,Z1823,Z1823⟩,⟨(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120),(R (R Z6843 u28 28) u104 104),(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120)⟩,(R (R Z4128 u84 84) u90 90)⟩,⟨⟨Z974,(R Z5320 u90 90),Z974,Z974⟩,⟨(R (R Z2056 u38 38) u56 56),Z6118,(R (R Z2056 u38 38) u56 56),(R (R Z2056 u38 38) u56 56)⟩,⟨(R u126 Z3199 126),(R Z7124 u108 108),(R u126 Z3199 126),(R u126 Z3199 126)⟩,(R Z4376 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4424 u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1074 u93 93),(R Z5353 u90 90),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z2180,(R Z6192 u75 75),Z2180,Z2180⟩,⟨Z3318,(R (R (R Z7253 u28 28) u75 75) u108 108),Z3318,Z3318⟩⟩,⟨⟨(R Z270 u38 38),(R (R Z4785 u90 90) u93 93),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u121 Z1277 121),Z5492,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2478 u16 16) u64 64),Z6416,(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3564,(R (R (R Z7759 u28 28) u104 104) u108 108),Z3564,Z3564⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R (R Z5078 u84 84) u90 90),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R u65 Z1695 65),(R Z5645 u96 96),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2675,Z6652,Z2675,Z2675⟩,Z3784⟩,⟨⟨(R u1 Z814 1),Z5210,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1868 u108 108) u116 116),Z5996,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u121 Z2957 121),Z6887,(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4213⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4490,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1104,(R (R Z5393 u90 90) u109 109),Z1104,Z1104⟩,⟨Z2255,Z6252,Z2255,Z2255⟩,⟨Z3372,(R Z7394 u108 108),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z322 71),Z4807,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1388 u75 75),(R Z5526 u93 93),(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨(R u121 Z2542 121),(R Z6476 u104 104),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3613,(R (R Z7828 u108 108) u116 116),Z3613,Z3613⟩⟩,⟨⟨Z583,(R Z5100 u84 84),Z583,Z583⟩,⟨Z1746,Z5696,Z1746,Z1746⟩,⟨(R Z2744 u61 61),Z6713,(R Z2744 u61 61),(R Z2744 u61 61)⟩,Z3858⟩,⟨⟨Z877,(R Z5240 u96 96),Z877,Z877⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),(R Z6034 u75 75),(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,⟨Z3018,(R Z6928 u108 108),Z3018,Z3018⟩,(R Z4286 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4630 u109 109),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1135 7),(R Z5426 u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2310,(R Z6300 u16 16),Z2310,Z2310⟩,⟨Z3430,(R Z7520 u116 116),Z3430,Z3430⟩⟩,⟨⟨(R u7 Z341 7),(R Z4836 u96 96),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5567 u93 93),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2584,(R Z6538 u28 28),Z2584,Z2584⟩,Z3661⟩,⟨⟨(R (R (R Z649 u78 78) u93 93) u109 109),(R (R Z5125 u84 84) u96 96),(R (R (R Z649 u78 78) u93 93) u109 109),(R (R (R Z649 u78 78) u93 93) u109 109)⟩,⟨(R Z1791 u43 43),(R Z5817 u109 109),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u63 Z2836 63),(R Z6786 u16 16),(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z3880⟩,⟨⟨Z942,Z5292,Z942,Z942⟩,⟨(R u71 Z2018 71),(R Z6084 u104 104),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7058 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,Z4324⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z4751 u84 84),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u71 Z1172 71),Z5450,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2401,(R Z6362 u28 28),Z2401,Z2401⟩,⟨Z3503,(R Z7601 u108 108),Z3503,Z3503⟩⟩,⟨⟨(R u65 Z421 65),Z4884,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1602 u93 93) u96 96) u127 127),(R Z5610 u96 96),(R (R (R Z1602 u93 93) u96 96) u127 127),(R (R (R Z1602 u93 93) u96 96) u127 127)⟩,⟨Z2635,Z6600,Z2635,Z2635⟩,Z3735⟩,⟨⟨(R u7 Z725 7),(R Z5172 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1827,Z5918,Z1827,Z1827⟩,⟨(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120),Z6856,(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120)⟩,(R (R Z4139 u84 84) u96 96)⟩,⟨⟨Z982,(R (R (R Z5327 u90 90) u93 93) u96 96),Z982,Z982⟩,⟨(R u57 Z2102 57),Z6134,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 Z3205 126),(R (R Z7133 u28 28) u108 108),(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R (R Z4390 u93 93) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4399 u93 93),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1023,(R (R Z5334 u90 90) u93 93),Z1023,Z1023⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6148,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u63 Z3229 63),(R Z7154 u108 108),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨Z194,(R Z4758 u84 84),Z194,Z194⟩,⟨Z1199,Z5468,Z1199,Z1199⟩,⟨(R u63 Z2411 63),(R Z6382 u104 104),(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3519,(R (R Z7683 u108 108) u116 116),Z3519,Z3519⟩⟩,⟨⟨Z440,(R (R Z5059 u84 84) u93 93),Z440,Z440⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R Z5625 u96 96) u109 109),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2659,Z6620,Z2659,Z2659⟩,Z3756⟩,⟨⟨(R u71 Z746 71),(R Z5185 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1832,(R Z5962 u75 75),Z1832,Z1832⟩,⟨(R u57 Z2946 57),(R Z6864 u104 104),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4160 u84 84) u109 109)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4443 u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1080,(R Z5359 u90 90),Z1080,Z1080⟩,⟨(R Z2188 u108 108),(R Z6212 u75 75),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3326,(R Z7322 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z303 7),(R Z4792 u90 90),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5509 u93 93) u96 96),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R (R Z2502 u104 104) u108 108),(R Z6434 u108 108),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨Z3572,(R (R Z7768 u28 28) u116 116),Z3572,Z3572⟩⟩,⟨⟨(R Z517 u43 43),(R (R Z5084 u84 84) u90 90),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R u65 Z1704 65),Z5667,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2686,Z6672,Z2686,Z2686⟩,Z3806⟩,⟨⟨(R u65 Z845 65),Z5218,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1888,(R Z6010 u104 104),Z1888,Z1888⟩,⟨(R u121 Z2962 121),Z6892,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4254 u90 90)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4498,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1113,(R Z5401 u90 90),Z1113,Z1113⟩,⟨Z2260,Z6264,Z2260,Z2260⟩,⟨Z3384,(R (R Z7445 u16 16) u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4818 u93 93) u109 109),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1430,(R Z5544 u93 93),Z1430,Z1430⟩,⟨(R u121 Z2551 121),Z6492,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3619⟩,⟨⟨(R (R Z595 u75 75) u108 108),(R (R Z5109 u84 84) u93 93),(R (R Z595 u75 75) u108 108),(R (R Z595 u75 75) u108 108)⟩,⟨Z1753,(R Z5764 u109 109),Z1753,Z1753⟩,⟨Z2764,Z6741,Z2764,Z2764⟩,Z3863⟩,⟨⟨Z897,Z5251,Z897,Z897⟩,⟨(R u7 Z1981 7),Z6046,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6979,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,(R Z4295 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4654,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1145 7),(R (R Z5435 u96 96) u109 109),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2320 u61 61),(R Z6316 u16 16),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3445,(R Z7574 u108 108),Z3445,Z3445⟩⟩,⟨⟨(R u71 Z365 71),Z4845,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1556,(R Z5577 u93 93),Z1556,Z1556⟩,⟨(R (R Z2608 u116 116) u118 118),(R Z6560 u28 28),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,Z3694⟩,⟨⟨(R (R (R u14 Z673 14) u16 16) u30 30),(R Z5134 u84 84),(R (R (R u14 Z673 14) u16 16) u30 30),(R (R (R u14 Z673 14) u16 16) u30 30)⟩,⟨(R u107 Z1805 107),(R Z5824 u109 109),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u120 Z2855 120),(R Z6816 u116 116),(R u120 Z2855 120),(R u120 Z2855 120)⟩,Z3886⟩,⟨⟨(R Z964 u84 84),Z5305,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2035,Z6100,Z2035,Z2035⟩,⟨(R (R Z3123 u108 108) u116 116),(R Z7085 u28 28),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩,Z4355⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4408 u93 93),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1047,(R (R Z5340 u90 90) u96 96),Z1047,Z1047⟩,⟨Z2149,Z6168,Z2149,Z2149⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7169 u108 108),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4763 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u120 Z1224 120),(R Z5482 u109 109),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u107 Z2434 107),Z6392,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3525,(R Z7734 u28 28),Z3525,Z3525⟩⟩,⟨⟨(R u14 Z459 14),(R Z5067 u84 84),(R u14 Z459 14),(R u14 Z459 14)⟩,⟨(R u1 Z1663 1),(R (R Z5630 u96 96) u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2663 u116 116),Z6632,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3762⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R Z5196 u90 90),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1836,(R Z5972 u16 16),Z1836,Z1836⟩,⟨(R u121 Z2950 121),(R (R Z6876 u104 104) u116 116),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4171 u84 84)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4461 u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1089,(R Z5376 u90 90),Z1089,Z1089⟩,⟨(R (R u107 (R Z2237 u75 75) 107) u108 108),(R (R Z6226 u75 75) u116 116),(R (R u107 (R Z2237 u75 75) 107) u108 108),(R (R u107 (R Z2237 u75 75) 107) u108 108)⟩,⟨Z3341,(R (R Z7358 u28 28) u108 108),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z315 7),(R Z4797 u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1359,(R (R Z5515 u93 93) u96 96),Z1359,Z1359⟩,⟨(R (R Z2506 u104 104) u108 108),Z6448,(R (R Z2506 u104 104) u108 108),(R (R Z2506 u104 104) u108 108)⟩,⟨Z3589,(R Z7799 u108 108),Z3589,Z3589⟩⟩,⟨⟨Z548,(R Z5090 u84 84),Z548,Z548⟩,⟨(R Z1734 u38 38),(R Z5681 u109 109),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2723,(R (R Z6684 u104 104) u116 116),Z2723,Z2723⟩,Z3825⟩,⟨⟨(R u65 Z853 65),(R Z5225 u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1897,Z6020,Z1897,Z1897⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6896 u104 104),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R (R Z4262 u90 90) u96 96)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4558 u109 109),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1124 u118 118),(R Z5413 u90 90),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R Z2265 u43 43),(R Z6278 u108 108),(R Z2265 u43 43),(R Z2265 u43 43)⟩,⟨Z3390,(R (R Z7452 u16 16) u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z332 71),(R Z4822 u93 93),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z5549 u93 93),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2567,(R Z6516 u104 104),Z2567,Z2567⟩,Z3637⟩,⟨⟨(R u14 Z602 14),(R (R Z5115 u84 84) u96 96),(R u14 Z602 14),(R u14 Z602 14)⟩,⟨(R u102 Z1757 102),Z5770,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R Z2770 u118 118),(R (R Z6754 u28 28) u75 75),(R Z2770 u118 118),(R Z2770 u118 118)⟩,Z3873⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5271,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1990 7),Z6056,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3048 121),(R Z7005 u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4307 u90 90)⟩⟩,⟨⟨⟨Z162,Z4667,Z162,Z162⟩,⟨(R u71 Z1158 71),(R Z5439 u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u62 (R u14 Z2358 14) 62),(R (R Z6332 u16 16) u104 104),(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3452,(R Z7590 u28 28),Z3452,Z3452⟩⟩,⟨⟨Z387,Z4862,Z387,Z387⟩,⟨(R u63 Z1563 63),(R (R Z5590 u96 96) u109 109),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2619,Z6576,Z2619,Z2619⟩,Z3710⟩,⟨⟨(R (R (R u14 Z678 14) u16 16) u30 30),(R Z5151 u84 84),(R (R (R u14 Z678 14) u16 16) u30 30),(R (R (R u14 Z678 14) u16 16) u30 30)⟩,⟨Z1819,Z5838,Z1819,Z1819⟩,⟨Z2864,Z6832,Z2864,Z2864⟩,Z4002⟩,⟨⟨Z969,(R Z5315 u90 90),Z969,Z969⟩,⟨(R (R Z2053 u38 38) u56 56),(R Z6110 u16 16),(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R Z7114 u108 108),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64)⟩,(R (R Z4371 u93 93) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4416 u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1070 u93 93),(R (R Z5346 u90 90) u96 96),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2161,(R Z6180 u75 75),Z2161,Z2161⟩,⟨(R u126 Z3302 126),(R (R Z7217 u28 28) u75 75),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4771 u96 96),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u57 Z1242 57),Z5488,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2459,Z6404,Z2459,Z2459⟩,⟨Z3546,(R (R Z7749 u28 28) u104 104),Z3546,Z3546⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R (R Z5074 u84 84) u90 90) u93 93),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R u65 Z1689 65),(R Z5638 u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2669,Z6644,Z2669,Z2669⟩,Z3776⟩,⟨⟨(R Z809 u96 96),(R Z5202 u90 90),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R (R (R Z1865 u104 104) u108 108) u116 116),Z5988,(R (R (R Z1865 u104 104) u108 108) u116 116),(R (R (R Z1865 u104 104) u108 108) u116 116)⟩,⟨(R u121 Z2954 121),(R Z6884 u75 75),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4197 u93 93)⟩⟩,⟨⟨⟨Z35,Z4476,Z35,Z35⟩,⟨(R Z1101 u30 30),(R (R Z5390 u90 90) u109 109),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u107 (R Z2241 u75 75) 107),Z6240,(R u107 (R Z2241 u75 75) 107),(R u107 (R Z2241 u75 75) 107)⟩,⟨Z3355,Z7385,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z319 71),Z4803,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1372,(R Z5522 u93 93),Z1372,Z1372⟩,⟨(R u121 Z2535 121),Z6464,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3596,(R (R Z7813 u108 108) u116 116),Z3596,Z3596⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R Z5096 u84 84),(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨Z1741,Z5689,Z1741,Z1741⟩,⟨Z2735,(R Z6700 u108 108),Z2735,Z2735⟩,Z3837⟩,⟨⟨Z864,(R Z5235 u96 96),Z864,Z864⟩,⟨(R u102 Z1957 102),Z6029,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6900,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4268 u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4584,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1128 u118 118),(R (R Z5423 u93 93) u109 109),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2304,Z6292,Z2304,Z2304⟩,⟨Z3425,(R Z7491 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4830 u96 96) u109 109),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1461,(R (R Z5562 u93 93) u109 109),Z1461,Z1461⟩,⟨Z2579,Z6532,Z2579,Z2579⟩,Z3647⟩,⟨⟨Z615,(R (R Z5121 u84 84) u96 96),Z615,Z615⟩,⟨(R Z1787 u43 43),Z5777,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u62 Z2790 62),(R Z6774 u104 104),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3877⟩,⟨⟨Z938,(R Z5285 u109 109),Z938,Z938⟩,⟨(R u7 Z1996 7),Z6070,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3071,(R (R Z7043 u28 28) u75 75),Z3071,Z3071⟩,(R Z4315 u93 93)⟩⟩,⟨⟨⟨Z166,Z4679,Z166,Z166⟩,⟨(R u71 Z1167 71),Z5447,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u126 Z2386 126),(R (R Z6344 u16 16) u116 116),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3488,(R Z7594 u28 28),Z3488,Z3488⟩⟩,⟨⟨(R u1 Z404 1),(R Z4879 u109 109),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u63 Z1571 63),(R Z5594 u96 96),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2629,(R Z6588 u108 108),Z2629,Z2629⟩,Z3729⟩,⟨⟨(R u7 Z720 7),(R (R Z5165 u84 84) u109 109),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1824,Z5848,Z1824,Z1824⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),(R (R Z6844 u28 28) u108 108),(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩,(R Z4131 u84 84)⟩,⟨⟨Z976,(R Z5321 u90 90),Z976,Z976⟩,⟨Z2083,Z6122,Z2083,Z2083⟩,⟨(R u126 Z3200 126),(R Z7128 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩,(R Z4382 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4430 u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1075 u93 93),(R (R Z5355 u90 90) u109 109),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R Z2183 u108 108),(R (R Z6194 u28 28) u75 75),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3319,(R (R (R Z7255 u28 28) u75 75) u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u102 Z289 102),(R (R Z4786 u90 90) u96 96),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R (R Z1282 u90 90) u93 93),Z5494,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R (R Z2480 u16 16) u64 64),Z6420,(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3566,(R (R (R Z7761 u28 28) u104 104) u116 116),Z3566,Z3566⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R (R (R Z5080 u84 84) u90 90) u109 109),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨(R u65 Z1698 65),(R Z5648 u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2676,(R Z6656 u104 104),Z2676,Z2676⟩,Z3787⟩,⟨⟨(R u1 Z817 1),Z5212,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R (R Z1869 u104 104) u108 108) u116 116),Z5998,(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R (R Z1869 u104 104) u108 108) u116 116)⟩,⟨(R u121 Z2958 121),Z6888,(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4232⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4492,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1105,(R (R Z5395 u90 90) u109 109),Z1105,Z1105⟩,⟨Z2256,(R Z6254 u28 28),Z2256,Z2256⟩,⟨Z3373,(R (R Z7401 u16 16) u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z324 71),Z4809,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1390 u75 75),(R Z5527 u93 93),(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨(R u121 Z2544 121),(R Z6478 u108 108),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3614,(R (R (R Z7844 u104 104) u108 108) u116 116),Z3614,Z3614⟩⟩,⟨⟨Z584,(R (R (R Z5102 u84 84) u93 93) u96 96),Z584,Z584⟩,⟨(R u102 Z1749 102),Z5700,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R Z2745 u61 61),Z6724,(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3859⟩,⟨⟨Z879,(R Z5241 u96 96),Z879,Z879⟩,⟨(R (R (R u102 Z1974 102) u104 104) u118 118),(R Z6036 u75 75),(R (R (R u102 Z1974 102) u104 104) u118 118),(R (R (R u102 Z1974 102) u104 104) u118 118)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z6955 u108 108),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,(R Z4288 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4631 u109 109),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1137 7),(R Z5427 u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2313,(R Z6304 u16 16),Z2313,Z2313⟩,⟨Z3433,(R (R Z7529 u28 28) u116 116),Z3433,Z3433⟩⟩,⟨⟨(R u7 Z344 7),Z4839,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5568 u93 93),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2585,(R Z6542 u28 28),Z2585,Z2585⟩,Z3663⟩,⟨⟨(R (R (R Z650 u78 78) u93 93) u109 109),(R Z5128 u84 84),(R (R (R Z650 u78 78) u93 93) u109 109),(R (R (R Z650 u78 78) u93 93) u109 109)⟩,⟨(R u107 Z1793 107),(R Z5818 u109 109),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u63 Z2839 63),(R (R Z6789 u16 16) u108 108),(R u63 Z2839 63),(R u63 Z2839 63)⟩,Z3881⟩,⟨⟨Z943,Z5294,Z943,Z943⟩,⟨(R u71 Z2019 71),(R Z6086 u108 108),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z3097 u28 28) u64 64),Z7059,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩,Z4330⟩⟩,⟨⟨⟨Z189,(R (R Z4752 u84 84) u90 90),Z189,Z189⟩,⟨(R u71 Z1174 71),Z5452,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2403,Z6370,Z2403,Z2403⟩,⟨Z3505,(R Z7639 u108 108),Z3505,Z3505⟩⟩,⟨⟨(R u65 Z422 65),Z4885,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1603 u93 93) u96 96) u127 127),(R Z5611 u96 96),(R (R (R Z1603 u93 93) u96 96) u127 127),(R (R (R Z1603 u93 93) u96 96) u127 127)⟩,⟨Z2637,Z6604,Z2637,Z2637⟩,Z3737⟩,⟨⟨(R u71 Z733 71),(R Z5173 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1828,Z5930,Z1828,Z1828⟩,⟨(R u57 Z2939 57),(R Z6858 u104 104),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4140 u84 84) u96 96)⟩,⟨⟨Z983,(R (R Z5328 u90 90) u93 93),Z983,Z983⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6136,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u126 Z3206 126),(R (R Z7135 u28 28) u116 116),(R u126 Z3206 126),(R u126 Z3206 126)⟩,(R (R Z4391 u93 93) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4400 u93 93),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1032,(R (R Z5335 u90 90) u93 93),Z1032,Z1032⟩,⟨Z2136,(R Z6152 u104 104),Z2136,Z2136⟩,⟨(R u63 Z3230 63),(R Z7156 u116 116),(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4760 u84 84) u109 109),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1205 u56 56),Z5469,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u63 Z2417 63),(R Z6384 u104 104),(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3521,(R Z7688 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u14 Z452 14),(R (R Z5060 u84 84) u96 96),(R u14 Z452 14),(R u14 Z452 14)⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R Z5626 u96 96) u109 109),(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨(R Z2660 u116 116),(R Z6622 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3757⟩,⟨⟨(R u71 Z751 71),(R Z5193 u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1833,(R Z5964 u75 75),Z1833,Z1833⟩,⟨(R u57 Z2947 57),(R Z6865 u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4162 u84 84)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4447 u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1082,(R Z5361 u90 90),Z1082,Z1082⟩,⟨(R u107 Z2226 107),(R (R Z6216 u75 75) u104 104),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3333,(R Z7328 u108 108),Z3333,Z3333⟩⟩,⟨⟨(R u7 Z304 7),(R Z4793 u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1341,(R (R Z5511 u93 93) u96 96),Z1341,Z1341⟩,⟨(R Z2503 u108 108),(R Z6436 u108 108),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3574,(R (R Z7787 u104 104) u108 108),Z3574,Z3574⟩⟩,⟨⟨(R Z518 u43 43),(R (R Z5086 u84 84) u90 90),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1706,Z5668,Z1706,Z1706⟩,⟨(R Z2689 u56 56),(R (R Z6674 u104 104) u108 108),(R Z2689 u56 56),(R Z2689 u56 56)⟩,Z3810⟩,⟨⟨(R u65 Z847 65),Z5220,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1893 u38 38),(R Z6014 u108 108),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u121 Z2963 121),Z6893,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4258 u90 90) u93 93)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4506,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1114,(R Z5403 u90 90),Z1114,Z1114⟩,⟨Z2261,Z6268,Z2261,Z2261⟩,⟨Z3385,(R (R Z7446 u16 16) u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z329 71),(R Z4819 u93 93),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),(R Z5545 u93 93),(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,⟨Z2556,Z6500,Z2556,Z2556⟩,Z3620⟩,⟨⟨(R (R Z596 u75 75) u108 108),(R (R Z5110 u84 84) u93 93),(R (R Z596 u75 75) u108 108),(R (R Z596 u75 75) u108 108)⟩,⟨Z1754,(R Z5766 u109 109),Z1754,Z1754⟩,⟨(R Z2766 u118 118),(R Z6743 u104 104),(R Z2766 u118 118),(R Z2766 u118 118)⟩,Z3864⟩,⟨⟨Z909,Z5254,Z909,Z909⟩,⟨(R u7 Z1984 7),Z6048,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3033 57),(R Z6980 u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4298 u90 90)⟩⟩,⟨⟨⟨Z141,Z4655,Z141,Z141⟩,⟨(R u7 Z1146 7),(R Z5436 u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2348,(R Z6324 u16 16),Z2348,Z2348⟩,⟨Z3446,(R Z7578 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u71 Z366 71),Z4847,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u63 Z1557 63),(R Z5579 u93 93),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R Z2611 u118 118),(R (R Z6562 u28 28) u116 116),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3696⟩,⟨⟨(R (R (R u14 Z675 14) u16 16) u30 30),(R Z5136 u84 84),(R (R (R u14 Z675 14) u16 16) u30 30),(R (R (R u14 Z675 14) u16 16) u30 30)⟩,⟨(R u107 Z1808 107),(R Z5826 u109 109),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u120 Z2857 120),Z6818,(R u120 Z2857 120),(R u120 Z2857 120)⟩,(R Z3986 u90 90)⟩,⟨⟨(R Z966 u84 84),Z5308,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2048,(R Z6102 u75 75),Z2048,Z2048⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z7097 u28 28),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩,Z4362⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4413 u93 93),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1049,(R (R Z5342 u90 90) u96 96),Z1049,Z1049⟩,⟨Z2151,(R Z6172 u75 75),Z2151,Z2151⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z7184 u75 75) u108 108),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4764 u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5483 u109 109),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z6394 u116 116),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3528,(R (R Z7737 u28 28) u108 108),Z3528,Z3528⟩⟩,⟨⟨Z464,(R Z5069 u84 84),Z464,Z464⟩,⟨(R u1 Z1666 1),(R Z5632 u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2664 u116 116),(R Z6634 u104 104),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3763⟩,⟨⟨(R Z806 u78 78),(R Z5198 u90 90),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1837,Z5976,Z1837,Z1837⟩,⟨(R u121 Z2951 121),(R Z6878 u108 108),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4172 u84 84)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4462 u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1092,(R Z5377 u90 90),Z1092,Z1092⟩,⟨(R (R u107 (R Z2238 u75 75) 107) u108 108),(R (R Z6228 u75 75) u116 116),(R (R u107 (R Z2238 u75 75) 107) u108 108),(R (R u107 (R Z2238 u75 75) 107) u108 108)⟩,⟨Z3351,(R (R Z7360 u28 28) u116 116),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z316 7),(R Z4799 u93 93),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1363 u28 28),(R (R Z5516 u93 93) u96 96),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u57 Z2509 57),Z6452,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3591,(R Z7801 u116 116),Z3591,Z3591⟩⟩,⟨⟨Z550,(R Z5092 u84 84),Z550,Z550⟩,⟨(R Z1738 u38 38),(R Z5685 u109 109),(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨Z2726,(R Z6688 u104 104),Z2726,Z2726⟩,Z3830⟩,⟨⟨(R u65 Z854 65),(R (R Z5227 u93 93) u109 109),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u102 Z1898 102),(R Z6022 u116 116),(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6897 u108 108),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R (R Z4263 u90 90) u96 96)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4571,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1125 u118 118),(R (R Z5418 u93 93) u96 96),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R Z2266 u43 43),(R Z6280 u108 108),(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨Z3413,(R (R (R Z7481 u16 16) u104 104) u116 116),Z3413,Z3413⟩⟩,⟨⟨(R u71 Z333 71),(R Z4824 u93 93),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1445 u84 84) u96 96),(R (R Z5559 u93 93) u109 109),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨Z2572,(R Z6520 u108 108),Z2572,Z2572⟩,Z3642⟩,⟨⟨(R u14 Z603 14),(R (R Z5117 u84 84) u96 96),(R u14 Z603 14),(R u14 Z603 14)⟩,⟨Z1758,Z5772,Z1758,Z1758⟩,⟨Z2771,(R Z6757 u75 75),Z2771,Z2771⟩,Z3874⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5272,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1992 7),(R Z6062 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R (R Z7027 u104 104) u108 108),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩,(R Z4308 u90 90)⟩⟩,⟨⟨⟨Z163,Z4668,Z163,Z163⟩,⟨(R u71 Z1161 71),(R Z5441 u96 96),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u62 Z2360 62),(R (R Z6334 u16 16) u108 108),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3454,(R Z7591 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R u1 Z389 1),Z4863,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u63 Z1566 63),(R Z5591 u96 96),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2620,Z6580,Z2620,Z2620⟩,Z3713⟩,⟨⟨Z705,(R Z5152 u84 84),Z705,Z705⟩,⟨Z1820,Z5839,Z1820,Z1820⟩,⟨(R Z2877 u127 127),(R Z6839 u28 28),(R Z2877 u127 127),(R Z2877 u127 127)⟩,Z4010⟩,⟨⟨Z971,(R Z5317 u90 90),Z971,Z971⟩,⟨(R (R Z2054 u38 38) u56 56),(R Z6112 u16 16),(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,⟨(R u126 Z3195 126),Z7115,(R u126 Z3195 126),(R u126 Z3195 126)⟩,(R (R Z4372 u93 93) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4422 u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1072,(R (R Z5348 u90 90) u96 96),Z1072,Z1072⟩,⟨Z2162,(R Z6184 u75 75),Z2162,Z2162⟩,⟨(R u126 (R u120 Z3304 120) 126),(R (R Z7234 u75 75) u108 108),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨Z247,Z4774,Z247,Z247⟩,⟨(R u57 Z1248 57),Z5489,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2475 u64 64),(R Z6410 u28 28),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3550,(R (R Z7752 u28 28) u116 116),Z3550,Z3550⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R (R (R Z5075 u84 84) u90 90) u96 96),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨(R u65 Z1692 65),(R Z5639 u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2670,(R Z6646 u116 116),Z2670,Z2670⟩,Z3778⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R Z5206 u90 90),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z5990 u28 28),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u121 Z2955 121),Z6885,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4199 u93 93)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4484 u109 109),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1102 u30 30),(R (R Z5391 u90 90) u109 109),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2253,Z6244,Z2253,Z2253⟩,⟨Z3357,(R (R Z7388 u104 104) u108 108),Z3357,Z3357⟩⟩,⟨⟨(R u71 Z320 71),(R Z4805 u109 109),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1376,(R (R Z5524 u93 93) u109 109),Z1376,Z1376⟩,⟨(R u121 Z2538 121),Z6468,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3609,(R (R Z7823 u104 104) u108 108),Z3609,Z3609⟩⟩,⟨⟨(R (R Z571 u16 16) u28 28),(R Z5097 u84 84),(R (R Z571 u16 16) u28 28),(R (R Z571 u16 16) u28 28)⟩,⟨(R u102 Z1743 102),Z5691,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨Z2738,(R Z6704 u116 116),Z2738,Z2738⟩,Z3840⟩,⟨⟨Z873,(R Z5237 u96 96),Z873,Z873⟩,⟨(R u102 Z1959 102),Z6030,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z6913 u75 75) u108 108),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4274 u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4624 u109 109),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1129,(R Z5424 u93 93),Z1129,Z1129⟩,⟨Z2306,(R Z6294 u16 16),Z2306,Z2306⟩,⟨Z3427,(R Z7510 u116 116),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z338 7),(R Z4832 u96 96),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5564 u93 93) u109 109),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2581,(R Z6534 u28 28),Z2581,Z2581⟩,Z3649⟩,⟨⟨Z625,(R (R Z5122 u84 84) u96 96),Z625,Z625⟩,⟨Z1788,Z5781,Z1788,Z1788⟩,⟨(R (R Z2795 u38 38) u56 56),(R Z6775 u108 108),(R (R Z2795 u38 38) u56 56),(R (R Z2795 u38 38) u56 56)⟩,Z3878⟩,⟨⟨Z940,(R Z5286 u109 109),Z940,Z940⟩,⟨(R u7 Z1997 7),Z6076,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z3092 u64 64),(R Z7044 u75 75),(R Z3092 u64 64),(R Z3092 u64 64)⟩,(R Z4316 u93 93)⟩⟩,⟨⟨⟨Z182,Z4703,Z182,Z182⟩,⟨(R u71 Z1169 71),Z5448,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u126 (R u102 Z2388 102) 126),(R Z6348 u16 16),(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,⟨Z3498,(R (R Z7595 u28 28) u116 116),Z3498,Z3498⟩⟩,⟨⟨(R u1 Z405 1),(R Z4881 u109 109),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1574,(R Z5596 u96 96),Z1574,Z1574⟩,⟨Z2631,Z6592,Z2631,Z2631⟩,Z3732⟩,⟨⟨(R u7 Z722 7),(R (R Z5166 u84 84) u109 109),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1825,Z5855,Z1825,Z1825⟩,⟨(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120),(R (R Z6846 u28 28) u116 116),(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120)⟩,(R (R Z4135 u84 84) u93 93)⟩,⟨⟨Z977,(R Z5323 u90 90),Z977,Z977⟩,⟨(R u57 Z2089 57),Z6124,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3202 126),(R Z7131 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩,(R Z4383 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4431 u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1076,(R Z5356 u90 90),Z1076,Z1076⟩,⟨(R Z2185 u108 108),(R Z6200 u75 75),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3322,(R (R Z7261 u75 75) u108 108),Z3322,Z3322⟩⟩,⟨⟨(R u102 Z292 102),(R Z4787 u90 90),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5495,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2484,Z6424,Z2484,Z2484⟩,⟨Z3568,(R (R Z7763 u28 28) u108 108),Z3568,Z3568⟩⟩,⟨⟨Z499,(R (R Z5081 u84 84) u90 90),Z499,Z499⟩,⟨(R u65 Z1700 65),(R Z5664 u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2680,(R Z6660 u108 108),Z2680,Z2680⟩,Z3789⟩,⟨⟨(R u1 Z823 1),(R Z5214 u109 109),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R (R Z1870 u104 104) u108 108) u116 116),Z6002,(R (R (R Z1870 u104 104) u108 108) u116 116),(R (R (R Z1870 u104 104) u108 108) u116 116)⟩,⟨(R u121 Z2959 121),Z6889,(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4236⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4494,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1107,(R Z5397 u90 90),Z1107,Z1107⟩,⟨Z2257,(R Z6256 u28 28),Z2257,Z2257⟩,⟨Z3375,(R (R Z7409 u16 16) u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4813 u93 93) u96 96),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1391 u75 75),(R Z5528 u93 93),(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨(R u121 Z2547 121),(R Z6480 u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3615,(R (R Z7849 u108 108) u116 116),Z3615,Z3615⟩⟩,⟨⟨Z586,(R (R Z5103 u84 84) u93 93),Z586,Z586⟩,⟨(R u102 Z1750 102),Z5703,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2757,(R Z6733 u16 16),Z2757,Z2757⟩,Z3860⟩,⟨⟨Z882,(R Z5243 u96 96),Z882,Z882⟩,⟨(R (R u102 Z1975 102) u118 118),Z6040,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u57 Z3020 57),(R Z6957 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4291 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4643 u109 109),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1139 7),(R Z5429 u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2316 u61 61),(R Z6308 u16 16),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3434,(R (R Z7557 u104 104) u108 108),Z3434,Z3434⟩⟩,⟨⟨(R u71 Z361 71),Z4842,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R (R Z1547 u78 78) u90 90) u93 93) u96 96),(R Z5570 u93 93),(R (R (R (R Z1547 u78 78) u90 90) u93 93) u96 96),(R (R (R (R Z1547 u78 78) u90 90) u93 93) u96 96)⟩,⟨Z2586,(R Z6548 u28 28),Z2586,Z2586⟩,Z3668⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R Z5131 u84 84),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨(R u107 Z1796 107),(R Z5819 u109 109),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R Z2848 u56 56),(R Z6796 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z3882⟩,⟨⟨Z954,Z5296,Z954,Z954⟩,⟨(R u71 Z2021 71),Z6090,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z3118 u108 108) u116 116),(R Z7064 u108 108),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩,(R Z4338 u109 109)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4754 u84 84) u93 93),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u71 Z1175 71),(R Z5465 u109 109),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u63 Z2404 63),Z6374,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3506,(R Z7641 u116 116),Z3506,Z3506⟩⟩,⟨⟨(R u65 Z430 65),Z4887,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z5612 u96 96),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨Z2652,(R Z6610 u104 104),Z2652,Z2652⟩,Z3739⟩,⟨⟨(R u71 Z739 71),(R Z5176 u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1829,Z5942,Z1829,Z1829⟩,⟨(R u57 Z2940 57),(R Z6859 u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4142 u84 84)⟩,⟨⟨Z986,(R (R Z5330 u90 90) u93 93),Z986,Z986⟩,⟨(R u121 Z2117 121),Z6138,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3209 126),(R Z7136 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩,(R (R Z4392 u93 93) u109 109)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31762 ok31762)
