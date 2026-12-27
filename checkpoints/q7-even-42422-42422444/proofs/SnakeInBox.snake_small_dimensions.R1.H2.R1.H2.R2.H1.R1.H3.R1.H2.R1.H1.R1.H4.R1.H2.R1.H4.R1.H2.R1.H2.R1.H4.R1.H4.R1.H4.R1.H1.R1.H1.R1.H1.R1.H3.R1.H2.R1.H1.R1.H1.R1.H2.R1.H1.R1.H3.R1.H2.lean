import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s29300 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1080963976596946998) (lf 90117) (lf 90117)) (node (lf 95669055742090) (lf 123152416637018) (lf 95669055742090) (lf 95669055742090)) (node (lf 50033349713947) (lf 7969732104954111623176) (lf 50033349713947) (lf 50033349713947)) (lf 3547567)) (node (node (lf 221195) (lf 116561118855252) (lf 221195) (lf 221195)) (node (lf 11437512780695877238806) (lf 1130534357749841932) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 135805726941383) (lf 122055723057172) (lf 135805726941383) (lf 135805726941383)) (lf 3408249)) (node (node (lf 1220629) (lf 1572950) (lf 1220629) (lf 1220629)) (node (lf 15369674949) (lf 16442523680) (lf 15369674949) (lf 15369674949)) (node (lf 974931) (lf 972868784883023904) (lf 974931) (lf 974931)) (lf 15436144742)) (node (node (lf 14966841503) (lf 1080989267780304996) (lf 14966841503) (lf 14966841503)) (node (lf 13893198023) (lf 16845832296) (lf 13893198023) (lf 13893198023)) (node (lf 3318163) (lf 972874282441506864) (lf 3318163) (lf 3318163)) (lf 16107044888))) (node (node (node (lf 1204359) (lf 12886179946) (lf 1204359) (lf 1204359)) (node (lf 1433647) (lf 1103458883646619656) (lf 1433647) (lf 1433647)) (node (lf 123160269275294) (lf 1071957875511640072) (lf 123160269275294) (lf 123160269275294)) (lf 3211601)) (node (node (lf 7526974222789667537028) (lf 126455380754518) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 9076653869361651826838) (lf 137998642249748) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66528037642341) (lf 792714905257377812) (lf 66528037642341) (lf 66528037642341)) (lf 136348502523915)) (node (node (lf 84023517546408279848181766) (lf 125358553464916) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 15503843527) (lf 134701181108260) (lf 15503843527) (lf 15503843527)) (node (lf 2056371) (lf 747687705076613156) (lf 2056371) (lf 2056371)) (lf 126452897726550)) (node (node (lf 12013854883) (lf 8486511192379956658252) (lf 12013854883) (lf 12013854883)) (node (lf 5839167571) (lf 138001997692998) (lf 5839167571) (lf 5839167571)) (node (lf 3162383) (lf 12348883024) (lf 3162383) (lf 3162383)) (lf 116554004594712))) (node (node (node (lf 2483134469) (lf 123155772080214) (lf 2483134469) (lf 2483134469)) (node (lf 12819226795) (lf 1130507969201946632) (lf 12819226795) (lf 12819226795)) (node (lf 15504023779) (lf 828743704692031500) (lf 15504023779) (lf 15504023779)) (lf 3440987)) (node (node (lf 1433759) (lf 116560447045686) (lf 1433759) (lf 1433759)) (node (lf 105015575691422) (lf 138003608682518) (lf 105015575691422) (lf 105015575691422)) (node (lf 7584211051) (lf 122055857274902) (lf 7584211051) (lf 7584211051)) (lf 116558702633044)) (node (node (lf 48930482233353) (lf 15033253984) (lf 48930482233353) (lf 48930482233353)) (node (lf 99740291179273090748661770) (lf 1130500274902138922) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7986798679) (lf 828759099599880230) (lf 7986798679) (lf 7986798679)) (lf 10469687320)) (node (node (lf 1368103) (lf 1117009263874195540) (lf 1368103) (lf 1368103)) (node (lf 119311307530389) (lf 138004682096744) (lf 119311307530389) (lf 119311307530389)) (node (lf 3293467) (lf 118754235842640) (lf 3293467) (lf 3293467)) (lf 7114276888))) (node (node (node (lf 1105927) (lf 12215222326) (lf 1105927) (lf 1105927)) (node (lf 132504104607889) (lf 137998104789004) (lf 132504104607889) (lf 132504104607889)) (node (lf 1099004218327990436) (lf 909828289194442764) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3408231)) (node (node (lf 11879456905) (lf 100061598629942) (lf 11879456905) (lf 11879456905)) (node (lf 15235342531) (lf 137999044902938) (lf 15235342531) (lf 15235342531)) (node (lf 1974385) (lf 999907978994302998) (lf 1974385) (lf 1974385)) (lf 954863182198259723)) (node (node (lf 120956816408724) (lf 1035944475413495892) (lf 120956816408724) (lf 120956816408724)) (node (lf 130305886871693) (lf 138003608895536) (lf 130305886871693) (lf 130305886871693)) (node (lf 1121531563521802424) (lf 999910179091333158) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 918834384642424856)) (node (node (lf 3288653833) (lf 125351037190230) (lf 3288653833) (lf 3288653833)) (node (lf 1777753) (lf 6124994647185017716744) (lf 1777753) (lf 1777753)) (lf 3309867) (lf 112161730035788)))) (node (node (node (node (lf 155655) (lf 1278038) (lf 155655) (lf 155655)) (node (lf 97318390292621) (lf 131948912394330) (lf 97318390292621) (lf 97318390292621)) (node (lf 1558295504352788506) (lf 828753600028393480) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3260741)) (node (node (lf 1269899) (lf 12886311018) (lf 1269899) (lf 1269899)) (node (lf 105015777091735) (lf 134700106776596) (lf 105015777091735) (lf 105015777091735)) (node (lf 1108016365720846534) (lf 828752501322055700) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3506553)) (node (node (lf 117108525670533) (lf 15436611686) (lf 117108525670533) (lf 117108525670533)) (node (lf 117111747289221) (lf 1130496975964553252) (lf 117111747289221) (lf 117111747289221)) (node (lf 1666396739890462770) (lf 118759604551712) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 1138794)) (node (node (lf 1297054836638023696) (lf 954875277229064268) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 16040714439) (lf 1130514569895690302) (lf 16040714439) (lf 16040714439)) (node (lf 3383707) (lf 8781623053369664536624) (lf 3383707) (lf 3383707)) (lf 123158187999256))) (node (node (node (lf 1335435) (lf 1026932875696308300) (lf 1335435) (lf 1335435)) (node (lf 7449485359) (lf 1130485978969063432) (lf 7449485359) (lf 7449485359)) (node (lf 193520556769360) (lf 972852292208951304) (lf 193520556769360) (lf 193520556769360)) (lf 3375445)) (node (node (lf 81605370723245044590002182) (lf 126455380754522) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 136352328261814) (lf 1103472078725873686) (lf 136352328261814) (lf 136352328261814)) (node (lf 61030076604459) (lf 101165002719252) (lf 61030076604459) (lf 61030076604459)) (lf 1105944)) (node (node (lf 100065692762246) (lf 737366) (lf 100065692762246) (lf 100065692762246)) (node (lf 14564253833) (lf 1103478676869480486) (lf 14564253833) (lf 14564253833)) (node (lf 9224480056518695862450) (lf 122058140057636) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 123151745499147)) (node (node (lf 8338730055520019054755) (lf 9150611993433217990732) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14295916691) (lf 138002266128458) (lf 14295916691) (lf 14295916691)) (node (lf 3293455) (lf 14899675240) (lf 3293455) (lf 3293455)) (lf 116555346771992))) (node (node (node (lf 4630814725) (lf 131951865233494) (lf 4630814725) (lf 4630814725)) (node (lf 16040583343) (lf 134699301863432) (lf 16040583343) (lf 16040583343)) (node (lf 15504007331) (lf 7453151215494289850380) (lf 15504007331) (lf 15504007331)) (lf 3375457)) (node (node (lf 1187857) (lf 12214681654) (lf 1187857) (lf 1187857)) (node (lf 12953567408) (lf 137999044313114) (lf 12953567408) (lf 12953567408)) (node (lf 7584210991) (lf 999889287296352278) (lf 7584210991) (lf 7584210991)) (lf 1409031)) (node (node (lf 1270064574955216906) (lf 15301689444) (lf 1270064574955216906) (lf 1270064574955216906)) (node (lf 927853687049044106) (lf 1130514568553513002) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16712130743) (lf 855785095410728998) (lf 16712130743) (lf 16712130743)) (lf 126454307012632)) (node (node (lf 88859811120685952352403462) (lf 1080980466318393428) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 9003002018649834406084) (lf 630578721601978376) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3277089) (lf 1071975465952804952) (lf 3277089) (lf 3277089)) (lf 123152416636952))) (node (node (node (lf 581639) (lf 1080963977670688822) (lf 581639) (lf 581639)) (node (lf 1466419) (lf 1130496974353940492) (lf 1466419) (lf 1466419)) (node (lf 61029942616163) (lf 122055186776076) (lf 61029942616163) (lf 61029942616163)) (lf 3441003)) (node (node (lf 1812111379) (lf 1080963973643943990) (lf 1812111379) (lf 1812111379)) (node (lf 1613893) (lf 137999849668640) (lf 1613893) (lf 1613893)) (node (lf 62129454063665) (lf 122055857864726) (lf 62129454063665) (lf 62129454063665)) (lf 1026920779659116598)) (node (node (lf 1302559) (lf 125357211287638) (lf 1302559) (lf 1302559)) (node (lf 990904631520952460) (lf 134702926594110) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2007277) (lf 122056931409958) (lf 2007277) (lf 2007277)) (lf 1026920777309929496)) (node (node (lf 7046832165) (lf 1035951066443415638) (lf 7046832165) (lf 7046832165)) (node (lf 66526963769431) (lf 999881589775319048) (lf 66526963769431) (lf 66526963769431)) (lf 3326257) (lf 123156846313568)))) (node (node (node (node (lf 548883) (lf 15436316774) (lf 548883) (lf 548883)) (node (lf 130304007577765) (lf 8855473106447699329120) (lf 130304007577765) (lf 130304007577765)) (node (lf 14832804045) (lf 828759097586614280) (lf 14832804045) (lf 14832804045)) (lf 3227975)) (node (node (lf 1206973497100812292) (lf 1117004869317623884) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 135802102669463) (lf 1130494775867523092) (lf 135802102669463) (lf 135802102669463)) (node (lf 1108016365720617126) (lf 999889287162134548) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3359103)) (node (node (lf 116558232961156) (lf 116561923440716) (lf 116558232961156) (lf 116558232961156)) (node (lf 1630279) (lf 1130507971080994852) (lf 1630279) (lf 1630279)) (node (lf 2007251) (lf 6979977248) (lf 2007251) (lf 2007251)) (lf 12886007894)) (node (node (lf 1335331) (lf 954875278302806092) (lf 1335331) (lf 1335331)) (node (lf 62128917192781) (lf 134702925938750) (lf 62128917192781) (lf 62128917192781)) (node (lf 3260681) (lf 909834889216999492) (lf 3260681) (lf 3260681)) (lf 112155958018072))) (node (node (node (lf 1597603) (lf 116558702231636) (lf 1597603) (lf 1597603)) (node (lf 4228243495) (lf 1130493675550572552) (lf 4228243495) (lf 4228243495)) (node (lf 123709958095064) (lf 1071931485487693832) (lf 123709958095064) (lf 123709958095064)) (lf 3490133)) (node (node (lf 1433745) (lf 1080989266438127716) (lf 1433745) (lf 1433745)) (node (lf 1564735) (lf 1130500273559961622) (lf 1564735) (lf 1564735)) (node (lf 16175177957) (lf 81370840432660) (lf 16175177957) (lf 16175177957)) (lf 9060433944)) (node (node (lf 13745439023113) (lf 16107044950) (lf 13745439023113) (lf 13745439023113)) (node (lf 13289160840) (lf 1130507971215212582) (lf 13289160840) (lf 13289160840)) (node (lf 2023543) (lf 882795693897973796) (lf 2023543) (lf 2023543)) (lf 1117019160485757030)) (node (node (lf 125905692565667) (lf 1117004865827848268) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933972254741) (lf 16845176912) (lf 48933972254741) (lf 48933972254741)) (node (lf 3277077) (lf 108858631127110) (lf 3277077) (lf 3277077)) (lf 123151745466392))) (node (node (node (lf 13221568645) (lf 1026943870812586080) (lf 13221568645) (lf 13221568645)) (node (lf 7583703057) (lf 134699302060040) (lf 7583703057) (lf 7583703057)) (node (lf 1603338648727339076) (lf 666609717644263436) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3514795)) (node (node (lf 2214731785) (lf 918834385313693750) (lf 2214731785) (lf 2214731785)) (node (lf 5033730115) (lf 1130500273828397082) (lf 5033730115) (lf 5033730115)) (node (lf 132507192058063) (lf 999890386807996438) (lf 132507192058063) (lf 132507192058063)) (lf 126455381057638)) (node (node (lf 711654513434574986) (lf 131956831289446) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1679437) (lf 1130534359763107882) (lf 1679437) (lf 1679437)) (node (lf 1693419988264484952) (lf 101166210482214) (lf 1693419988264484952) (lf 1693419988264484952)) (lf 1409048)) (node (node (lf 819750800901554310) (lf 8855446078252865290324) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 9003002018649834291348) (lf 6124985639985762959368) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3260711) (lf 125351439925272))) (node (node (node (lf 1630343) (lf 1409110) (lf 1630343) (lf 1630343)) (node (lf 12282388627) (lf 1130512367516958732) (lf 12282388627) (lf 12282388627)) (node (lf 61029808365639) (lf 675621313334919188) (lf 61029808365639) (lf 61029808365639)) (lf 3457393)) (node (node (lf 12013707411) (lf 8412724203990356328502) (lf 12013707411) (lf 12013707411)) (node (lf 13758931139) (lf 16845832224) (lf 13758931139) (lf 13758931139)) (node (lf 1657386792259289136) (lf 101165405372442) (lf 1657386792259289136) (lf 1657386792259289136)) (lf 1572875)) (node (node (lf 2080595991) (lf 125357211287642) (lf 2080595991) (lf 2080595991)) (node (lf 1062970472097415308) (lf 138001998348358) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 25636552814) (lf 122056931606566) (lf 25636552814) (lf 25636552814)) (lf 13690830872)) (node (node (lf 1333122666856742920) (lf 125351439925334) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 53332287332377) (lf 792708304429383688) (lf 53332287332377) (lf 53332287332377)) (lf 3522869) (lf 918834390011314230)))) (node (node (node (node (lf 1138821) (lf 116561118724180) (lf 1138821) (lf 1138821)) (node (lf 1062946280693907620) (lf 9150666049822886068324) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 15034212558) (lf 101164197216264) (lf 15034212558) (lf 15034212558)) (lf 3195211)) (node (node (lf 112710479093893) (lf 1080980470345105492) (lf 112710479093893) (lf 112710479093893)) (node (lf 7010591510958326464662) (lf 1130512368053829652) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7047274597) (lf 7969741118750436147220) (lf 7047274597) (lf 7047274597)) (lf 3473791)) (node (node (lf 47830836387863) (lf 136353133035596) (lf 47830836387863) (lf 47830836387863)) (node (lf 12027736546106338197510) (lf 134701180911652) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 2023635) (lf 6494001601647080685604) (lf 2023635) (lf 2023635)) (lf 1117004867103031372)) (node (node (lf 11476967587) (lf 1035940071327055948) (lf 11476967587) (lf 11476967587)) (node (lf 101553901350691461298487312) (lf 1130514570432561222) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3244301) (lf 108864000032838) (lf 3244301) (lf 3244301)) (lf 1035940071326973976))) (node (node (node (lf 1409359877) (lf 116558702395476) (lf 1409359877) (lf 1409359877)) (node (lf 11879702695) (lf 1103478674856214536) (lf 11879702695) (lf 11879702695)) (node (lf 1859683) (lf 6051198665889813790732) (lf 1859683) (lf 1859683)) (lf 3424599)) (node (node (lf 1695883) (lf 131952938975338) (lf 1695883) (lf 1695883)) (node (lf 105565935550638) (lf 1130512368188047382) (lf 105565935550638) (lf 105565935550638)) (node (lf 15906676909) (lf 1071938082557460500) (lf 15906676909) (lf 15906676909)) (lf 11544002699)) (node (node (lf 48929945346057) (lf 16107044954) (lf 48929945346057) (lf 48929945346057)) (node (lf 58829979623499) (lf 138003608813606) (lf 58829979623499) (lf 58829979623499)) (node (lf 8121147447) (lf 972867686445547556) (lf 8121147447) (lf 8121147447)) (lf 1277976)) (node (node (lf 1026915284114751620) (lf 1026937269984608340) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1531270608053633044) (lf 16443490408) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3326231) (lf 999917878088761418) (lf 3326231) (lf 3326231)) (lf 131948912230424))) (node (node (node (lf 11074183301) (lf 125354795417700) (lf 11074183301) (lf 11074183301)) (node (lf 132504104607919) (lf 1130484879725854732) (lf 132504104607919) (lf 132504104607919)) (node (lf 125909316706469) (lf 999890386136907788) (lf 125909316706469) (lf 125909316706469)) (lf 3457381)) (node (node (lf 5436088337) (lf 8855355989767643299894) (lf 5436088337) (lf 5436088337)) (node (lf 14161584323) (lf 1130512368456482842) (lf 14161584323) (lf 14161584323)) (node (lf 1080995317645164718) (lf 972878684648833046) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 105565331185718)) (node (node (lf 86322065875085) (lf 1008918479602712652) (lf 86322065875085) (lf 86322065875085)) (node (lf 44535388872717) (lf 1130512369932877872) (lf 44535388872717) (lf 44535388872717)) (node (lf 136905775325369) (lf 1071957877524906022) (lf 136905775325369) (lf 136905775325369)) (lf 125355869110296)) (node (node (lf 8486322024707295297670) (lf 1035944469642133588) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12618104419557713788998) (lf 999880490263674888) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 3522857) (lf 1117024657037197336))) (node (node (node (lf 9739988966106397196292) (lf 15436447846) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1499191) (lf 134705073717260) (lf 1499191) (lf 1499191)) (node (lf 108203214755541699262988326) (lf 738671705165398036) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3473779)) (node (node (lf 14161207443) (lf 8855473083357955145782) (lf 14161207443) (lf 14161207443)) (node (lf 125908377182403) (lf 138002265882656) (lf 125908377182403) (lf 125908377182403)) (node (lf 132507124990128) (lf 122056796831776) (lf 132507124990128) (lf 132507124990128)) (lf 1138774)) (node (node (lf 12819095707) (lf 1035951072483262560) (lf 12819095707) (lf 12819095707)) (node (lf 7449747535) (lf 134704671424600) (lf 7449747535) (lf 7449747535)) (node (lf 3187075) (lf 122057200042026) (lf 3187075) (lf 3187075)) (lf 15033171992)) (node (node (lf 10994736874783047434250) (lf 131948912394326) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 136904298930389) (lf 74773770272776) (lf 136904298930389) (lf 136904298930389)) (lf 3244351) (lf 1008906382558887990))))) (node (node (node (node (node (lf 155653) (lf 1573020) (lf 155653) (lf 155653)) (node (lf 94569476931722) (lf 1080987063388209242) (lf 94569476931722) (lf 94569476931722)) (node (lf 190221619183690) (lf 999889286356828168) (lf 190221619183690) (lf 190221619183690)) (lf 3178821)) (node (node (lf 352267) (lf 12886311002) (lf 352267) (lf 352267)) (node (lf 105015777091763) (lf 1103464382010146836) (lf 105015777091763) (lf 105015777091763)) (node (lf 135805726941351) (lf 81370840039444) (lf 135805726941351) (lf 135805726941351)) (lf 3424633)) (node (node (lf 5704458261) (lf 1572954) (lf 5704458261) (lf 5704458261)) (node (lf 14295801989) (lf 16845176864) (lf 14295801989) (lf 14295801989)) (node (lf 811091) (lf 122056931065888) (lf 811091) (lf 811091)) (lf 15435874315)) (node (node (lf 999903581552459926) (lf 1080990367291932774) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 14966972619) (lf 138004682702958) (lf 14966972619) (lf 14966972619)) (node (lf 3350935) (lf 96764003221552) (lf 3350935) (lf 3350935)) (lf 16643981336))) (node (node (node (lf 1335431) (lf 131954281513072) (lf 1335431) (lf 1335431)) (node (lf 3288719403) (lf 1130480481410842632) (lf 3288719403) (lf 3288719403)) (node (lf 14966964382) (lf 882780300735184904) (lf 14966964382) (lf 14966964382)) (lf 3244369)) (node (node (lf 7527046280383705464964) (lf 11543593046) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 9076653868811560468630) (lf 1130534358286712852) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7584161893) (lf 101165002522644) (lf 7584161893) (lf 7584161893)) (lf 10470088728)) (node (node (lf 100615985488019) (lf 14227947604) (lf 100615985488019) (lf 100615985488019)) (node (lf 1035941177349128326) (lf 137999715991588) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1859795) (lf 828759099465662500) (lf 1859795) (lf 1859795)) (lf 9060565078)) (node (node (lf 15235080355) (lf 8855446073854818779212) (lf 15235080355) (lf 15235080355)) (node (lf 6107603027) (lf 1130534361642156102) (lf 6107603027) (lf 6107603027)) (node (lf 3211535) (lf 122060287705176) (lf 3211535) (lf 3211535)) (lf 1008922871206674456))) (node (node (node (lf 4630618117) (lf 125354795368534) (lf 4630618117) (lf 4630618117)) (node (lf 16040452267) (lf 1103489669972656136) (lf 16040452267) (lf 16040452267)) (node (lf 15369789635) (lf 7010429357724455305228) (lf 15369789635) (lf 15369789635)) (lf 3473755)) (node (node (lf 1695903) (lf 12214550582) (lf 1695903) (lf 1695903)) (node (lf 106115691389105) (lf 134700241584150) (lf 106115691389105) (lf 106115691389105)) (node (lf 7584211047) (lf 82470351667222) (lf 7584211047) (lf 7584211047)) (lf 116558702665812)) (node (node (lf 10330573011789929414664) (lf 131956428636256) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 99740291233317385788735498) (lf 138001058709546) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7986798647) (lf 999895885439959078) (lf 7986798647) (lf 7986798647)) (lf 10469720088)) (node (node (lf 6912532515) (lf 1026937269984641108) (lf 6912532515) (lf 6912532515)) (node (lf 117112149942421) (lf 5460866824533992112136) (lf 117112149942421) (lf 117112149942421)) (node (lf 3178785) (lf 1071975465952673872) (lf 3178785) (lf 3178785)) (lf 131948912263192))) (node (node (node (lf 73735) (lf 100067101556790) (lf 73735) (lf 73735)) (node (lf 864788446912544912) (lf 1103472078054785036) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 9003074083391570215076) (lf 101164465848332) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3424615)) (node (node (lf 96766755176584) (lf 1008906378532274230) (lf 96766755176584) (lf 96766755176584)) (node (lf 14161633475) (lf 1130534358689366042) (lf 14161633475) (lf 14161633475)) (node (lf 62129856913489) (lf 82470352060438) (lf 62129856913489) (lf 62129856913489)) (lf 100064618528822)) (node (node (lf 120956816408716) (lf 116561118314580) (lf 120956816408716) (lf 120956816408716)) (node (lf 121509793800333) (lf 134701986414640) (lf 121509793800333) (lf 121509793800333)) (node (lf 136905573990584) (lf 909818391173873702) (lf 136905573990584) (lf 136905573990584)) (lf 954863182198259736)) (node (node (lf 7046832167) (lf 126450683035734) (lf 7046832167) (lf 7046832167)) (node (lf 53332287348821) (lf 6493929528659879837704) (lf 53332287348821) (lf 53332287348821)) (lf 3326251) (lf 116559776546900)))) (node (node (node (node (lf 155659) (lf 1278042) (lf 155659) (lf 155659)) (node (lf 130304007577771) (lf 8486529217773582450784) (lf 130304007577771) (lf 130304007577771)) (node (lf 15101305045) (lf 7969741112153366380552) (lf 15101305045) (lf 15101305045)) (lf 3342661)) (node (node (lf 1400971) (lf 136352328155256) (lf 1400971) (lf 1400971)) (node (lf 135802505339063) (lf 137998641659924) (lf 135802505339063) (lf 135802505339063)) (node (lf 1108016365720846502) (lf 7305649324896429572116) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3187075)) (node (node (lf 85771907383428) (lf 1572970) (lf 85771907383428) (lf 85771907383428)) (node (lf 125907840311429) (lf 1130500274499485732) (lf 125907840311429) (lf 125907840311429)) (node (lf 2023669) (lf 14899675168) (lf 2023669) (lf 2023669)) (lf 16644104312)) (node (node (lf 10625756950164884619280) (lf 8265096220299510841420) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 16040845519) (lf 138001460625470) (lf 16040845519) (lf 16040845519)) (node (lf 3178761) (lf 122057602695216) (lf 3178761) (lf 3178761)) (lf 125357211287576))) (node (node (node (lf 1597579) (lf 1035940074951065676) (lf 1597579) (lf 1597579)) (node (lf 3154468903) (lf 1130488177992351752) (lf 3154468903) (lf 3154468903)) (node (lf 193520556769312) (lf 999917873659576328) (lf 193520556769312) (lf 193520556769312)) (lf 3391829)) (node (node (lf 1187979) (lf 131952938975322) (lf 1187979) (lf 1187979)) (node (lf 16644513974) (lf 1130493676490096662) (lf 16644513974) (lf 16644513974)) (node (lf 1630363545429098570) (lf 7453367392674450538516) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 196619)) (node (node (lf 100066162565254) (lf 15033172054) (lf 100066162565254) (lf 100066162565254)) (node (lf 14564237449) (lf 1130500274633703462) (lf 14564237449) (lf 14564237449)) (node (lf 2040053) (lf 101166076461092) (lf 2040053) (lf 2040053)) (lf 126452897726554)) (node (node (lf 1351717) (lf 8855473095452583051340) (lf 1351717) (lf 1351717)) (node (lf 116562394103954) (lf 1130534361910591562) (lf 116562394103954) (lf 116562394103954)) (node (lf 3326223) (lf 130854232637544) (lf 3326223) (lf 3326223)) (lf 1080980466318344216))) (node (node (node (lf 9463472261) (lf 126454307012698) (lf 9463472261) (lf 9463472261)) (node (lf 8781505959783715651750) (lf 137997836746760) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1035953273856082082) (lf 666609716033650700) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3408225)) (node (node (lf 1140957193) (lf 131953610063926) (lf 1140957193) (lf 1140957193)) (node (lf 12953518256) (lf 1130493676758532122) (lf 12953518256) (lf 12953518256)) (node (lf 7449960551) (lf 738672809240461334) (lf 7449960551) (lf 7449960551)) (lf 1409163)) (node (node (lf 10404368998033136959498) (lf 131956697071716) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 113263389532298) (lf 138000118448170) (lf 113263389532298) (lf 113263389532298)) (node (lf 16577781943) (lf 882806693175001126) (lf 16577781943) (lf 16577781943)) (lf 10469851160)) (node (node (lf 100617059360931) (lf 8412724220483030745172) (lf 100617059360931) (lf 100617059360931)) (node (lf 9003002018649834406036) (lf 5534689829625983565832) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3326241) (lf 130856782774376) (lf 3326241) (lf 3326241)) (lf 1080987063388209176))) (node (node (node (lf 1122439) (lf 1573036) (lf 1122439) (lf 1122439)) (node (lf 450611) (lf 134702523580428) (lf 450611) (lf 450611)) (node (lf 61029942616135) (lf 675621310113693716) (lf 61029942616135) (lf 61029942616135)) (lf 3457387)) (node (node (lf 1812127763) (lf 1026920777310224438) (lf 1812127763) (lf 1812127763)) (node (lf 55531042086981) (lf 138000118136864) (lf 55531042086981) (lf 55531042086981)) (node (lf 1657386792662138960) (lf 1071939182069088278) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 1035927978913873974)) (node (node (lf 2214846491) (lf 126456722931798) (lf 2214846491) (lf 2214846491)) (node (lf 1062962225558880396) (lf 138001461477438) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2007261) (lf 91266445082662) (lf 2007261) (lf 2007261)) (lf 1035927976698888216)) (node (node (lf 7046733833) (lf 1080987063388209238) (lf 7046733833) (lf 7046733833)) (node (lf 53332287348761) (lf 675614717875765256) (lf 53332287348761) (lf 53332287348761)) (lf 3391797) (lf 125355869569124)))) (node (node (node (node (lf 548899) (lf 1278058) (lf 548899) (lf 548899)) (node (lf 130304007577741) (lf 1080987063388291168) (lf 130304007577741) (lf 130304007577741)) (node (lf 14832803997) (lf 7969786148149640167432) (lf 14832803997) (lf 14832803997)) (lf 3260743)) (node (node (lf 9887797105876965343236) (lf 116559775973460) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 105015642841255) (lf 1130496974890811412) (lf 105015642841255) (lf 105015642841255)) (node (lf 9076870067985174806694) (lf 738671709728833556) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3383707)) (node (node (lf 116558702747780) (lf 125358016593996) (lf 116558702747780) (lf 116558702747780)) (node (lf 56630687883331) (lf 1103489671851704356) (lf 56630687883331) (lf 56630687883331)) (node (lf 2007219) (lf 122060286918688) (lf 2007219) (lf 2007219)) (lf 126456723202150)) (node (node (lf 2885984291) (lf 8855392030659290234956) (lf 2885984291) (lf 2885984291)) (node (lf 62128917192721) (lf 138001460822078) (lf 62128917192721) (lf 62128917192721)) (node (lf 3326217) (lf 122058945527876) (lf 3326217) (lf 3326217)) (lf 112156226453528))) (node (node (node (lf 7158066364012550996100) (lf 116558702264404) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7449468967) (lf 1103473177297993736) (lf 7449468967) (lf 7449468967)) (node (lf 15101313244) (lf 5534689831825006821388) (lf 15101313244) (lf 15101313244)) (lf 3539285)) (node (node (lf 1695889) (lf 1117018063457157220) (lf 1695889) (lf 1695889)) (node (lf 1432179319744348190) (lf 134702523662358) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 16175177933) (lf 999917874464882708) (lf 16175177933) (lf 16175177933)) (lf 123151744958475)) (node (node (lf 48929945346069) (lf 16643981398) (lf 48929945346069) (lf 48929945346069)) (node (lf 14497136776) (lf 1130512369261789222) (lf 14497136776) (lf 14497136776)) (node (lf 991351) (lf 122056797192228) (lf 991351) (lf 991351)) (lf 136348770959466)) (node (node (lf 125905692565637) (lf 9150666036628746534988) (lf 125905692565637) (lf 125905692565637)) (node (lf 1531272257522516036) (lf 138004682096720) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3162391) (lf 999917877820325958) (lf 3162391) (lf 3162391)) (lf 125351037157400))) (node (node (node (lf 10000375941) (lf 1035951070067343456) (lf 10000375941) (lf 10000375941)) (node (lf 1369155862660497424) (lf 137997836943368) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 1603338648727339044) (lf 8781316788803793485836) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3375461)) (node (node (lf 3288473609) (lf 8265060179407863906358) (lf 3288473609) (lf 3288473609)) (node (lf 5033746499) (lf 138001058578458) (lf 5033746499) (lf 5033746499)) (node (lf 132507192058031) (lf 747680008495218710) (lf 132507192058031) (lf 132507192058031)) (lf 131952939196528)) (node (node (lf 86871888846986) (lf 16107044970) (lf 86871888846986) (lf 86871888846986)) (node (lf 44535388921925) (lf 134702523875376) (lf 44535388921925) (lf 44535388921925)) (node (lf 206716307161192) (lf 972878685722574886) (lf 206716307161192) (lf 206716307161192)) (lf 116559775957016)) (node (node (lf 1035923583015338118) (lf 9150593983432754987092) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 48934106587207) (lf 6493920521460625080328) (lf 48934106587207) (lf 48934106587207)) (lf 3309863) (lf 1080989262411497496))) (node (node (node (lf 1122313) (lf 1409114) (lf 1122313) (lf 1122313)) (node (lf 417813) (lf 1103492968776024076) (lf 417813) (lf 417813)) (node (lf 61029808136231) (lf 7969669061156398088212) (lf 61029808136231) (lf 61029808136231)) (lf 3482023)) (node (node (lf 14161191059) (lf 8486511180285328752694) (lf 14161191059) (lf 14161191059)) (node (lf 14295802051) (lf 138001460477984) (lf 14295802051) (lf 14295802051)) (node (lf 132507192107185) (lf 747687700647411744) (lf 132507192107185) (lf 132507192107185)) (lf 13691347020)) (node (node (lf 4228112411) (lf 12885770330) (lf 4228112411) (lf 4228112411)) (node (lf 1695823) (lf 138002266783818) (lf 1695823) (lf 1695823)) (node (lf 210014640652350) (lf 1071978768245833766) (lf 210014640652350) (lf 210014640652350)) (lf 14227767320)) (node (node (lf 1333122667527847944) (lf 1080989262411497558) (lf 1333122667527847944) (lf 1333122667527847944)) (node (lf 66526426865689) (lf 101164196823048) (lf 66526426865689) (lf 66526426865689)) (lf 3359031) (lf 954863187030343734)))) (node (node (node (node (lf 1204357) (lf 12886179926) (lf 1204357) (lf 1204357)) (node (lf 1062946280693907596) (lf 1117019159479009382) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 123160269275294) (lf 972878683709308936) (lf 123160269275294) (lf 123160269275294)) (lf 3244363)) (node (node (lf 112711552835717) (lf 11543461974) (lf 112711552835717) (lf 112711552835717)) (node (lf 9076653869361651925158) (lf 1130514567077117972) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66528037642343) (lf 999890386673778708) (lf 66528037642343) (lf 66528037642343)) (lf 3506559)) (node (node (lf 47832447000599) (lf 14227783764) (lf 47832447000599) (lf 47832447000599)) (node (lf 12027736550504854511622) (lf 137999715794980) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 2023603) (lf 828753601907441700) (lf 2023603) (lf 2023603)) (lf 116557292945492)) (node (node (lf 12013838499) (lf 1080976068271849548) (lf 12013838499) (lf 12013838499)) (node (lf 12396716473473078771728) (lf 138001997496390) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 3260685) (lf 1071965575314260038) (lf 3260685) (lf 3260685)) (lf 112157300195352))) (node (node (node (lf 2483101701) (lf 1080980469271363668) (lf 2483101701) (lf 2483101701)) (node (lf 12819243183) (lf 1130500272620437512) (lf 12819243183) (lf 12819243183)) (node (lf 6913040483) (lf 6124985642184786214924) (lf 6913040483) (lf 6913040483)) (lf 3490135)) (node (node (lf 1302663) (lf 136350985551978) (lf 1302663) (lf 1302663)) (node (lf 105565935550622) (lf 1130514567211335702) (lf 105565935550622) (lf 105565935550622)) (node (lf 15906480301) (lf 738672804677025814) (lf 15906480301) (lf 15906480301)) (lf 100066028216374)) (node (node (lf 18143619751945) (lf 16643981402) (lf 18143619751945) (lf 18143619751945)) (node (lf 58829979639883) (lf 134701315325990) (lf 58829979639883) (lf 58829979639883)) (node (lf 974951) (lf 122056797388836) (lf 974951) (lf 974951)) (lf 12886179864)) (node (node (lf 125355399856260) (lf 1035944469373567060) (lf 125355399856260) (lf 125355399856260)) (node (lf 1531272257522401300) (lf 16846143592) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3522841) (lf 122059347525706) (lf 3522841) (lf 3522841)) (lf 136347495612440))) (node (node (node (lf 13221666949) (lf 1080989265364385892) (lf 13221666949) (lf 13221666949)) (node (lf 106114751766673) (lf 1130485979237498892) (lf 106114751766673) (lf 106114751766673)) (node (lf 130307497435301) (lf 747674510937079820) (lf 130307497435301) (lf 130307497435301)) (lf 3506533)) (node (node (lf 5436219409) (lf 954863182332723254) (lf 5436219409) (lf 5436219409)) (node (lf 15235326147) (lf 1130514567479771162) (lf 15235326147) (lf 15235326147)) (node (lf 131957436039342) (lf 122058139942934) (lf 131957436039342) (lf 131957436039342)) (lf 918834388602028086)) (node (node (lf 121506572230797) (lf 1035940077366984780) (lf 121506572230797) (lf 121506572230797)) (node (lf 1495239061920104516) (lf 1130514568956166192) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 136905708437720) (lf 7453376409769309945894) (lf 136905708437720) (lf 136905708437720)) (lf 126455380754456)) (node (node (lf 3288653861) (lf 8855473099850629562452) (lf 3288653861) (lf 3288653861)) (node (lf 12618104419557713788950) (lf 666607518621007880) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3162411) (lf 100067102130230))) (node (node (node (lf 79174032212100) (lf 1409130) (lf 79174032212100) (lf 79174032212100)) (node (lf 34638307581975) (lf 138003608600588) (lf 34638307581975) (lf 34638307581975)) (node (lf 131407143526599) (lf 747678904554356756) (lf 131407143526599) (lf 131407143526599)) (lf 3506547)) (node (node (lf 12013756563) (lf 1080963973644107830) (lf 12013756563) (lf 12013756563)) (node (lf 14295867589) (lf 16844980256) (lf 14295867589) (lf 14295867589)) (node (lf 16175186096) (lf 90166933094432) (lf 16175186096) (lf 16175186096)) (lf 737291)) (node (node (lf 14966579355) (lf 123158188081248) (lf 14966579355) (lf 14966579355)) (node (lf 5302214727) (lf 16443490488) (lf 5302214727) (lf 5302214727)) (node (lf 3195139) (lf 101166881767472) (lf 3195139) (lf 3195139)) (lf 15301640216)) (node (node (lf 1342130966160039946) (lf 1117024657037197398) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 16711885013) (lf 6125057697579801018376) (lf 16711885013) (lf 16711885013)) (lf 3277119) (lf 1026920781068402742))))) (node (node (node (node (node (lf 286725) (lf 13691486284) (lf 286725) (lf 286725)) (node (lf 95668988559498) (lf 126450951569498) (lf 95668988559498) (lf 95668988559498)) (node (lf 190221619183642) (lf 738665112659066888) (lf 190221619183642) (lf 190221619183642)) (lf 3195205)) (node (node (lf 614411) (lf 125357211877476) (lf 614411) (lf 614411)) (node (lf 101717107957927) (lf 1130485979774369812) (lf 101717107957927) (lf 101717107957927)) (node (lf 131407143297191) (lf 6125057704176870785044) (lf 131407143297191) (lf 131407143297191)) (lf 3449251)) (node (node (lf 10182981044251920580612) (lf 15033958496) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 15369543813) (lf 138004682096672) (lf 15369543813) (lf 15369543813)) (node (lf 811059) (lf 91266444738592) (lf 811059) (lf 811059)) (lf 868359)) (node (node (lf 53328528793625) (lf 131954281152618) (lf 53328528793625) (lf 53328528793625)) (node (lf 16040714443) (lf 1130511271360757822) (lf 16040714443) (lf 16040714443)) (node (lf 3482023) (lf 999917876343930928) (lf 3482023) (lf 3482023)) (lf 112163071557656))) (node (node (node (lf 1597575) (lf 954875281658249292) (lf 1597575) (lf 1597575)) (node (lf 3288719399) (lf 1103463281693196296) (lf 3288719399) (lf 3288719399)) (node (lf 1843297) (lf 999907978054778888) (lf 1843297) (lf 1843297)) (lf 3260753)) (node (node (lf 7527046286980976582794) (lf 131952938975318) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 136902151184567) (lf 1130488178931875862) (lf 136902151184567) (lf 136902151184567)) (node (lf 8121032805) (lf 972878684514615316) (lf 8121032805) (lf 8121032805)) (lf 10470121496)) (node (node (lf 819742003734659206) (lf 131955623329876) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 14564253893) (lf 1130534359360454692) (lf 14564253893) (lf 14564253893)) (node (lf 1859763) (lf 792723701350400036) (lf 1859763) (lf 1859763)) (lf 131950455947350)) (node (node (lf 12013887651) (lf 8486529206778466173004) (lf 12013887651) (lf 12013887651)) (node (lf 6107619411) (lf 138002265931850) (lf 6107619411) (lf 6107619411)) (node (lf 3244303) (lf 118759604682840) (lf 3244303) (lf 3244303)) (lf 1026937269984591896))) (node (node (node (lf 2483200005) (lf 126454307012694) (lf 2483200005) (lf 2483200005)) (node (lf 12819226791) (lf 1130512367248523272) (lf 12819226791) (lf 12819226791)) (node (lf 15369789603) (lf 7231790286609372577804) (lf 15369789603) (lf 15369789603)) (lf 3490139)) (node (node (lf 1695919) (lf 123157516910646) (lf 1695919) (lf 1695919)) (node (lf 106115624272048) (lf 137998776467478) (lf 106115624272048) (lf 106115624272048)) (node (lf 62129856897103) (lf 828752501456273430) (lf 62129856897103) (lf 62129856897103)) (lf 10469851143)) (node (node (lf 1269787) (lf 136354475212896) (lf 1269787) (lf 1269787)) (node (lf 113813212455107) (lf 1130507971483648042) (lf 113813212455107) (lf 113813212455107)) (node (lf 7986667575) (lf 792724800862027814) (lf 7986667575) (lf 7986667575)) (lf 123155772080152)) (node (node (lf 6912598055) (lf 1035944469373599828) (lf 6912598055) (lf 6912598055)) (node (lf 119311307415701) (lf 6124949611188743929864) (lf 119311307415701) (lf 119311307415701)) (node (lf 3211553) (lf 14899019856) (lf 3211553) (lf 3211553)) (lf 1026943867054456856))) (node (node (node (lf 188423) (lf 1026920782142144566) (lf 188423) (lf 188423)) (node (lf 1080961229026328720) (lf 1130493675819008012) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1099008066820014244) (lf 999917873928011788) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3457383)) (node (node (lf 1204243) (lf 1035927976699150390) (lf 1204243) (lf 1204243)) (node (lf 15235375299) (lf 134701180551200) (lf 15235375299) (lf 15235375299)) (node (lf 62129856913457) (lf 999917874599100438) (lf 62129856913457) (lf 62129856913457)) (lf 100064618561590)) (node (node (lf 990878240020267148) (lf 1080980471687282772) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 130305886822541) (lf 138000521297968) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056429) (lf 8781559997477323096102) (lf 2056429) (lf 2056429)) (lf 100061329932312)) (node (node (lf 7046750217) (lf 131948912263254) (lf 7046750217) (lf 7046750217)) (node (lf 66526426882133) (lf 828744803935240200) (lf 66526426882133) (lf 66526426882133)) (lf 3244337) (lf 11544002646)))) (node (node (node (node (lf 548875) (lf 15033663584) (lf 548875) (lf 548875)) (node (lf 95119232770189) (lf 8855464099248444571744) (lf 95119232770189) (lf 95119232770189)) (node (lf 15101305037) (lf 999890385868472328) (lf 15101305037) (lf 15101305037)) (lf 3162439)) (node (node (lf 1663115) (lf 1035940076024807500) (lf 1663115) (lf 1663115)) (node (lf 101717107859607) (lf 1103472078591655956) (lf 101717107859607) (lf 101717107859607)) (node (lf 1071983720075411622) (lf 738671708118220820) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3219847)) (node (node (lf 954848892909928580) (lf 16107700336) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 125908377182341) (lf 134702523777060) (lf 125908377182341) (lf 125908377182341)) (node (lf 2056437) (lf 12348882976) (lf 2056437) (lf 2056437)) (lf 16643981323)) (node (node (lf 1297089471455674384) (lf 8412670172889455689804) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 1071978770998051014) (lf 1130522266477199422) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 3211529) (lf 972881985465417790) (lf 3211529) (lf 3211529)) (lf 131954281152536))) (node (node (node (lf 1335443) (lf 112160655884364) (lf 1335443) (lf 1335443)) (node (lf 4228243499) (lf 137997836353544) (lf 4228243499) (lf 4228243499)) (node (lf 123710025212121) (lf 972852293282758664) (lf 123710025212121) (lf 123710025212121)) (lf 3424597)) (node (node (lf 1187975) (lf 136350985551962) (lf 1187975) (lf 1187975)) (node (lf 136352328261814) (lf 1130494776001740822) (lf 136352328261814) (lf 136352328261814)) (node (lf 1630363545429098538) (lf 882786896194338836) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 116557292929048)) (node (node (lf 819742003734659206) (lf 15435874390) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 14497136836) (lf 134702523793446) (lf 14497136836) (lf 14497136836)) (node (lf 2007269) (lf 7969849213937586257956) (lf 2007269) (lf 2007269)) (lf 9060565082)) (node (node (lf 6778298403) (lf 9150621000632472748108) (lf 6778298403) (lf 6778298403)) (node (lf 1744981) (lf 16846143568) (lf 1744981) (lf 1744981)) (node (lf 3195157) (lf 909835983359918150) (lf 3195157) (lf 3195157)) (lf 1117009263874179096))) (node (node (node (lf 10000343173) (lf 10469851226) (lf 10000343173) (lf 10000343173)) (node (lf 1450033) (lf 1130522262853320712) (lf 1450033) (lf 1450033)) (node (lf 1876069) (lf 7969660049559096819724) (lf 1876069) (lf 1876069)) (lf 3440993)) (node (node (lf 2214731789) (lf 105565330817078) (lf 2214731789) (lf 2214731789)) (node (lf 1597507) (lf 1130494776270176282) (lf 1597507) (lf 1597507)) (node (lf 7449960527) (lf 828753600967917590) (lf 7449960527) (lf 7449960527)) (lf 11543830614)) (node (node (lf 87421711769747) (lf 136354743648356) (lf 87421711769747) (lf 87421711769747)) (node (lf 112163810721930) (lf 138003608846378) (lf 112163810721930) (lf 112163810721930)) (node (lf 136356019617974) (lf 891813892429758502) (lf 136356019617974) (lf 136356019617974)) (lf 131951865233432)) (node (node (lf 127005875298467) (lf 8486511196778003169364) (lf 127005875298467) (lf 127005875298467)) (node (lf 9002984002601856041108) (lf 666607513789169672) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3162407) (lf 1117015860944044056))) (node (node (node (lf 1237127) (lf 13691617356) (lf 1237127) (lf 1237127)) (node (lf 417827) (lf 1130507969470382092) (lf 417827) (lf 417827)) (node (lf 61029942616103) (lf 6051207677487115059220) (lf 61029942616103) (lf 61029942616103)) (lf 3285391)) (node (node (lf 10134659219) (lf 1035927976699183158) (lf 10134659219) (lf 10134659219)) (node (lf 11953868503918561476612) (lf 138000520839200) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1657386792662138928) (lf 828753601236353050) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 1080963975187660854)) (node (node (lf 2214846487) (lf 131954281152598) (lf 2214846487) (lf 2214846487)) (node (lf 1062970472097464460) (lf 134703329247300) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1941725) (lf 999917875672842278) (lf 1941725) (lf 1941725)) (lf 1080963973643681816)) (node (node (lf 7046832137) (lf 1117015860944044118) (lf 7046832137) (lf 7046832137)) (node (lf 66526426882073) (lf 738665108095631368) (lf 66526426882073) (lf 66526426882073)) (lf 3473717) (lf 131952939335792)))) (node (node (node (node (lf 77978150488493595035746308) (lf 16107405424) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 130303739076749) (lf 8855473108646722584676) (lf 130303739076749) (lf 130303739076749)) (node (lf 14832738461) (lf 999895883426693128) (lf 14832738461) (lf 14832738461)) (lf 3342663)) (node (node (lf 95118293082253) (lf 1008922876307046484) (lf 95118293082253) (lf 95118293082253)) (node (lf 100617327796375) (lf 1130500273425743892) (lf 100617327796375) (lf 100617327796375)) (node (lf 62129454243941) (lf 6494001592850987663380) (lf 62129454243941) (lf 62129454243941)) (lf 3408255)) (node (node (lf 1237015) (lf 126457528238156) (lf 1237015) (lf 1237015)) (node (lf 56630687948871) (lf 1130512369127571492) (lf 56630687948871) (lf 56630687948871)) (node (lf 2056439) (lf 118754235842592) (lf 2056439) (lf 2056439)) (lf 136352327852152)) (node (node (lf 2886000675) (lf 112156226535500) (lf 2886000675) (lf 2886000675)) (node (lf 12396644407632502292496) (lf 1130534361105285182) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 3178765) (lf 107764488405060) (lf 3178765) (lf 3178765)) (lf 1008918473160097816))) (node (node (node (lf 1089541) (lf 1026937273742819412) (lf 1089541) (lf 1089541)) (node (lf 7449600047) (lf 1130494775062216712) (lf 7449600047) (lf 7449600047)) (node (lf 15101313240) (lf 5682263784414951669772) (lf 15101313240) (lf 15101313240)) (lf 3359063)) (node (node (lf 1302667) (lf 126455380787302) (lf 1302667) (lf 1302667)) (node (lf 106115691372719) (lf 138001058545686) (lf 106115691372719) (lf 106115691372719)) (node (lf 16175177901) (lf 972858890352525332) (lf 16175177901) (lf 16175177901)) (lf 131950455947288)) (node (node (lf 18143619768329) (lf 15435874394) (lf 18143619768329) (lf 18143619768329)) (node (lf 14497120392) (lf 1130514568285077542) (lf 14497120392) (lf 14497120392)) (node (lf 8121147495) (lf 90166933454884) (lf 8121147495) (lf 8121147495)) (lf 11544002584)) (node (node (lf 94569074278532) (lf 116554273046612) (lf 94569074278532) (lf 94569074278532)) (node (lf 1531272257522515988) (lf 134704670769240) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3227927) (lf 122059079090246) (lf 3227927) (lf 3227927)) (lf 126450683002904))) (node (node (node (lf 11074117765) (lf 123155772162144) (lf 11074117765) (lf 11074117765)) (node (lf 106114751783085) (lf 1130534357481406472) (lf 106114751783085) (lf 106114751783085)) (node (lf 1603336999258325028) (lf 6494001588452941152268) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3391845)) (node (node (lf 5435957257) (lf 8412634131997808754742) (lf 5435957257) (lf 5435957257)) (node (lf 13356277955) (lf 1130507970409906202) (lf 13356277955) (lf 13356277955)) (node (lf 131957436235982) (lf 7969786155846221561878) (lf 131957436235982) (lf 131957436235982)) (lf 136350985707640)) (node (node (lf 85772310036618) (lf 16643981418) (lf 85772310036618) (lf 85772310036618)) (node (lf 44535388921869) (lf 138001058758704) (lf 44535388921869) (lf 44535388921869)) (node (lf 206716307161176) (lf 122058140074022) (lf 206716307161176) (lf 206716307161176)) (lf 11543429144)) (node (node (lf 1035927981061849222) (lf 1026937270387376212) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 48934106488855) (lf 828743704423596040) (lf 48934106488855) (lf 48934106488855)) (lf 3408169) (lf 126450951569432))) (node (node (node (lf 1677795333) (lf 15033794656) (lf 1677795333) (lf 1677795333)) (node (lf 303125) (lf 134699570298892) (lf 303125) (lf 303125)) (node (lf 108203214782563847118798918) (lf 999881590580625428) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3359091)) (node (node (lf 10403111059) (lf 1008906379203444790) (lf 10403111059) (lf 10403111059)) (node (lf 15369543875) (lf 134703328296992) (lf 15369543875) (lf 15369543875)) (node (lf 16175186156) (lf 101166075904032) (lf 16175186156) (lf 16175186156)) (lf 14228217940)) (node (node (lf 4228112407) (lf 131954281152602) (lf 4228112407) (lf 4228112407)) (node (lf 5436465227) (lf 16443179088) (lf 5436465227) (lf 5436465227)) (node (lf 25636552766) (lf 1071947978162110502) (lf 25636552766) (lf 25636552766)) (lf 704536)) (node (node (lf 1400875) (lf 126450951569494) (lf 1400875) (lf 1400875)) (node (lf 66526963769369) (lf 972852292208558088) (lf 66526963769369) (lf 66526963769369)) (lf 3408183) (lf 100066027814966)))) (node (node (node (node (lf 1335429) (lf 125357211746404) (lf 1335429) (lf 1335429)) (node (lf 1062944631225090188) (lf 9150666050922397696102) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 15034212510) (lf 122058139828232) (lf 15034212510) (lf 15034212510)) (lf 3457357)) (node (node (lf 112711552966797) (lf 123156845822038) (lf 112711552966797) (lf 112711552966797)) (node (lf 9076653869361651925142) (lf 138003608666132) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7584161895) (lf 747678908983590932) (lf 7584161895) (lf 7584161895)) (lf 1138695)) (node (node (lf 84022336846697872777953286) (lf 14227816532) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 13893165251) (lf 1103500666968145956) (lf 13893165251) (lf 13893165251)) (node (lf 2056419) (lf 7969741127546529169444) (lf 2056419) (lf 2056419)) (lf 116554004594699)) (node (node (lf 15235063971) (lf 1035940071327088716) (lf 15235063971) (lf 15235063971)) (node (lf 12396716473473078755344) (lf 138003609075782) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 3293453) (lf 111063023288394) (lf 3293453) (lf 3293453)) (lf 1080976068271767576))) (node (node (node (lf 4630585349) (lf 1117009266290393172) (lf 4630585349) (lf 4630585349)) (node (lf 16040468655) (lf 134702523547656) (lf 16040468655) (lf 16040468655)) (node (lf 7181475939) (lf 6272559594774731063308) (lf 7181475939) (lf 7181475939)) (lf 3359067)) (node (node (lf 1433735) (lf 12886392886) (lf 1433735) (lf 1433735)) (node (lf 105565935485086) (lf 137998776270870) (lf 105565935485086) (lf 105565935485086)) (node (lf 1957999) (lf 101165136347158) (lf 1957999) (lf 1957999)) (lf 1278087)) (node (node (lf 48930482233365) (lf 125359358771296) (lf 48930482233365) (lf 48930482233365)) (node (lf 58829979607107) (lf 137999850209318) (lf 58829979607107) (lf 58829979607107)) (node (lf 974935) (lf 1071946878650482724) (lf 974935) (lf 974935)) (lf 112160655638552)) (node (node (lf 1026915284114751620) (lf 116555346788436) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 121510599237843) (lf 138004683014254) (lf 121510599237843) (lf 121510599237843)) (node (lf 3195163) (lf 1071967769371410506) (lf 3195163) (lf 3195163)) (lf 123151745499160))) (node (node (node (lf 13221798021) (lf 1080990364876013670) (lf 13221798021) (lf 13221798021)) (node (lf 132504104607917) (lf 1130488178260787212) (lf 132504104607917) (lf 132504104607917)) (node (lf 1099008066820260036) (lf 792710507210866700) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3539301)) (node (node (lf 9731940489) (lf 954863183674900534) (lf 9731940489) (lf 9731940489)) (node (lf 13624729795) (lf 137999044706330) (lf 13624729795) (lf 13624729795)) (node (lf 1080995317645164718) (lf 101165136936982) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 918834388870463542)) (node (node (lf 121506572181645) (lf 112163071803468) (lf 121506572181645) (lf 121506572181645)) (node (lf 112713566560397) (lf 138000521101360) (lf 112713566560397) (lf 112713566560397)) (node (lf 136905708437688) (lf 999907980068044838) (lf 136905708437688) (lf 136905708437688)) (lf 11543592984)) (node (node (lf 2617548809) (lf 1080980466318524500) (lf 2617548809) (lf 2617548809)) (node (lf 103367511405016791359471638) (lf 675614713043927048) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3195179) (lf 1409180))) (node (node (node (lf 1138699) (lf 16107536496) (lf 1138699) (lf 1138699)) (node (lf 11437512784544503578662) (lf 134699570495500) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 131407143526567) (lf 101165002129428) (lf 131407143526567) (lf 131407143526567)) (lf 3252619)) (node (node (lf 14161240211) (lf 13691781196) (lf 14161240211) (lf 14161240211)) (node (lf 15369609413) (lf 138003205521440) (lf 15369609413) (lf 15369609413)) (node (lf 16175169712) (lf 792724797103849504) (lf 16175169712) (lf 16175169712)) (lf 1138778)) (node (node (lf 12819095703) (lf 1080987068757049440) (lf 12819095703) (lf 12819095703)) (node (lf 7449731147) (lf 16846143672) (lf 7449731147) (lf 7449731147)) (node (lf 3219847) (lf 999907980739133488) (lf 3219847) (lf 3219847)) (lf 15435874328)) (node (node (lf 10994736874783047434250) (lf 1026943867054456922) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 16711950553) (lf 6493992579054663139336) (lf 16711950553) (lf 16711950553)) (lf 3309887) (lf 1035927980323160118))))) (node (node (node (node (node (lf 548869) (lf 14228357204) (lf 548869) (lf 548869)) (node (lf 97318390292645) (lf 1080990361923141722) (lf 97318390292645) (lf 97318390292645)) (node (lf 190221619118106) (lf 6494001586253917896712) (lf 190221619118106) (lf 190221619118106)) (lf 3227973)) (node (node (lf 1155211) (lf 126456723505254) (lf 1155211) (lf 1155211)) (node (lf 105015777091751) (lf 1130488178797658132) (lf 105015777091751) (lf 105015777091751)) (node (lf 135805189808295) (lf 6493992585651732906004) (lf 135805189808295) (lf 135805189808295)) (lf 3473785)) (node (node (lf 117108525670547) (lf 15302393956) (lf 117108525670547) (lf 117108525670547)) (node (lf 125908377247941) (lf 1130494776941264932) (lf 125908377247941) (lf 125908377247941)) (node (lf 679987) (lf 96764002959392) (lf 679987) (lf 679987)) (lf 1106026)) (node (node (lf 53328528744465) (lf 954875276960628812) (lf 53328528744465) (lf 53328528744465)) (node (lf 14966972615) (lf 1130512370872401982) (lf 14966972615) (lf 14966972615)) (node (lf 3514795) (lf 972874283515314224) (lf 3514795) (lf 3514795)) (lf 12885639192))) (node (node (node (lf 1204363) (lf 112160655720524) (lf 1204363) (lf 1204363)) (node (lf 4228259887) (lf 1130484879457419272) (lf 4228259887) (lf 4228259887)) (node (lf 53332287299617) (lf 7969903241739952013320) (lf 53332287299617) (lf 53332287299617)) (lf 3342673)) (node (node (lf 7527046286980775231620) (lf 125355869110362) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12886417590) (lf 137998775877654) (lf 12886417590) (lf 12886417590)) (node (lf 8121098345) (lf 122058139926548) (lf 8121098345) (lf 8121098345)) (lf 100064618266648)) (node (node (lf 86871553228934) (lf 136353669906516) (lf 86871553228934) (lf 86871553228934)) (node (lf 13356277897) (lf 1130496976098770982) (lf 13356277897) (lf 13356277897)) (node (lf 1728691) (lf 972878685588357156) (lf 1728691) (lf 1728691)) (lf 136348502523990)) (node (node (lf 15235113123) (lf 8855464088253328293964) (lf 15235113123) (lf 15235113123)) (node (lf 14295916739) (lf 138003609108554) (lf 14295916739) (lf 14295916739)) (node (lf 3260687) (lf 1071975470918910040) (lf 3260687) (lf 3260687)) (lf 1035944469373550616))) (node (node (node (lf 4630683653) (lf 10469851222) (lf 4630683653) (lf 4630683653)) (node (lf 16040452263) (lf 1130514566271811592) (lf 16040452263) (lf 16040452263)) (node (lf 15504007363) (lf 7305577262904345001996) (lf 15504007363) (lf 15504007363)) (lf 3318163)) (node (node (lf 7600842271574581133446) (lf 126456051843126) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12953567416) (lf 1130534358420930582) (lf 12953567416) (lf 12953567416)) (node (lf 7584211023) (lf 7969732112650693017622) (lf 7584211023) (lf 7584211023)) (lf 100067101958198)) (node (node (lf 1270031589404983306) (lf 126459138850916) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 927853687049044106) (lf 1130512369530224682) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16712130791) (lf 8781442903887011250214) (lf 16712130791) (lf 16712130791)) (lf 125354795368472)) (node (node (lf 6912663591) (lf 116555346821204) (lf 6912663591) (lf 6912663591)) (node (lf 121510330671253) (lf 6493884492663606050824) (lf 121510330671253) (lf 121510330671253)) (node (lf 3244321) (lf 122060287049816) (lf 3244321) (lf 3244321)) (lf 1035951066443415576))) (node (node (node (lf 319495) (lf 100067101720630) (lf 319495) (lf 319495)) (node (lf 1080969475564880016) (lf 1130494775330652172) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 1892455) (lf 972854492306014220) (lf 1892455) (lf 1892455)) (lf 3391851)) (node (node (lf 1543675923) (lf 100062672371766) (lf 1543675923) (lf 1543675923)) (node (lf 8338874188302428700867) (lf 137999715434528) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 62129856716849) (lf 972859989864153110) (lf 62129856716849) (lf 62129856716849)) (lf 1008906378532012043)) (node (node (lf 120956816359564) (lf 12885639254) (lf 120956816359564) (lf 120956816359564)) (node (lf 1062970472097464516) (lf 1130534360165761072) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 2056413) (lf 972868784883367974) (lf 2056413) (lf 2056413)) (lf 1008906378532012056)) (node (node (lf 3288637449) (lf 1026943867054456918) (lf 3288637449) (lf 3288637449)) (node (lf 48934106603545) (lf 7969669054559328321544) (lf 48934106603545) (lf 48934106603545)) (lf 3309873) (lf 11544002650)))) (node (node (node (node (lf 286739) (lf 15302099044) (lf 286739) (lf 286739)) (node (lf 97318390243469) (lf 1035951066711900256) (lf 97318390243469) (lf 97318390243469)) (node (lf 15101304989) (lf 747672311913824264) (lf 15101304989) (lf 15101304989)) (lf 3211591)) (node (node (lf 1155085) (lf 1080976072298594380) (lf 1155085) (lf 1155085)) (node (lf 135802102669479) (lf 1130493676355878932) (lf 135802102669479) (lf 135802102669479)) (node (lf 1108012517094375590) (lf 7969732111551181389844) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3416479)) (node (node (lf 116558702747794) (lf 16644571256) (lf 116558702747794) (lf 116558702747794)) (node (lf 8412670172895966150788) (lf 138001058660388) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 2007267) (lf 107759119400992) (lf 2007267) (lf 2007267)) (lf 116561118552148)) (node (node (lf 10625756950164884619280) (lf 8486457149184428113996) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 62128917192783) (lf 138003609010238) (lf 62128917192783) (lf 62128917192783)) (node (lf 3227913) (lf 104465953521726) (lf 3227913) (lf 3227913)) (lf 954875276826345496))) (node (node (node (lf 1597587) (lf 1080976071224852556) (lf 1597587) (lf 1597587)) (node (lf 7449468971) (lf 1103472077786349576) (lf 7449468971) (lf 7449468971)) (node (lf 123709958095064) (lf 122054918340616) (lf 123709958095064) (lf 123709958095064)) (lf 3473749)) (node (node (lf 1302673) (lf 1026943871886327904) (lf 1302673) (lf 1302673)) (node (lf 16644571321) (lf 1130496975025029142) (lf 16644571321) (lf 16644571321)) (node (lf 1630363545428901930) (lf 909808493958610964) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 9060401176)) (node (node (lf 18143619768341) (lf 868438) (lf 18143619768341) (lf 18143619768341)) (node (lf 118760544960648) (lf 138001058676774) (lf 118760544960648) (lf 118760544960648)) (node (lf 2007253) (lf 7969876235535350530084) (lf 2007253) (lf 2007253)) (lf 1117015860944044043)) (node (node (lf 827429) (lf 1080976068272013388) (lf 827429) (lf 827429)) (node (lf 46734814781461) (lf 16442523728) (lf 46734814781461) (lf 46734814781461)) (node (lf 3227925) (lf 8781560015069509140550) (lf 3227925) (lf 3227925)) (lf 6040502296))) (node (node (node (lf 11074084997) (lf 131951865233498) (lf 11074084997) (lf 11074084997)) (node (lf 7583703087) (lf 138003608567816) (lf 7583703087) (lf 7583703087)) (node (lf 57731139018789) (lf 999880490532110348) (lf 57731139018789) (lf 57731139018789)) (lf 3490145)) (node (node (lf 5435957261) (lf 7822338321638029361206) (lf 5435957261) (lf 5435957261)) (node (lf 4765294659) (lf 1130496975293464602) (lf 4765294659) (lf 4765294659)) (node (lf 7449927759) (lf 7969741119849947774998) (lf 7449927759) (lf 7449927759)) (lf 125355869397092)) (node (node (lf 711654513434574986) (lf 15435907174) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 113263322349706) (lf 138000118644778) (lf 113263322349706) (lf 113263322349706)) (node (lf 2039929) (lf 909828290939273254) (lf 2039929) (lf 2039929)) (lf 136349911810072)) (node (node (lf 127005875364007) (lf 1008922871877861460) (lf 127005875364007) (lf 127005875364007)) (node (lf 9003002017000365523092) (lf 6051198663690790535176) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3227943) (lf 1035953265466703896))) (node (node (node (lf 1368199) (lf 14228488276) (lf 1368199) (lf 1368199)) (node (lf 12282388643) (lf 1103489670241091596) (lf 12282388643) (lf 12282388643)) (node (lf 57731273252903) (lf 828744804740546580) (lf 57731273252903) (lf 57731273252903)) (lf 3408241)) (node (node (lf 10403094675) (lf 1080963973643976758) (lf 10403094675) (lf 10403094675)) (node (lf 11953940561512599404548) (lf 16443179040) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1657386792661942320) (lf 972878684917268506) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 1116992772206690358)) (node (node (lf 4228128799) (lf 123158187999322) (lf 4228128799) (lf 4228128799)) (node (lf 8707854107422429315212) (lf 134703463465030) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 137455329968348) (lf 972868785957175334) (lf 137455329968348) (lf 137455329968348)) (lf 1572888)) (node (node (lf 1333122667527847972) (lf 1035953265466703958) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 66526963769429) (lf 747672307484590088) (lf 66526963769429) (lf 66526963769429)) (lf 3506485) (lf 136350985846904)))) (node (node (node (node (lf 1106053) (lf 16644276344) (lf 1106053) (lf 1106053)) (node (lf 792728653582860428) (lf 9150621013826612281444) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1008927826794610844) (lf 792708308187611144) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3162443)) (node (node (lf 112710479126669) (lf 1035944474071318612) (lf 112710479126669) (lf 112710479126669)) (node (lf 105015642742935) (lf 134702523645972) (lf 105015642742935) (lf 105015642742935)) (node (lf 66527500755045) (lf 828753600833699860) (lf 66527500755045) (lf 66527500755045)) (lf 3441023)) (node (node (lf 47830433718291) (lf 13691076684) (lf 47830433718291) (lf 47830433718291)) (node (lf 12027664488512300269574) (lf 1130514568150859812) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 2023651) (lf 14899019808) (lf 2023651) (lf 2023651)) (lf 112159514902604)) (node (node (lf 11208532131) (lf 1026932871938097228) (lf 11208532131) (lf 11208532131)) (node (lf 12396716465226540220432) (lf 134703328591940) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 3195149) (lf 122059079745606) (lf 3195149) (lf 3195149)) (lf 1026932871938015256))) (node (node (node (lf 872488965) (lf 1035944472997576788) (lf 872488965) (lf 872488965)) (node (lf 11879702699) (lf 1130496974085505032) (lf 11879702699) (lf 11879702699)) (node (lf 15101296856) (lf 666609712812425228) (lf 15101296856) (lf 15101296856)) (lf 3408215)) (node (node (lf 1433739) (lf 1080990365949755494) (lf 1433739) (lf 1433739)) (node (lf 106115691372703) (lf 1130507970141470742) (lf 106115691372703) (lf 106115691372703)) (node (lf 15906676941) (lf 122055723646996) (lf 15906676941) (lf 15906676941)) (lf 136348502523928)) (node (node (lf 48930482233367) (lf 868442) (lf 48930482233367) (lf 48930482233367)) (node (lf 1663051) (lf 137999850012710) (lf 1663051) (lf 1663051)) (node (lf 8121147479) (lf 999917875538624548) (lf 8121147479) (lf 8121147479)) (lf 100066027552792)) (node (node (lf 125355869642914) (lf 1008922871206690900) (lf 125355869642914) (lf 125355869642914)) (node (lf 12544182333624451366932) (lf 1130534362850115672) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3277079) (lf 1071978770393317446) (lf 3277079) (lf 3277079)) (lf 7114244120))) (node (node (node (lf 13221601413) (lf 1080987066341130336) (lf 13221601413) (lf 13221601413)) (node (lf 132503030849709) (lf 1103463281961631756) (lf 132503030849709) (lf 132503030849709)) (node (lf 1603338648727093284) (lf 828753600296828940) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3424613)) (node (node (lf 3288604689) (lf 8486421108292781178934) (lf 3288604689) (lf 3288604689)) (node (lf 13624713411) (lf 1130511268944838682) (lf 13624713411) (lf 13624713411)) (node (lf 131957436235950) (lf 999895884366217238) (lf 131957436235950) (lf 131957436235950)) (lf 12214951990)) (node (node (lf 86871821664394) (lf 136355548954736) (lf 86871821664394) (lf 86871821664394)) (node (lf 42336231399437) (lf 1130507971886301232) (lf 42336231399437) (lf 42336231399437)) (node (lf 206716307046488) (lf 101166210678822) (lf 206716307046488) (lf 206716307046488)) (lf 123156845821976)) (node (node (lf 1035927981531652230) (lf 9150611997831264501844) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 47834326425623) (lf 7969660047360073564168) (lf 47834326425623) (lf 47834326425623)) (lf 3457321) (lf 1080990361923141656))) (node (node (node (lf 1677860873) (lf 15302230116) (lf 1677860873) (lf 1677860873)) (node (lf 169328146415636) (lf 137998105182220) (lf 169328146415636) (lf 169328146415636)) (node (lf 108203214782563847118798886) (lf 675621314945531924) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3391859)) (node (node (lf 12013723795) (lf 1035927976967716918) (lf 12013723795) (lf 12013723795)) (node (lf 117111747289283) (lf 138001997414432) (lf 117111747289283) (lf 117111747289283)) (node (lf 132507124990128) (lf 972867685371379744) (lf 132507124990128) (lf 132507124990128)) (lf 1106006)) (node (node (lf 10671579287) (lf 1026943873228505184) (lf 10671579287) (lf 10671579287)) (node (lf 5436465223) (lf 16845832272) (lf 5436465223) (lf 5436465223)) (node (lf 3162371) (lf 101166479114282) (lf 3162371) (lf 3162371)) (lf 737304)) (node (node (lf 1342097980609806346) (lf 1080990361923141718) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 15101272277) (lf 122054917750792) (lf 15101272277) (lf 15101272277)) (lf 3424567) (lf 100066027847734)))) (node (node (node (node (lf 1597573) (lf 126456723374182) (lf 1597573) (lf 1597573)) (node (lf 1062946280693858444) (lf 1117024657037197418) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 123160269275294) (lf 101164197412872) (lf 123160269275294) (lf 123160269275294)) (lf 3178833)) (node (node (lf 6346382602072256233604) (lf 125355869110358) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 9076626847213796245654) (lf 134700107366420) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8121032807) (lf 7969786154746709934100) (lf 8121032807) (lf 8121032807)) (lf 9060401163)) (node (node (lf 84023517438318590189256710) (lf 123159530176596) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 15503777987) (lf 138003608797220) (lf 15503777987) (lf 15503777987)) (node (lf 2056403) (lf 999890387747520548) (lf 2056403) (lf 2056403)) (lf 123151745466379)) (node (node (lf 11476983971) (lf 112157300310092) (lf 11476983971) (lf 11476983971)) (node (lf 1728595) (lf 134703462809670) (lf 1728595) (lf 1728595)) (node (lf 3326221) (lf 118759604551760) (lf 3326221) (lf 3326221)) (lf 1117004865827602456))) (node (node (node (lf 1409392645) (lf 10469720150) (lf 1409392645) (lf 1409392645)) (node (lf 11745452199) (lf 138001058430984) (lf 11745452199) (lf 11745452199)) (node (lf 7181492323) (lf 6493920523659648335884) (lf 7181492323) (lf 7181492323)) (lf 3391835)) (node (node (lf 1695879) (lf 112162400469046) (lf 1695879) (lf 1695879)) (node (lf 864796144030826654) (lf 1130522263792844822) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 62129856929895) (lf 972859988789952534) (lf 62129856929895) (lf 62129856929895)) (lf 1278091)) (node (node (lf 48929945329673) (lf 126458870415456) (lf 48929945329673) (lf 48929945329673)) (node (lf 99739700883462732043010058) (lf 1130534359494672422) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 974903) (lf 828755801064947750) (lf 974903) (lf 974903)) (lf 116558702215192)) (node (node (lf 125355869642884) (lf 1080980466318360660) (lf 125355869642884) (lf 125355869642884)) (node (lf 119311307530437) (lf 134706147213416) (lf 119311307530437) (lf 119311307530437)) (node (lf 3244315) (lf 122060286918736) (lf 3244315) (lf 3244315)) (lf 125351037190168))) (node (node (node (lf 7231862348606289805445) (lf 131951865233514) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 132503030833297) (lf 134699569905676) (lf 132503030833297) (lf 132503030833297)) (node (lf 1099008066820260004) (lf 882806691430170636) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3359079)) (node (node (lf 11879456909) (lf 8855392018564662329398) (lf 11879456909) (lf 11879456909)) (node (lf 14161600707) (lf 138003608715290) (lf 14161600707) (lf 14161600707)) (node (lf 131407076245678) (lf 882787997316579350) (lf 131407076245678) (lf 131407076245678)) (lf 954863185621057590)) (node (node (lf 86321998758028) (lf 1026937276158738516) (lf 86321998758028) (lf 86321998758028)) (node (lf 121509793849485) (lf 1103500667773452336) (lf 121509793849485) (lf 121509793849485)) (node (lf 1121531563521802424) (lf 7969903258232626429990) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 131952938975256)) (node (node (lf 7046750245) (lf 9150666041026793046100) (lf 7046750245) (lf 7046750245)) (node (lf 12618104419557713690646) (lf 6051207670890045292552) (lf 12618104419557713690646) (lf 12618104419557713690646)) (lf 3260715) (lf 12886311068))) (node (node (node (lf 106507) (lf 16644407416) (lf 106507) (lf 106507)) (node (lf 11437512784544503578646) (lf 1103512759985618956) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 127008828350631) (lf 972858889278324756) (lf 127008828350631) (lf 127008828350631)) (lf 3375481)) (node (node (lf 7748434236364146507923) (lf 14228652116) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 13758931077) (lf 16846143520) (lf 13758931077) (lf 13758931077)) (node (lf 974947) (lf 101166210138144) (lf 974947) (lf 974947)) (lf 15033491552)) (node (node (lf 14966579351) (lf 125357211336804) (lf 14966579351) (lf 14966579351)) (node (lf 7449731143) (lf 16443179112) (lf 7449731143) (lf 7449731143)) (node (lf 3227907) (lf 7969903263730184568880) (lf 3227907) (lf 3227907)) (lf 868376)) (node (node (lf 783720904639398026) (lf 1035951066443415642) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 136354476007636) (lf 828752500516749320) (lf 136354476007636) (lf 136354476007636)) (lf 3350935) (lf 100066027978806))))))
set_option maxRecDepth 524288 in
private def p29300 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23da75dcb3508e62e622cbc68d0b2d3ae606d8b369d6f37543294eb5973639045d64eb388a6394e2848e530ca53ac602a809e9d5f1a342ee4ead898222da755c16b1d5302a4753c0930b421a2c2ca4ea58982253a751c567009601340b24ea186fa0dfc5cc45838c2a02a42c185aa9d3f16940544e9d81520c642d28e9b8cfa184274cc06700d22cca74bce3f04823a5601682049d2709041024e9186fa0dfc45ccb5b134a2d6245bc8b7099622e2726c9a5173938f61aa879c912316d408e41f9857622440fc824505963a3c15e4b0f81d63a222f3c0db06f2179a2c0c581015115f6026807a83f339d40df824500de0a1c45482c103a202d40618169030200740188191032e0d3c71e8b6100ca2d340fc80650afa2c5a448c24500de2c3c0cb8e4d11223a3e0c08b7c9d133a240544e8d8cfa16d24c2c9850996260a745c5b50cfa1692744c5a71cf737e408e4891848a22445878197010e01bc06381d30a3a145473d45e78152139c2c0c5a904a616042f34e8782e22b02742c4a915753a0e0408083159d2d5606d80d314952c3e1228b0f057a0b0414382ca8b671a2c2d94b0f961e091403780af03022c7c0e882871c962d52740c04b00de01ea73fc0a91c87390c2c54e77848a01bc726c28703a12c3e12280871cfe0aec00e8031161e02bc061816903020d3c5a68191003a01bc7268065163e2d842bec1e703f201ec52341f9845e020c1be84a903f217742be85a30152035c57f4b0f848a01bc1608287112201ec5878b5596aa079c51f4e4d848a38f41608287052e2ad271ec18102fa2b02448c0af11210aee2b282bb1cee021c71e8e51048a393410c8e7f833e081272ec2c3050e0ae2728ce3d164a39dc72e8b3f03ba29540258de69c7b39dc15d820f16ce015472e8e3d167e07847284e3d80de09140cb8e3d03a139f60b8811c9cf70c842444e7983c22d9a2e6c68b0b9939466f38a549c9b08ec7268e51057939de15d8e75047639dc72682bc9cef0aec7288e758aca086c10f808b048239c272ec2bb0aca02ac05780b1057a096c72e821b1ce7087c738c1990409397615d80af01620af412d8b67115203741658e5d14a939be1c184229cdb1a2c3064e6b8b7a39a634685a29ccf170c0c54e65818e0dcc0c480a91c86170a731c08902a53986290851500da01bc14f88ba9cbf02bc1314e5d850e396e0f08b3e9cb3037403d4e5782f238fa72ac5b30d16162a2d6c5c50d1a16b215dce5717060b0c5b38e4d057606dc59281db167e395414382c09caf393415e8e558576091411d8b3f16ce076c0db8b249ca71a4c33a4e5185862e0a0dfc08b037d37ce0468df29c9f16042e94e4d83022ef2725c04b00f5392634786669c8f03640c44e45851204920dfc241040106de0db801d037d22ae0448e4485770aec45d88aa9c8b03d40ab4e438d1616826ebc053013d2ede5d189a5175522ee05d80bd058122ae15d88a91176091411d8b3f16ce07844558a5491770aec45482b9115629545c182c316ce07840f38b3f0ce22c92455c6d500f522a605780b105811b4603782450ce3065c0e842bb8aca147428682bb0ce22954195845c8ce31b4428a850d1782157414381e5167d16162c2867091230b2c15e46d58aca1474286804f00a2118a369cdd70aa11b4615d85650a3a143422e86d50da213d436946d1978214342b2851d08ba145424d86d1064a1222369c6d3117222ac17e82f5176e223a368c6d1116a22a417e82f5176e223236ac51d0a1a159436a845c85770aec44848ad803e00c40da48918aca147428a850d08ba156c36ac2fd05ea22ec45686d511222ede1a6833917550aee15d8bb69c7f02240ab4bb79c7a2edc28e8515158e2f042458e3f07aa2ef45d181811c830e1c2114e3f893e22826edc5331bb538f61438b8285770a245c142b98576030415c4e3b8a5e0bec20883c8834706840d185289c7314ac1fd855a9c6f0ed471ac6310aaa161e2c386888b1316243484e33812e0dc2718c5330ae917ae34785ea8b13162433f85549c5f152429582a50abd38b629985549c5706740194e2988560e843268e278c5a0ed2712c53f0ae917ce34985f29c4710a4315868f0c9538861d284049c3f0e8c1da4e1d8742383a316c6850c59386e314863d8d2618f270cc52b0ab5385e1ec8e158c5218d634986349c270b24708c26104b2031a225c02d005e112a707c54507d6383608d83da9c1714742878de09c1308fc0ff4e07882212dc18383669c0b1544701c4291c031a0c342864c9bff14b422e856d079137f61d083b2935b01ac4d3c0e100f50d1e16e8346934b02341c082dd069d12864d289a7092a12844d649a79366125c4d549a59352269c24d89a49bf7042c01681ba9bf319b42db4df7817202fc019419d833606742944df5811a293c6f9c383069d37c6038855b0a8e0c8a6f7c4f509fa08f46f6c38b018d37ae07983aa9bd310341b645618a8e15821ccc3750731379e035807a9bcb10341b8456387fa158a6f1c52b0ac51076306868b0c3d0d1e0468381068d106620e80c30831378620a856e9bbf090c10044af867212ba6eec55308a61a0432ac68f0ca9376e2a98dd98ae6375e33f8dd58d261a426e9c53707da15520a8c0fd02a127466e989d107ca27aa6e9c3e907de26fa6e8c3a7075200ca6e7c19f047e07626e6c3a50805) (ReplayFast.packedGroup 6 0x3c3e7878ad09ea7018c03c4ef182f63d4c7788b389e9f08b41118b569de33cc4778817b02f205a40318b8f15fe2d340688083045a3da405485a10d16170c7a74f6982f63d9c5d389a5173a0ddc5d64f67818603041bd837d173a2ef47b2c48509bd3d8e2548ba6952300dc01c8a671dc22a427b0c063007a01e27afc4df090a2e6a7aec23516a13d6e06880d515f53d667988b090ce3030405d86709eaf119c0e94f5583c22d827a9c1e502f62eea5a7caf9134a2bda591cb2304062d3a7a8c66d0bf53d3e0b48f4d826a06227a5c1e11e913bc64558ef09e932d5c13d8ab09e8f08ec7724e7181d605c4041827b028e3c9c74685be9cd300540548e690af52c2e5858b41011639c27a2c2891df53d0e11e84de840706641014f41869e2c5a79fc06d02fe049a79ec34f16b53ce60b980811e71181e33e86068c2b17fc30a4f3b810e08241004f398566051c2fe86470b813cde3468f358b4602a2735c0a91cd6051a799c23d09e93cc60458f0c8407022c10382029cef0a1c1644afd832e39da55fcafd157d3cbe02c8eb89e57018c0658f2a9e5b153c1574f2b812201e4794c18d0b313c9e075811c9dff01bc77f4f2582f23c8e11d82bc9e430e8c1d94f1f89a23c762b284f482a702242b3823904c602bc06f81531e3738fc07781669e3302242b3801b00b2015477e4f178aca087c10e8f11846e0812785c6d51e161dfc0bd8aff115605ec09a8ac09e171b54542877e9da3018c068816d03120474543ce8d0b8d2a1671f80ef11562a2c542813b154d1b561fc8f0b15a22b2436a8a2b03c22b4c566828d1e222a9236acf0b15a21b5454385670aca01ac026807b1cb202c40b18ed115ba2b8c27c84e710bd3c2e36a8a871e163c56035804d134d3c2e7858a2a9e27184418c4f0b9e162a945648f11826a1dfa785cf0b07f20a3456945e18c4e17fc2cf459d8bc2191c2ce4f0f95963afe06f820f04c53ac604380df041e3ac236ac6d515a60abc7878ebf14553c3e1fc877f02622a941468f0b959a3c260f28ae09d7f04042b3850d0a3e3afc78383fb07953afe035856702ca3a8c72c46d59e1628ac080877f1d7e2b2c0d786d515a207a457046d580d6159c070816100f61b5442c4ebf9e1628ac56981011d7e3c22786c19f047e0812784cf09135a0b22785c77f02762b22784c1010ace143428f805d00aa0f3c0b28f078e96040c41c4f05847207422ebc6730bad3c0e0548e439c8601e2780c01b00963bf60b3815495fb2bf4553814114512bf609c813714592afe55f8afd026a2932383c0af017615f21fccefd07f22a9456f817f0e0e04aa1fcc8ab1dfa0fe40778e3f1de305ec56043f99dfa22ac2b3850d0a3e3c041e583f905563bc21fcc3f908322b02780c92311563bf454281030efd38de1d183f31c6d161e2c386309dff08e43384efd91921dfc08d892e9df70b0c15c4ef98a66154a77ac08902ae054c2b3802d003603bc77a81b49def09341644ef5841e059a31fc68f0c7d3afe5438ac9025e04ec5528a2b009e3afa700c42b1c021552341c6850d053bce2d480a89de32ad4777c8ab15a53bb631d86510d3518ae347862a9dd708145a24ee985862b4a773c53d0ae93b8e0448ee29dcb05e41604ee38406080401680c11c7d22ae0bb88aa9dc30224077815902a92a2e09a813115151a4634986911c61391656784a915b501f61268e4503f201f459781e317013b761c88339174939161248e45057a01f412682ca9d1f15941c58ed49c8b01f474748bb84460894593407d849a391403e82491dba3b8445d82871da228d476bc1ed16793b460268ed691773914126807d049222ec1608181167209340e8801d032e3b5c7688a5303ce2c8a770c2491dbe159c0b08ee1050e0b040c087350fb61f9408d8ac09dc3159c0b08aad15d22a4409787349dbf05f414482c09dbb093403e824902f2395c160802d00360a1c76b8a35036a3b6e0f38b069db303bc72b4ed183d207b451a8a311d73065c0da4dd7815e02d46eb4e459da222dc124824d1dae006c026804f1d7239143a881db151e04bc5554ed780d6159403d80b31dab13f426d4e4580da05f47224ed395f205b455d4ebf80d60a24454807a9d7b3af4552816b154d39ee0b48aeb02d605b456788ab155d22de12688b6899f39ec03385a70ba202a426781c88bb71a2c2ed48b79da601ac15d81f90aca147428a8ed500f6037473a84f909163afc45b4ed580fa07e415d8ed50aca147428a84f709163afc5d8846d12a13b560258e7503f20aec2b2851d0a2a139c27c848b116d3b4e03e8ed183c2078c5294ecf969226945a34ecd8cfa173a765caaf152628dc764c13102393b160ed81e114613ae60278e9783b62b9a362ce4b14c115e62e3818d8cfa163a092ca47134a291203ec2bb045207e475c807d1d2e01b40be8289058202dc0628241164e04944558acd15d205ac7628567005e03b41a78161166a12a436280a90b422ce42bc841f0b8610940c64e9783f201f475c8aad1d9205b4574407d80fa02040418acd164e05e474b4ec983f22ab403282bb1d8a08a405485a10af2170c5748ec9026a04bc51a8a91009a379c05780b31d853b260c7842508322ce2763c4a916693b161bc8b369d87108c59c4ec181b602a275fc4e709ca2ec25d0c46d08e62e8275ec16d02e22b2247dc8fb0986)) (q (ReplayFast.packedGroup 6 0x3bc415c8f311d0605a457b8ab91ece04d45914f799ef208b41178b871eca2e527bccf31168a2d1c7b28f5c9d0b17e40bf85d11de20ae47988e8302d2030c06080630152168c34685bd0bba3d9c4d28f651ef2051c00780eb03fa3a145634f7985723cc47c48aea9ecf2ae4075814696072c0c5824f4d86ea2eca2bfc67d0afd19c67ae8f9e8bf3174477882b91e623a0c0b48063169a19c47b381830bf20aec11780a90b421a2c2e18ac11e9a2bfa2fcc5f905723bc40c18e5d0ba2030c0608f6516e13d9e15c85d10ce23cc45a68ef11d0605a4031817d171e08b405485a30d1a16f42ee8f79028e003c0fe8b9d177a26947b14671973a3d9c3384f798ba20ae406180c11dd73d945ce45d19de20ae47988e8302d2018c7758f790ba22b8c5678f87045e02a22e8cf9b1f2e05a47cc81810ba20e6455b4f999f363de47758ef105723cc4741816900c63e747cc80a89f3f2d141178b949f330ae47988ef103063e6415d4f9d8b421a2c2e18f9b0bf20ae47788169030639745788f4d15823e6e7cb811502fa3dfa7ccc22f16993e5e7bc8eeb1de20ae47988e8302d2018c7ae80a91f2e3e1e7bc8eeb0572030c06080bb016a3e3c7c3834e9f2f0ae47988f9715d63e245a64f979de20ae47988e831ef205a40318eeb1eba02a42d1868d0bba16f40a38f95801e07da7c9c13100f13e467c181d69f1f0ae47988ef11f1b3c2c7c5ce4515c50d0e25483429f133bc415c8f31159e05a40bf8399155d3d761168f5c9f0f169433e8611059a00c40318f5706313e1613c81d09ef33bac1bf837717653bae18880c3016a01cc775837b06ee2e947a0c34f05ae0cc2775ceeb0186030426f84671de20ae479880b500c63d047bc8319059a0b4c1a78af89ef33a0c0b486110cfa1694054822d15d53d0603180b5018605a415c8f311de23a0c06084df08ce3bac7bc84db09c23e141cd84251e82184433e85a5015208b420c8b4c9e83018c18c82d308323d027c2cef102d22eb456e817f157a0e6609a83989ef3188c313867d0bfe18442d5831901520b34169822d069e2d22775ceeb15e617e415c8e5d15e13cf62e88afe9dd7030c06084db09c2137c23380631e7a06047bf8b8b1dd60c643068f598d16187c2ef839a9dd7001c0098eea9e7b17e415c8b8f1d2339745be4b65831a188a2fcc5f916ca2d5c0c08b6096cb17e406180c10aca2d947488ed516cd2d9615c8f310bf22d041168ef11d0605a406180c100c602a42d1868d0bba2d945ac89a516b63d945b38e71895207ea5c1c22d0022004c0a5833d03f92d9677882b91e623a0c2fc8b41045a05a403180a90b4a19f430880c3016a2d945c18319059a0b4c79e4b8381860304233846b1ce117e606180c10aca3b5415c8f3103f23ddc2fc8ef11d0605a40318b05160602a42d28aeb059219f4485861109522c0c06180b500c6132c57c89a5069e2e0c57b4f41818602d40318ba7134a0d3c5ce8b83859a0c62338c9a5174d17e67bd82b90186030426d81f905923de47988f770aca19c47a0886b0432065c15c8ef115c605a406080bb00c607445c18279051a0acc56385f9026a03ac448c67d11213d0615c80c3018202ec05a81e71f0a07447ac890b0062065c2548f409f0b3bc415c8f311d0605a403184c70152169c33685fb1f0709e415946719de20ae47988e8302d2018c56a8b95098e19c2768c1351da13de615c80c301823dec26d81f905922432338c0a903ce16945888f790cfa19c455b85b504f23e0609a8f269d433a845d1837b17553dfe5c7817f156d3df62d080a89ef7159427e4f7996222dac14686709eef3d3c1138b4485733ddc15c8b389eef0ae47b44f759eea08cc11a8b309eeb2cfc1188b949c9b39345d34b1f8332077458f4b0b83ba2c2a7b9cacd03c22b427b8c20303ba2b2a7b7c4a9126d0ae615c817f155a07945624b4f958e147428a81fd129e1774249868d134a168c55d837d01512c0e1be837f169d17460c08af28573174415c8b028cef1a3c33b85089ed307945dd4f4b832a07da581c1e51605174657482b9857217440c08b389daf3b5c59545d18ba23c260f081e516c917462e882790b1f060477d8b7c8573163c15c85d08b1f0ae47788135159a03ac76842b9822a3bc40c182b91de22b3409a80d102d20e6607580811646051a15cc1151de2060c09a80d102d2018c2b3827b1e1205840b182b90312014c16485c70b9219f4336858f0c4a10642128079015e030405a803b007a2c445c2820f014609941a8835d09c22e2c1cc8b889e1309ec58481151dd600dc01d8a6d16223ac47a54eeb9de22b540758081022a060c09a80d1018602d4031856700f2162c3458577002a0b341a78419171210dc16882d3170a0c945c34b09818202d40c881951dd50ae609a80d102d20ae40c585c70cfa163c58442b99de209e415c81150bbe060a584c5671de2058c13c82b904f62b5408a813501a2018c03c803b03c22c247a44b238b7a1a342e2818b0bbf109420c45d19de23c240b481e1026a034403180811e4e16dc33685a70ba2177c0ee8f688bbf177c5914f6d88ce137a591c1dd03ca2c8a7b5cb5104062c922efc063026a05a479385b70cda177c0408195045607da7b4c169018603045858195045602a40e48e9108ce39c626f8b669613030479d8ebf163e2c240c08e711621) (ReplayFast.packedGroup 6 0xe2c3478a651e1a3cc40fc8b449e1b10741c5856514ca13e43478b23070e147428a84931d4a11cc7e28b2a9d4b3a944a84233845208cc5954b0383c22c9a532c68f14ca3cc45818b4494cb1a3c20e838b16460e0c1c38373018a02e404082b900c6147428a84931fce023c5328f3b164e08cc7868e7b0b052996532816b14c1023e2b38565011e0d541b68fe49fcf2d2475d8b8904023a9415e825d12a13f9648b84cb12292996347841d07162c8c1b98a6914ce08cc5324fe384f63f8625488c88d1f3d6c3474fdf80de08e40634fb9974a2ecc2548fb89fbb29dc79d8b4a8733147428a83989ce317747384fb98622147428a8fb9166d3f6e2b283791f9e2eda7c3c08d069e0b5c012834b0aca08e406380df1bc91a3e3478f8708393f6615c84228d1f107415c868f1faf0dcc2114f65848e3d9273cc5651da91a3e73c822d02e6107404082b900c602a42d1868d0bba1a3c7eb8e711c822e627ebc68f083a0ae47eacf9b08453a3e15c841f084a091c74782391ebe136c270839a9fa707945d84fd1884a0e527cdc38707162e8a347c41d05721a3c2114edf8b7a020400881468d1f39e4116808102e6018c05485a30d1a17743478e711f3601bc2d2867d0c22031476f81f69f371a3c73c822d010205cc03180a90b461a342ee8e711e962cd2738c22d010239c2347c41d0aca3f443478f9b17560e2c7e7c2471da91a3e7e88fcf1ecd199e333868f0d2a15c27e8ce79045a02040b9806301521684345861f083a0ae47e882391f362eac1c584db083e13845d28fcb884a0e6a7cdce79045a02040b980630152168c34685dd0b421a2c30f841d1f963e6c2ef4fd18622107428e85151f9e2eac1c58399847a0e627e7ce79045a02040b980630152168c34685dd0b421a2c30f841d1f960ae42ef833903fa108c0ca838b167d3f2e15c84231f930e2c5d945df8bbe0e5273cc41d1cf23e1e15c8e6e9cf339e47c3837906fa2e927c3ce79046a05cc20e80810572018c05485a10b4a1a2c33e861f0c223e1c7988b491f923e267988b4b1f56106421284c307353e1e73c823502e610747e58a651f1210747c38fb3857239045994f87857239047c34f89846a05cc7b3808105723e245958fb31f9b03142114fb3811608140cc8eda9f13018c05485a50cfa18442398fab1f1129961018f3b0102018c05485a10d161654532803b03ba02445334a658b421a2c2ca80811f6629927e5c235010205cc03180a90b4a19f430882b916922c9c7868fc99c822d1a786c4731f562d2a73cc41d1f462d440458f0d167e39e47b5cb5101163c3459f81dd1ed53f1e59381e116813f067e08b991f870dd45cd4fc186f60ddc5d24fb5844e08c45954fa385722c7e1c58422883b10747da8b1f1f463efe7df808102e63f047e18b609f8b159427384f90996254a7e1c1ed17753f064d28bbd173a0dfc11780630152168434585a50cfa18442e78fc100de168c34685dd0c3e08e45d68fc31f3e119c0e98191099607f27e1c22f011a0b34009834d03fa0d4426083969f832ef41178b9d0572018c28e85151672124c0ca847303921c0413c827b02562b0258fcfb5169a02347868b391eaa023411b8b1e9f6b3ed47dfc0d517593ef6235894e9f772ce45de851d0a2a2e747dcc4931f6f11cc4a74f3b846e3cea7dac41d174e3ed47d1cb8f1d233e8c59c8e9103f13e8e7aa82b904763e8c15e4fb5883a2ef41be808100c605cc11a80a90b461a342de85dd1f6a3cc45a684a903fa003c0a34fb5883a2ef41be808102e6018c11a80a90b461a342ee8b391f6a2d34254819503f93ed659c841d177a0df4040817300c608d40548f550b421a2c2ca8081046e3cec53d8fb3806e02427d8ce5d16ed3ebe599846b16793eb65c382bd05862dc25cacb31172a0af27d3c2d701be0dc25cac2c3165d2c8e15d8b9481a7034c06a8b5c883b2c8c04689a5070a0d2c1a78b9d06a20b345d68fa706ee035426d84df09c2119c1cb841d1f3d2c8e5918fa7847a091c7d0cb611f3b078459c4b23975a2c8c7ce8b4d1f4205ac57f4fa189be119c5d382b91f522e3c1608fa11f4e3eae1ba806305a60c627d4c4df08ce0dd406a808100c608b405485a30b4a1a3433e85bd0bba18445c18f9f1f4f2e747b28fa59ed22ce27cfc06306313e760458b1e96472e9c5d680b907122e747cf8b8f163e2d347ce8b231d0d3e7615c82bd05822e9c169837501aa02040318fa10632119c26b84e11f3a088c5b08fa385862df27cec375015216842d1868b0d1a187c2ee8f9c9f4309e45d3837501aa020403186110c2619f433685a50b6e02a41158b39052e2bfc7c0cf8115813e7e1c48b9d05a602e41ba80d50102018c0b98b1f169a08b405485a10b461694345868d0cfa187c2ee86110632119c26b84e11f3b0e5c7cdc33903f52c7e7868b1e9f3302a42d0868b1f2f187c1cb4f8f966e3e260f08b5c9f0f07845ac4f6796b63d5e0f08b349de338441618e609dbf018c0c88013032a0c647ab8b349d0b3b4457f4b239dbe2df258fc205163e2ce22e8c08b048608140188385069d0e6624784de85733d6c15c8ef1018603042e8839915b226947b28f8e960739745a145f99e622d0a2d5c5ab01510e662e882b902d2030c06085f9030205fc7bc8e85164626947b28f6707322c0a7b3cac706fa2aea591c17f0ba2))) (q (q (ReplayFast.packedGroup 6 0xd0c15c8b7d16a2139c1cd8425083e2d3272dc1490bf20d0c20e83110a2a1474249856509f20ae42118b611cb639762738b6a8bf30d0c0a485651f9e05241a18fcb057217e449ac4231fed17e60a4808100c617e47a780a90b461a342de85dd16f91a3e0f08b308bf305242fc868f1f6a0894598468f8bf20d0c040806301522c0c2e882431eda3f5a2fcc14916ae2d042e882430bf10d0e0a4841d0aca24d4798834303f213e45a1868f02e63fdc5918b450706139c5c484a914111a3e20e8149126a3cc41a181f90ce2020403180a90b461694346867d0b7a1774308868f16fb10740408f8896872d9c49b8b0b898224e2347c56509f22d045a884e71412132c5a68fab07062d221a1c935018a0ae41c583431fee1a3c7434343871624d406282b906860b041438b7c86870e1406281490102018c2b28b0b1e9e0d0a585c385126a3cc406281490102018c2b28b451682089c1a149358622052420e851d0a2a15945a184f9092624d40b98b2316d6139c5958b61161611cc1c18a0509523d9a5b5ca090996281a49ac149168608cc040806301520c4428a851d0926159427c841d126a078459c8b3f07063c3475d8ea4926b0c4428a851d09262cac5b38473126908ce7ba82331ca12d0e1c581491f4122ee45d822b16552c2e0628b0b165517e60a4808100c615947da834381523f5c233833f89fa135a0a4c2b9067e3cc411c814906e60d0c2fc8f5f083a0ae455a8e41173517e61a1837306f62eb45d28f87083d0d0e1b9837706f20dd47fe8bb7083e3d947c38b9882930cfc11c82b90bf20d0c19f8fb1029118661c58bac82930d0c19f8f31083a018c0408b8b02922d2a1a1c33f04720ae41a185f982e63eb21a1c343067e17e472e8fd916f90d0e2fc833f0472020403183431ef202a42d0868b0c3e1864798841d05722bc62118ab5973a2d345de89a51ede2e9a30ccf651d1e2e721a1c5f9067e3cc420e80810572018c55a86710152168c346861915e22d145918b8f0686107c7c38b8895e3168c3468619067e3cc415c8423083a02045de8b4d1f7e0d0c5d34ab586220cfc11c8f311fb22e3c20e8073169a3ea455a8ba68e2f0d5438b4ab58dfa3d022fcc33f04723cc415c8b6b05620b0472e8fad04f20a5c2fc8b71057602040318b43045e02a42d2867d0b6a2ad4793813515e12dc61c48b70950f2a1c0c745f996d60cfc15c823905820a5c1588fad083a02040318f4b05763a441c185f9045e02a42d085a30d161a342e18619083210941a18af9157604d40c7434385a60d0a2fcc33f1cba17e27a5cb6b067e39747fa4b6b96d63d2c0b98ff7070e2e1a7a5cb6b067e3cc47c0841d1e962d145c38b23134a3dbc5c44f4b867e3cc47c086710102018c7a580a89ed72d341c38b4696d70cfc15c8f6b02e605c45b58ab69ed70cfc7988f810ce2020403180a90b461a342ee85bd083a3dac7c4cf9502953dae7988b4d0706169433e86110b421a2c30f8f311ed63e245a44b6b96d601bc1468f05005a04b27c0c33f1e621074040806307160e247fb8f81170e2d1c0a4c22d0152168c34685bd02913fde0b98b8e9f033e047fac38b16f93e061c2838b15fe0cfc798808100c63e040548b8f1fd708b45a64f81867e08e403780630b4a19f42da8fd708ce075c13c828d1f013f5e2d2867d0c22168c34685bd1f563e7c7f58b88867f0cfc11d82b9057a0b0c59782b9067e08ec15e82c303ca2e027d2cb2305a611cc74e433f867e3e927e9c48b06453e967e98b36867f3e9419f83731fb10cfe19f8b311f4a0ae4211841d01020e1c1c58383170e2c8c5c4847305a63eac7fb860f162b1a3430c433f9f4a0ae47eb8fa505720cfc2114a71811608dc06345df811a0d2a19fc1731f4a10740408063070e0e2c1c18f75015216842d1868b0d1a187c30c833f16662cd459f82d31fea177a19fc08102e6018c05485a30d1a18642ee85bd0a2a0e2c28e838709260e0c05f841d1ffe2e645388b15067d3ffe040817300c602a42d1868d0b7a107415c814b126a03940758473024e2b1a7fec3751c993fee04582011ff3097c0634ff786860cfc5a283551e7629b27a5c5a30d1a16f40b9841d01020522538c23101020d545388f3b1e962d1a58ac17301022e0c5a381dd04062c527fac34306aa3fce5938f3b14cd3fc62378bc09fdf29b479d8b449fdb2eec2378b389fd705cc20e80810022052a20ecf5b08393fa60548e8b023d3f9e2b28fcf84923b527e5c5651f9d3eb60a2816b1d7a2bcc347c297058110763478fd908392dde06f8fde94cb02341a7468f8d1e10741c3838b14ca2e1c5bb8b5903f22e560f08b3296ef0ae4062868f083a0e1c7d68a658d1e10741c58a6517162ddc5ae81f903c22cda5bbc2b9018a1a3c5328b8b057a0b0c5bb4a658d1e10741c58b23070615945328b9509f23f2c0fc8b8916ae12a427389529f9710741c58565172a13e43478b2314ca0e0c1c3851d0a2a124c7b38fc589523a9426189529e1b169433e86110b421a2c30f8fab08e62cac20c84e71f952e56347841d07062e547868b891cba2dca786c68f083a0e2c5918a65070e15942548f0d129e130c27a89529e1b147428a8488972b1a3c20e8a650706031415c8b9517120af41618b72972b10741c58515070e1474249868f1646031415c84a9129e11cc5ca4a65883a) (ReplayFast.packedGroup 6 0x17e455a8f311eba0cf44558157005a039407781d31c8a0cdc4d28ecf15722a64041813101523c142d2827911213916190838c956b052403c8b030bf2054c7ba8ab49607031405c81491e160ae47cd8e4107062c0c2548b98956b03541b980c501720ae4031833d1156055c01680e501de081452e8337134a3b3c5998ab91532020c13d81311d1129761b981491e16018c52e80830152169433e85b5156a12a459a8abb15e22a6a55ac063158e2a8c5788b3e94bb0dcc06280b900c601cc55a8b27155e021413d80a91d163b2a19ec0d506e60524785806315b22b8c4d28e4515b6080c79d808515962974054803b06aa3a9a03cc0c5017e02e40a981491e160ae419e88ab02ae00b407782051eba133c0e9846700f20e0c5858bb781aa0dcc06280b900c60d0c55a8b7195762a6c56bc083007204c4781407982a60cf426780bf01720ae40ab802d018a074c23382051eba03541b9814900c617e45a68083015216842d2868b0cfa162c3088319000e2a1403c44cf818a02e415c8157005a081407780e5115605247858ad70706133c585c175158e2aec347c4a9155d133e7ae80d506e605247858063099e24d404180a90b4a19f42da868f00c611cc5638aa315e309ec76444cf81aa0dcc06280b900c60d0c5d58b35156a2aec2678a9a95af22ac06280b90572055c016820501de039406a8a9d829217e47ae8063177a2d3459c8ac1153a133e041819504f604c4267493596a211cc593433d82923c2c571833d1e6224d219ec14915c63c2c566833d126b39142c1c38315bd0cf60a48f7082a7052415c8567047a24d411e81490572159c2c18b710b060cf40a4871715ae2bc411e84db02920ae40378f651fbe384456c825f02a52bc611e858309b60cf415c839900e238444814ad7847a136c18883991fb22b5a38bc5670aca0224043808d14ba0db438b8ada95af052403782b91fbe384412f815315bd160e56b85830c312b5e0a4838b0bf20e241b980bf01723d6c11e82b900c62c0c56c8083045a22ac0ab80a91572039407785a5153219f409885b5023a2c2c13d8b328b070e2c1c28ba715e23cc40a4838b0bf20dcc05f80b91eb608f415c858302ae00b40e984671fd60d0a2c1caf11e6205241c585f906e602cc05c8f5b047a0934567822d0b060d0c1a8835306aa119c56b8a5d09ae015c051825d15c207ac7874af187160e145d38149071617e41b980b9047a0ae45788157005a08145db822d1ca308c45934bb79eb63fb41a14af182920e2c2fc83731eb62b34118834308de2b8219ec23d02920ae42b3833d126b2b540448e6302ae00840778af107162e3a19ecf5b047a052415c8567067a24d45b8cadd16d702247318157004203bc578cb6b018d24d67ad833d02920ae42b3893515e23d9456c80891cc6055c7ef80ef16d52bc67ad833d0732269449a823d09b62bc4116808302920ae403184230bf23ff405485a10d16187c5b88f6916692dc62708f5b02923c2c19c8396926b08f47ad833d09b61384578822d0106052403183771fb217e405489350b421a2c30f839715be2e9c1a8808906950cf60a4838b0bf20e241c28373017e02e4578822d010608f403180a90b4a19f42da833d16162dc430c4b0b82920ae40318ad91156055c55c802d01ca03bc54c8131023a09e4782433d95e2020c1168149071617e41b980630152168c346857b07120e1405c823d067a2df45858ba4867b020c0a48f0b0572018c56c8b331732055c0ca833d01ca03bc00a803915312df60a4838b0bf20e141b98b71926a2e9a578c1490572159c5788f31159e0224731815701de2d0c7ef8b6b81be059a5a1c38b16992c5e736858a940b052415c8ad5168a02245024af1847a0ae4578839909b601c47fd8b271c823da2578cb17047a052405c838507160e245788b03156a17e41188b0a962f032c06a8fdc96170dcc11e89350c312c0e0a482b915b228145a34af182920ae45668a05164d2ad60a482b915b62d24502ce9502ad24d60a48f0b0672160a2fcc175158222ac56f4583810a018c1a180a908ce168426b868b09c23e5a20ecb4904062c5a1a1c063010a160c7d541498292107403b8776829324d41a181490bf22cdc30c8fca926b0d0c0a4841d126e159427c8b0b17651a3e7638b3e8bf307841a1814916b90d0e1a1837706f20dd47fe8fa3176d0d0e2fc8343083a0ae449a868f1e622bc2347c68f068607847d98b38926b1a3c49a8f31029215942fc84f9068610745028387156928165d184e7127124d6347841d068617e40a4856509f224d41c38f9c926b147428a8ba309263972347c14906862d643478fd916c11a3e0a4838716c117e61a18149057217e412482c10d1e3f2c1438b708d1f05243478a051fcd1a3e5ac83891fcd17e61a18149083a020403185f90d1e3cc47e58f7707160e247fb8b470152168c34685bd0bba3e22347c3430bf20ae45028935068617e434781490aca13f4581447588ea19dc3304b038102018c1a185f9044e02a42d1868d0bba16f45be83430bf2281426d8243160528161c48b948bf305245ac83891eca3c2459543438292107428e85150aca0c442fc84f9068607e472884931cba2dac5958473098228121a1c343057224d42fc8e5b1e6219c404080630152168c34685dd0b7a1684345861f083a05242b284f91686)) (q (ReplayFast.packedGroup 6 0xe0c5b541f982920cf40fc8078829301e419e82b9048a0b0414382bd05960d0c03c833d05720914160829704f23cc45b5814904660e2c15d434380f2133419ec07905720cf4046834302ae00bc1a780c507060b0413c8232867b01e415c83430112055c0168e93068622ac03c833d02920aea1a5c66d0b61052606981491e1639ec2548ed2867b01e415c833d04920b0413c823307163f9a119c0890572055c07288ab1d0a2b02112c38b0731034e03c80d31eb608cc11281f98b6e07e2112c07901a63d6c11982b9048a0b0414b82791e6202341128157099e2dac0728385112208bc15d4225857201e47ad82250467034c04682b9067a0d0c0ab802f069e03141b9838504660d2a069cf5b00f2034c15c824505820a5c14382bd1e6222ec1658a9101120ae40ab80e51cc601e476c82c104f20af40a48f0b0ace2dac542889102ce08bc15d87770ea20e2c04e825d08661dc43c08edd0ef12a4603c82b9057a05245818acf04462b440a984db1de2097436548bb80f2034c15c824505820a1c15e88bb0596133e04482b902ae03940168079048a0b0414b82791e6201bc0318b6b150a224405983730106399405484cf154d22ee03c80d3099b0ae4112c24505820a1c0a48ad281a701e42908515044a133445580d30b6b3c947a382c3053d133606881491591089603c82b90a4214542668221057a0b0413c8225011222ac0ab829f005a0394161820511762242112c0790572088415e8149159a08947748ad0899b16d403c81491e162a4426682ba952316d41b98079067a3f9a2dac1491e160cf403c8343069609041248b4105763f1c2548f568697022415c815701ca00b4455807900c60b041028279150a224404180a90b421694345867d0b8616d40c4811d154d0d0e1a5833d80f2052415c85210a2a08ec15e82c105863bbc14f407982920ae419e8ad50112055c017834302920cf403c8f0b16b22cc47988b4509522c8c545cb8f140b0e2c7e548b980c6133c054458386e60dec7b28b86899f018c2d2867d0b6a3e1408e433d80f2052415c833d099e01bc7988b7d0b6e160c73785f88b07023415c80631172160c0ab80d3005e03bc1a7834d06e60e0c1a88b61140a2a2c054808316992a2e2d0868b0c3e2eb452ec4e7072d28160318b51158e2b5c551458382920ae42c1842315bd22e615c88ab0b06299401781268b0705242c145b7870a3f2a267c079067a269419b84cf172a22e2267c079067a16dc04682b90696055c017834f099e0e0c5d645b782920ae41c28a65005e38fc7b9433d82923c2c19e85b71e622c0c4558b0b067a16dc7988b0301120ae40ab80ef00f2034c4558f5d14ba018c5028abb15362d2401c813101062a2c05483731fb62e92545c0631c85281619e85b71e622c0c04482b902ae03bc03c80d311563d740318085140a2a440544a0582923c2c798868f00c61684345858b151612a45028a9295171684345858b00c6281455145b780f20d2c4558a9900f229742db8f57117116de19e8f7500f20d2c2db8a8b15230df47a64a8b9dc6021404482b902ae03bc07280d31156018c05485a10b4a1a2c33e85950b6a2a2c0f08a910122299c1068eda9517018c5588a9515e22caa2dbc5b71cb5297619e807902923c2c52e8f31160622ac0698b0b1606022415c815701de22ac7ae83111d42018c5458b7116912a2e7ae8063010a02a42d0868b0b86162c0a48f0b11561a3c04482b902ae03bc54e84a915160624582468f8d1e2b1a5a0cb5b168212a45b34a5d867a01e45ae88ab153201e419e8f7516ba022415c815701de039401688ab01a62974211833d1eea01e45ae80891156034c15c8157005a03940778a5d1d8601e47aa4a5d818a081452e4b5d8622145428e8493029215945718acd08e613e4752433d80f20cf47e580791dae2d6603c8f08953305d40b78aa6869705247b9433d80f2052415c8063017202fc062837307160e247ad85f9067a22ac0ab802d01ca03bc1028b7d06962d645cc8ab91532021409880a90b4a19f42da81e1023a3e14599434b80f2031405c82b9067a055c016820516fa03bc4558149071617e405f834b03a6119c5ae4b7d9e9e3ddc5a04b5d976e2ec40f68b5c953b3d6c0318a93155e281601c8f92869701e47c780791f6a3d6c0628b7d0592240a19ec14902a70e2c56f407982923c2c15c815300f22b54591808902ae00bc19e84a906872e241a78383171d0cf603c8a05046e2d1203cc1530572159c2b28079067a3cc411c8b6b160602341a5834f1f4e3f7a19ec33d02a63dd403c82b906862dac2118a9c9cb72cfc0f28bc0953b08dc0a485f9177a39342dbc0890572055c07780e5115605247858063010a0df42548b2715262abc098827b023a16dc33685a701520344575434382920ae456c8e4115bd0cf603c82b9084601e40a482b9067a02341a7802f1c7e2b7a19ec15300f2052478582b906860cf45b58237169a3d8c5de434382a605242fc8f7500f20ae406a8343011222ac0ab8b6b01ca03bc11b8a9c868703541888ea102922b8c5668adb08e60d0a5b5c56716d52c0e0a48f8c956b0c442444891955e3b44575433d82922b7203cc079067a031405c81491e160ae47e4838315ba2e940ab84a9005a08145a5433d975a01e61b980c5017e02e40a981490572018c06a80791606) (ReplayFast.packedGroup 6 0x34e02789ac811f012c4d640418a4214540a48041166a08cc1518abb04f62eac28e85151192132c24588c68083034c1cc85671e76058c10181f50a42145411982a30292010404081690a1a14742b284cf06da13d4245845f0652156c25088f70e1209ec59b808f1fe512862b284f517662a045e0835509410e6606985210a2a08cc151814900821bcc28e85150aca0e6427a848b0e2e3f142b28567167e2b1c13d86d4883b2d345de84a9102508ce069817f0292010436e80c3015e02ec28e851500f6007c7e941498102034c0b480c30182137c2338149166a2ea403382310afe2aec075827b046606540e485d30c8e17040a3423383be10720a4c0d3018202bc05d80b500f2159c29085150aca1864151814904063cec102836d003a08cc47d807b1469052629085150c320a8c0698041010205a40a483990e2e16a45568b3715d201940758375117516a605780bb00f216a413d8e4b145116a60ca80670182030c26f846702d2159c2b282331192230c0e483670676174c32385a901520c9c19e4717815e02ec03c8e4b146d0e662b3856506da058c119870904f62cdc1cc8a668e132af41cc8a5a8dab1b5411946fd803a01ec36e461981a605fc30c86dd015e02ec725461982fe159c2b2836d02c629ec5d6839986aa2012119c8c911860ce445f40418102034c0b480c31d320e647508f7504662e245988b23170e2c241698619156e03ac37e84a9168a3fbc1018b11008200542bd868d0b4602a40668f3c8dfb145459880c307322c8c5c384730a3a124c4a74619822a3dfa119c51501a6030c1cc851d092614841198b3517563aec384857f82fe2e9a119c0d301860e6428a851d09263a6404080c1016a148411982a30e2e18640fa8203040a064437e88fb16662ab45748ff3160e0b4c0758041019a00542bf809091f709ec55581df15891bf64638faf1742231a30cc5150a3a124c30c86fd16662c9c59e84a91f791c5e28a851d09262cfc5638ba304f62f0423788c68e130a8c3848aba8c333f8430c46f380f21bcc51b423381a6030c1cc80c1016a05fc36e8a850e2e2d32069c0d300f224d451540d381a601e449a8a4081a7020411980d31e76080c0b98935144523de47b84cb11f5288e03c84cf148d24d6069808b046e1c5e38b8204899f01e452a837d146a019c26748f791da23dc19c88d68e2f038436b423381a6022c11b820500f21c5c05982330dae28aa119c0d30e2e0e24059808b046e081403c82330dae290238bc08b046e08140118ffb09b508ce040823301a63cec1018e991f821c5c1cc80b3011608dc36b82048aff15fc2cc471780f2133c52346d7804616c600e807a899f01e451a8a4b1462288c118804106aa033c75440d38a3a1454069823314d205cc7fb8b8916622d145918e410952124c7db8b868467133c56a82330bf1133e7fb82339c820892069ce8301a608cc53486d7099e1c5c2d88423171d1c5e38b8e41174d1c5e2908515054616c4188871708462a422d8c3870b611c5e46484a91faa2ef2267c6d70466145428e849315261454119851d0926148406982a3099e2cd455d8bab1d761c2613d88c6899f1b5c1198a690a42145406982a302923a0c26746fd84f62ae4563868f1f6d133e7508e990dfa1c2459f8b37099e2ba2384ce99032a09ec55c8aa7157a2b1c347847301b22d3a37ec5150a3a124c46488c709522cfc7f88ba28de701e451a8a291fc6295236bc2330a42145406982a3168a2c9c557827b0c3239045a646d5864e0d9a30cc51d0a2a2d1c2498935118d08ce290851501a60a8c03c85670aca08f430c86d515aa2b6c5158acd154a2b7403580e104f61b5c1c480c7010e08cc38b46d7844a2b7a30cc0d30c3201c41c48423047a148428a82a30ace159436e80e1018e021c1b68b8f0dae1bf438486f315820ce413d8b348c330524741822507323a6430c4a91967209ec560461986e62b0457f861901d622ee06c8e6a8dbb01e4527423386da0ce436e40d38466034c53488bb152239040a48b8f1c820c445348e83152a3934720831106fa12a43828e7115fe1a342d180a901b23ad254ace4117792a4e5c48b31170e2c8c23984a9129d2a465488423174d2a462118a85977a12a47dd4a699f161b5245dc23301a60dcc0a48e830b62390474c88bb166a2e641a78bab08e602a42d185a50d1a19f476f8f129177034c74182330b62390474c8373029222ec5988b8706863e9245dc8bb1f723ad245dc5150a3a124c74c8373117612a4738894f0d1a168c05480d915d211cc57b48bb86e62cfc582819501b202a4448c5a30d1a16de2ee81f68b632e9c1b98149171e2ce45de8aff175a019c267c0d91e6e39c2069c23d00da01e406983991c82293c07080c7003201e4527806d00f5034e0a4838b01a62bfc06c8618869f2e9406c8af886872e2c06c8af2867b01e451680d9149508ce741833d069e01e451b8b4916a20df4593806700da05241a180a904662d2a266ce4b14d10d3e2118b4c86872d441be8b2700ce169433e86111ed60b4c49a8318867b01e451b80e100da08f45a182b9818e009c0934233819e29a40fcc04b1cb105260a4822d04562cc20a4ce511689034e1c58e83169a0dcc1c48e990152168c34685dd071607dc0ca8b3880f30ae403c80d3067a09141608279052e05240fc8ebd0466)))) (q (q (q (ReplayFast.packedGroup 6 0x1040378005008a03840a5433f8b822d320abc02f061d0116020800500f2291c19f8a5500f23cc451b837d045a22ac5148065145a05bc042833d0152168c346857b00f222ac5148065010a0224527817b1c82055c77a8a4501ca03bc51882d3144e064c0228014867f01e4516816f010a08e4798806f0112133c20e846709be074c061802d02ad054e03c8a3e80830014020807902a62902125c04d0112159c780420d82ce398a020c0051156148428a82a302a601020fdc1af1bb9054e070806b029702242b3807b1c96006c0268efc808305141fc88ab011201e451a8a47145a28a4118816f04f6010452a84a9146e08dc102802d1c7e05260bd8a4e808302140338079047a292c19e83750152169433e85cf008207240c88195040a28da020c23d00f2119c26f838914a611bc5224005800a2b6c0208f3114d2133c56c82d306f6091c56a8acf045a3a0c56e8ac900d205bc06c80a90b4a19f4308831908ce054c26f400582962e240208f31168a00145458b23095201e4520806f03f205220a5c005059201042b2814b12162e9c502857f175507de0cb81ba8297010400282c902963cc40fb81fb041a01bc03d8233815e02cc211420d8bce2d320fdc5670aca012c751805106de202c4098339100907de02084cf048e00140b98f3116fa3a0c2b28fcb07162d3430c82330b461694346867d0b7a17743088b83067e133c30c84670d8a092a0a5cf310dba281436a400582960104002807903ee29020a5c14b00f2291c020800503ed052e0208f311d0600140a581f78aca13d4106414b82e63cc4338807914aa28dc1be84a90e0a39c434685a3067a02a2002c399008208e403c838b099e136c26f84e108ce00145208b8915e6160c5c58343170e01a416983190c1a1a2c30f839b072e109c1a98b8d06562e12002c04104720e641c584db09c2133c7988e8302e600145a48ba5069e2e64116806906ee02a47ac85a0800b05cc020823907320e2c26f846709b613842678f311d06107407086c50bf6098c266822d0d1e00140a58afb15ee033c1698a6106323afc3078ae70d1a064c2db414b845a133c362823909be119c06c80cd1ebe1a74169819303ee178c30a8318800b08b4362817309c202a42d085a30d161a3430f85bd0bba07ec0fb800f000a064c0a583391d520e5c34ecb1b041e29da347c4cf07160194034869d157205fc7ef44cd8d8a3cc40378aeb099a2d2a2fdc041099e1b147988e8304720e641c584db09be119c0b9841d09c201bc12e868f0d9217ec379871715f6033c530471781b2033453b46f381c2392a362c37b1f8517ee11680e102e601bc05485a70cda17ec15982790b623c12347c0e1099e3cc40378aeb16963f04266cb4701b201a416983190c1a1a2c30f839706aa133220ec079146e0cf45258a45045a0dd403482d31d390e665c78ba700820e6436e8f310ace1a3c0b1841c8d1f0384740439980821b747988feb0d8a133c30c868f07311b1611c837306f63baa347c0e100de1a3c57d80cd1c9629da347c0e100de036406786c48c3301a45ce44cf87123d921cccff71e623a0c05485a70cda17ec2d2867d0c22168c34685dd0b7a08e4798806f169a2e0c7c88467090a092e18c8b9c841b034c07082391e6201bc2b282651c960872020c20d159a01041258ad08677022c6ef424b83c62b82106c20d00820b241258b2316ae147428a856509ee122c5c984e51309092e5c7838b0aca108c0608ed4841b010429085150592092c1068b35174e05fc15188bb1575083612580c1016a010416483990de605fc30c8201099e083419d8ae91d2e2bb219dc9031f6a05cc040868f01ae242c19d8717118e2ab40328890918f242c03388918982160238bc891167d1a3e290851505462cac7a488bc8c33148428a82a305923ed430c868f15d22bac5828fe3154d1a3e48181730102035c485833b0d1e019405485a70cda17ec38b84a9164e22ee13d88bc8e2f05cc59f827b0565179e48585c189522ef2125c0410732092c5d582c90aca242c2bfc4c109f22432125c04105920e6412585c10de615fc7da85e708462cfc28e85150aca0e1c27c8b3709261c5a2f3c173010222ec211806701160314100820d0bce076c58d48bb8846022c0628201041a22460ed8b248de70104379870989421b72379c2c90ace058c40145c196c217042bfcfcd099f022c2b28e730401092e02082c907323ed40b980810a3a14542b2824b0c3215fc36a806b0de6021c06e80c7070e13e474c849311221c2426785a30d1a177445d81951ce22cfa45dc1fd095224342748bc091232d445a5871789ce2612379c0410592159c0b186f28e133ee45cd46f38aca086c3ef46d580f2295451b84a9121518665a0890a873301041cc82430c32030c73c46198aca022c1218201040a066410f8023003a01e430c838b018e03742e98a3a8c332d8472c85d380f23b1451a43998732030c06084db00823dea1ccc399163e2e9a2e0c079094228ea2d4c5a7015115fe02082c90dba12842b2855b843621aa1ccc399163e2ce2267c3751d811286025806b1cb10e660208fb5163e019c0b98081169a06544488233975a0dd405480db01b22bb2020c04115c22b3403c8a2b03be034c565414997162e242b3856514da0db40b18355105901060208b93166201e452081df1622) (ReplayFast.packedGroup 6 0x1a46348867e95af0d541a98c4495ab13b4569c5850d0d2b4602c81108ce7011c3394acb811609040634ac9848a0742563c0e701d630d2562c0651fd12b0602e8032957b111c55dc54b0a512ae61bf846b063104b60bb80f50259190e11c82648bf717ec34d86430bc6130425584ff0ae12ade1098ab181be028a557c415013a059a556c23b05812aae1f18d6c954f2a6c3148dd50ae12a9615882c695470f8c7144a9d8876114a54dc3a107c60ed254cc477152b17043294a9187422a42549c43b1d652a461f18ee7076a18b434b4a8b88160f22089c5490ab9043e089801b021d2a162608572950314ac70c8a7b8a2a15ba53bc52308b9181622886050cd129b625884fc94d314742b74a679c32145c22f4a618c5619542288503076529761d0862b0765296e296856e94ab02741b84a53897a15c2527c30107a1293618384629497192c2144a47860237fa522c3a31c4e1902520c2ef0b62188251fc109079d28ee2228443006528de12b8ff8885f0fdc2174a3584ba0b2227cc25d09f128c60cc81fe945b1a0c3344a2b9c4228a63208a278d061552204c3a30811288e1208ee486fb02141be8600940b006c0da45c58312171404849a78bbe299416b8de48b2f165c3074985807e01940668091008a16cc2ca494f8a5a06ea49ac2271de601ec15948fb881e059a47bc03d06322c5c7a948c78096028245dc0b30162136a240c02f01e203cc054847b88f6120429448b988222246297856e9097104c2b742df85c20b7c294482b810608b47354717881a0d9a382c3a308051bf61c380a88de701b40be80c68dab00dc1ac86c99ea61b1679480928d730d641cb469d8036379a349c23d04c51a3e259856e8d0b0604342468d884e0e52345c2cf062d17162cb85c48027004c18c4685849237b22cec0370196167233ec359012519ee213818a8cf314ac2b746758c02399a339c3b1020919c616a80a88cdb119c054466b842a15ba0dec19d037919960278de68cc711bc32fc2cf063119661c480c68caf092415f465185fa12dc705845c8bf317e4284463d8c7a100a2cec0910b3a07f216dc2db05b214a2327c055042a0d940514647809a379a322c5fd085118ee08885a58826058a150c1350b490a6614c851b054118e603788b88c6301fc754462781b6297230fc0d50729187603f8f2a8c3314ac6f8461780b237ea022c16d008918461bb8f9e8ac714ac2b1431980d20c62048c07f01210d060428340862f01a418b431b80d20c6a0e4c0670391047e032811e82430194090411d80ca0472049c07f01250d6e1c8835a83fb020c0fe457d80da15f2306c6850cc5182e34286388bef1a142fb46058d0a195a2d7c67d0b5d18063458f7c802b1a2c00a45ff8d16185a2f8c6010be1176630085d88b7718042dd45fd8ca2193a2fdc6510c8917e6328863a8bcf194431845e38ce619aa2eec6730cc9173e339861c8b9319cc32c45778d2615da2e0c6930cbd16f62ff86268b6f17fc30545b58cda17222d8c68d0c09142633d85088b4f19e428445778cea142200ac5770029169607580651cf9051e0b581468b4701bc78245a18a8e38e22c7c08b1c1115862958560814f021c05340a3810e028a22fc52d08bd074603781d0869302341a4434d811a0d320ecc06f03b1075603781d483a701bc0e941d780de075a102c08b040907fe04581fe8403022c10043cb8a5e0f2a095c06d025504b6036812c8143021c050409f810e027a052c087014904a60368128824f01b4093445d8a5a1172232c52d08c91186296846088c714b423143d18a5e0f421e6c52f07990f2629783c8879f14bc1e7455d8a5615722afc52b0abd05460448150829f02240a7415581120552020c3370081160e0458f108aff05cc2fc412580f204922bdc5471c31156e0378dce899b01e452a441d80f229321fcc07914950e6603c8a46869f01e4522434380f228ea19fc079146d0c8e03c8a40849701e45294147810203a40a3422589760862106c3b10ec507e6025806d1cb1052e25d83668293014c08540a980e20c8a03dc6470bf9010600285210a2a010445585b480830104002823b0b1e0b02020c005008239840a480e100f6022c2d88f1080f7052402080a900f6159c0b188128153001473081f880f7001428a852100820a7c0be85670a3a15940b1807b1c82089424982bb09522c9c5a3847310960ce41b6882a80f72b7c002823b0a2a1484020829f02fa0af403d856702c602e4054833e80f72bfc00281490a2a1484020829f02fa398403d856702c6202a03dc23b01c2031c1b9808506722ce45a68a7b00ce08ac0668eab006a01ea0a4c04102a502a626d825d0d710106002823b05860af405a80bb015e0604054800504760b0c15e80af01760524725800504760b0c15e80af0082098a0a4c00504760b0c15e81810db902a637e8f1080831594069821c800b0014020814b02a5010600280790686001403c824b008208347988b7d059200140a588ab00f228ec5aa8a29145a05d41a78a27025e052403c88ab1452019404281890b9219b42d380a906e6108c527434f8aca3b842ad434382962902125c14b148d083600288ab0a421454151804105920a9a0a5c14b049601ac2b3807b1cb202bc106414b81de1c1c71f404581ce04bc08e40418082001402280791482092c03789a6808b)) (q (ReplayFast.packedGroup 6 0xc45324a2d8a6a28b45a24a298a660fbc51487049cf739ec34b4ecb85fa2d1a764c50707693b1e34085569d7b110475e4a45948a1c12762c66f09d53b0e29d84c30ae12b3656684ed1d83076c23b4ebb9d76277275ec54709113aee26189d89d7313042658a109d6b130426589da9c370e8c2048e1b07653ace081873a9d57379c1984ea981b63e62753c43d03f712940fd4ea5803e06ea751c25d09f93a8671a83ba8d231a442aa430b86163a760d984629d33097456c474582061d1274bc46f0da53a562998ddc9d1f1a042a84e6f848613da6fac2ab058d1e861f487a0971306640dd4b6b899624fa5a8c24309b52cfe1548b789647103c5b5482b82e620aa54cc49515312be62b48af88d831b045c44ae3893e2cfa553c53d154d12061c4848095b713045a8467d819e19f2048c03f01212b6625984fc8dab033c36a461d806e1872567c40b164506860d08e6e829f05ec0a74a55882a2952321c0e10c852b3624a8a9c8caf060432b404580ca011203cc0791be91746040808515b6269456c8083159e3cc456685d115c6147428a8e8e9cc705540178e63018629940bc80049d2702ec03580bf08461b720a8c17b02a13a461c58243018d3a3e23984930e053a2e1c884288b0f3a042c38dd29d0f10f45844e8587ee10da741c19703a13a060818b04961306bc5844e7d8a32386273dc6831df139e61fe84369ce708e40eb45d583e22a7432a85d49ce300b400d81ba9cdf0a140ea4e6b832e0752516ca2d0aa939a62a5829f1ccf14942474ad395a6155a732c527053d395672a8f529cc3013c75c4e5d8486136272dc181083d2dc60ca8b709cb336746d584a91aed394e20583ca9ca31f4c3ce82eb0f5539362a584410911392e213839a918f03744634e438fc21fac17587e28c63033c1bc86309c83112401946d38a661b4c2b8458f833e163a714c049089e0bba713c1af0fd5385613184b504cd135e2078d7289ab135406284d68bef130c2b986970bee183413e850508ed2a6621d8a9d09862a62705c23903a5382602b809e93a70f9c1f583ed13a533f667e85529bff10540b34dfb88220f3a2c4c5890ae137c60da84628b8b03342e24ded875614a26f2c5190a4e0a8a347c40d0d1d377e29183ce9b9f14dc2aa4db795a63be26dac6911df135ce25a856e9a0f04dc0c7c16d031d340601080170a5e04421ccc041073133f62bb867e9983184c74d8df91d3e002c08f4ba18882117a248cba1181d1236248851709190d8e1b1856e990314cc2b84a558976295263ec5fd085531d6258845c8b1b00f47a982ef0b621632612c25d05952ec6036806b1761165e2cb8092982f04bc5fc407580ea39a25fbc549054a15725f8c1bb097215ba5f4c07100d60cca5e0c10307751c86135872091ef0b3c47b4bbd85620a8a5d6ccc7180204d467b4ba9999e04d4680472188762a742a18e528abf2ef45d487210abe1b8c0378d6d03ca371a390cba90abe1c84371806d00de2eb466847218abe0f545d486e300de01c46ae81e51b691b8e038806d00d630ac5f483d51849157e5d4855f17821c4415286e3038e15ec3904bc180da01bc0358d6d181a334409c86ae8abf2ea45de806d00e201bc6d18d9719b635541ea855f0a8e152439081c70dc52ef605f80bb08412ede60d813717c92ec65d58bb117aa01b40358bb3825e2f925d8c06d175601ac5f94bab975604d409d8c6e975731f40988cbc97531aa405f80bb07f610845d580bb017e10840108017022201b40358ba917d204bc5ec4ba980da2ea409d8c74975b07946744bab80da01ac5fb8cc11753008400b8131026a04446404ba7974a35c46ae846b1ae52e965d28db508da36da5d2c46f08e6372a5d1c0711b2d1916322869a9743076c60b46498c92383a5cecbef03c62fc2360c1e503da33f2351c6c10d451b3e0d786ce973732845e981e519292e660f081dd1a452e5625c84649727110424746498c6a19225c7c3a1171a38547074b8d82062a6a5c5c4130791186e303861a9713341c0f08d04970f02cc05884de970b0b5c1a44b83834607425bec2e50a512dc611581c896d7058c47d80ef1c7d2d9e1c282e5069120d63a3810310691b0608186c096c3322c64783d518d90ae603682b896bb0fec71d4b5b8a0a09da5acc43d08a12d5e207843296a317ec28185010ccf199c25542bb8576092426b45fb8bf6100a5a7c1af04ee17b42f785c90bce114c28183b4969b14cc2a84b4b8ada2d260b1816100a6028a5a3c44108b91816260843d0c0a12aa5a2c4bf087e12aa5a1c4bb013a086a5a0c2f5060a00ca0abc01b02ad029e02b80a6967f071c6ab4b3d820209da59cc629166f18d41ed4b358a8e1572599c11b19b52cc62848b2b8bce0eca593c087004e0064044811102c92c96258856e96470fdc1e44af7810e022c12e8af6963715b410d4b0b810e02245854b17887a114a588c4a70aa52c2e20781628d7f18ec35f4b098946114a583c33908051b0e1f88e1e8d4b1a9408186c2960b0e841f383b4960717c4319463b810e009c00c80890c76057a57fc56d02c52bee00c802903692be64a7821c95ef12d410d4af3803200a40dd46c9806e1b22578c23f033e074a576c23915d12bae02b80a2834b06940d3852895d3065c0e94ae781be08240514ae18a7615ca56fc23703fd2b76631803f1951) (ReplayFast.packedGroup 6 0x40c2660c0651d1124d60b7893486d70194660436986d615b41b4504f809e38aa826c25b04aa031a825c65508ad412629b83ed0aa1411e74d83189e573cac27a5045994a306c0988cd8a087087c10e82550409410606080c309b50dbe043808d06dd40fe28c851b01fd40f606e80a2a077110c17c845ca073120c294503783020af281ac54b091d40ce1d48e3ea06311140d8845e834f069c102502f89a60812816c16702c603bc568438d88320e32815c51d08b940a606185df0009409e22290208c63010c31850259a7230b40ee8d6e93170fd44c54bb3852214a25d5cbab17e62ecc5ea407d80fa0d0a811c30706e14086258845ea03f0d0c03e80049e3708dc1004eeb9e36058a6f8cdf1069135fe0628d7e9dcb0ac46ed4ecf80ba117272fc0c11cbd1a4e5c386929aff02cc131467d808619f26afcecf1dd63b92502c02d1409309e6af8c2703c235fa63fce9302c6059c0448e5701de3b6402d800505ae00ca639c34d08860b5c2314bd797ce31fc5eb813518e532fe12e821e97cf2fd45f3813b197d2fd6097813117e930961558c2484830904102501d895207f272bc031005a38fc72b80c3203729940025019853e0a6c0be8126a02f147c2b75015848a074a809c14d02c140468088e3f1f5540460bc8faa9823152c8038528973330445ff8b991a35403e14f900d81f214a2805c0b1015e0af2803c26f201530468038c10a01709c40194d4389be13ea60acc151a8607b46064c1583c6079460a5009848e074a6ecc5331bb11626299858896d72dac4a0500783ce076c60450059bc615241535003983e35ec0f08d56a003104c6e88033020e0f2a7ffc527053523061f788c0982335045cc8c109ffb016c0884ffb881e19e2078c0f101e614a27f8cff11a8207946084c67985a18746334ff984d623127fbc7151feb127c3894ff381de058a473c2af11cd3fc60f181ed181139ee73d8c809fdf103c2b74fed870e0cca6f4cfed07ca0fcc3db49fb87da1eaa1a2c3451bd1269e4ef87d907ce27ea1a2c9a7068a37ca7f6c9bd07da1ea27f5c3331dea379a7f4c40f086d3f9e1578298977b14f45de4fe387460e844f24ef785623bda7f0c54b09152d362608ad5169938361d28e0c9d8b19547624fdd8a923c92776c53d1dda15c27edc5471e493d961d28f649fb3104c1e54e419c220b2a223c4471c813f5e25982fb06cd2ef631a8dd5074a0f6c2ba811517793f5617b83ce9ddb3bb41ed4fd39cf63dda7e7c3f507d21d527e6c62b14a51a462998690944f3b9c513869691270fa41f78892966f2cdc33f4a2b87d228aa712ce250c513f262f083949f8f3d0c3404fc587e60f943d84fc38c6a19fa7b2c54502363d92284c54504d614227b2cf65080918f631e8652828707740a14fc1825e0f6a5a7c4a3169d3efe251826b02060fc45a74eb78982128c2b88eb7162d3bf61f18efc9ec710547b14cd5826233527dec43d09593eee21f8543097e3ee60e384769ecb3d941ed4fb7870a2df4532465980e219627dac03107553da61d28f691c413ece27e8fb181a60cc216fc2df01513ebe76a84569f5b0ba463a4fab82c2058c02981109f5301740da4b3987422ce26eccdd90aa928ae29b8a2a8d0714d43418b449f4f0e2c20d4fa581f204a2324c64908513e8e19b836694a71a545294fa18706177a7cfc4c11ee53e7619c8f9b874a3da46e64a538a7a294a7cbc3a51c1d3e561748f209f270ce45a24f91860a11827c7c1ab05d211927c6c38306913e2e0a281608d87040c3614f89888211827c3c4b117413e1625884648b9f173c3174f81872213042754abb8a5a110455d4a29867228a22fbc53f0bed3dfe135853904f9239e09382988bf70ce42fd46d389821b4a470c0a302cd234647388d1067223827bec0b308353dee06280b304c9292e19c8a4a9ef30b9c0194b258a5a2c927bbc4c119012b6e19c8ada9497292c6e64b0f80ca2c3a7bac519077e3862255c43909553dce56a8ef89d9712dc7654f71896e0c1c22e4f6f87d21b4a2fdc3a50bf53db60ce81b49ed712dc6f04f698c82182c7074f6785ae0d327b2c60b0c81380e70185549ec712cc33c4f5f847213da7aec54b089214a27adc4b1168d38966ea8e248cd319a430684769eb3017402c83ce9be312c46f84f57896213d27aac4b309e913e625a84f89e9f13d470a84fa96572cac32d4e33882a38ca70dc2eb1c353d360ad821c9ddf3bbc2a84f4b82060ed27a4c43d035e114a7a3c4cb0a7615c27a1c2eb14c1294e52984f49e83007c6f34f3d8a16143c2444f099e12196a79dc5c10cfd3cde13585430aed3cce79984fc9e573d0c27e4f298a960a7a793c4390356117a792c3fd1c312df61718b7c9e272e8424684fb1c9a3bfa6f8c031003e37c2788c43f099612aa6f8c2e505ae37c2787c05501413c3612682189e1712f427a4f098bce0eea769ced306913c165a0845c9e0706bc54e4f01897a13da77ec2eb1bf93bd6196805106653bc61d18cfc9ddf1a0431f8dcc944f14cc5134eeb805a00bc10280c514c93b3e06080c31d9d3ba60bc82bc949718fc5254ee595a238fc0b246838cd21a0c5884ee382063b8613582769dbf0bf452a4e37820638da76ec2af16193b6e017801f02213b5e1728a6499fb10fc29a8cfc9dab179c32d4ed385ca0b5c22e41a7834e066422f4ecf840a))) (q (q (ReplayFast.packedGroup 6 0x20da5e2cbc917fa2f1c0f18bc497fb07940f68c549793317462d8bc8973b3fc480146c18d822e745fc4bfb97f633cc0f28bec97f707ac0ef8bee97372e6c5fd8bdb03c232725fdd06303c62f42248c491180e34645fd8491180e34645fe4c07892207a40f581df180d2fee0f18bfaa0d7016c0768110816f02dc05580870116099c10d5069896e41a22d2c0870112169253bc30114ee2b3a834c411060e0dba833c5e70d1238b2527c40b07ee293a832c48b142d418e0f281ed1929418625d8de0a0bf146c2928488a0bb152471c4d1983ca07b40f58d189ccf146c733505b9872113c6224e159c2a13d200cc0ab0032379a05ac0b9016a108a82ac30f066140f625b845ca03f12d433c4ddf88220c1c6ef8a4c90472c24411460586e20db417483370c093ffe17d837094b712e452d4e9d89720c3474e4fbd81be02827b6c52d1ed91b2e57b86ca9f7300a40458019010e2be43654f839fbe122a457c1af115d3db610781b68b2f3e2c20241c3819e070c1aa85969ec303547b049cd939a0fd43d34f5187de0fcc3e3483d820620f279cc56b086d3b9e26984f69dcb152c1514ec58a863ee2747c6f71ce613da6a2c24d0b9d212e297884a94c329847474d258972117a248cd2509223012692cd4503c207746924d459a42079c6a24e9787ee0c3a6a3c5650432407a111c22f0456088c6a34e55851a1bfa702c5371c091a7e209869e8c370b441a0861b05dd38a6025903c9c2f06bc43b4e0da0360b5c002463d874610f41758451067218f2700c05b0791374e6fe83a11c2d36f629c8b109b670e2c5ef4daf896e11926d6c413079d365e2b581609acb14647ff424384860812691cd231a5635ec0ed8d569a47348c0f481df1a81348e69181e31a35358e20883d09ab7356c6b18dad08e636f26adcd971ab611ac6b24d9788de11b46d74a179b2e285a432c1af10c9365e24f84a5094e28526aec04f1ed9285e6ae8a19093a285a6aec4990946287262dc1e118b5338601d8f5297bf092426d4bb7976e050409a8cd880eb2f7c0a0807497bf300409b8bde974b075c0e9828f03452e8e016810a966703c408548918816224203bc16d026a01da566c2d306f60c62543c0371ea528ae0bf812a944f05b4543811c8b6f16dc2cf4853809e06ec0da87f98972117233dc0d90cf508fe3fc81c710a5067e0cf823f03a11cc6741804f0162379a396c04d02211cae1c082dd01511c960f58bd08e470b5c7c6470b86f210a2380c4b504311bfe07681288def091c0eb46eb82fa04aa372c62b1d011b8e1ba83968d9b0fa4513442f881610ba358c535099615c2350c4c11d8a2c5a34bcddb1ee60ac434b469f9ba20f222e7c43d0b92178c7de84528b53130477282c9049a3dca1adc3e306b6173c6fe455f87ca2b32249c47308da3662189c6550c56115c13a83b885bf0d4c71441a1834202a416f8031051e07520e2c37707aa1a2a0e1c37b05a60c5a0a7c0f5029d01d609a8cc680c30c4c0308075038a157c0e183e11b9e19fc6ea854f00e201bc03682ab1dce162415884bd05461494249870088e30c0425c8b468627018403a81c50abe070c2a780bf0176108415583e11b9e19fc6ea853700e201bc0368ee70b120ac425e82a304d22e94189404581a2011401c8e5487af16447a9431380e201bc0368d5d19a211c41eb857683870f846e7867f1baa02fc05d842103860f8405f80bb0842373c33f8dd500e201bc0368ee70b12365c6aa82b1097a0c4c14c848d0dd5070e03781c31dcd157e0e2807507c21c44716867f1baa1b342c484bd09f21c947bb8722838b157c385407580ea1bda0e1c1c31aa901d605f80bb084201d405f80bb08421b8c2af86ff00da1adc1f58ce5026a344a03ac53d0dfe0fa40378d6d00da33940388db307ae071437185a9026a03440b686b107d214f4348823100e916a637f83e90a7a38020c2c55f0e29045e0888bb080eb155434485fd0cfe18d4340863f074a28ac6e6842907b602041ba8b0e80c31a8405f80bb08421bfc03a854f0a62018408b869f0d5e155434885890d1208d42fe842b085206140c383790b5216ac7a886151f061534233831b05562e8a08bc54f0a621aa46e986910b1219fc11a86350e56152c3728e0d022d1b9603687310dc91cae3488589046a153c298854d04f2045c39584cb0e59045e6e9867f0c6a0e9451583db022e3ce2350c0750d421bfa398c2ab16651c9e15886908d430fa41fa86ae8af30e841ec4315897a1622189c4731d2d0716348827b166e373a0e1c06d04f6336a03bc0d1031215e47a940758abe02fc05d807700ea108482a407580ee1adc036806b00ea2f940f28cdc80eb1c9c35080bf017601c403580610236045c08c86ef0a961cc421081c3038a307403a8d9680ef338405f80bb00de01ac03b86b70842303409a8d0280ef02fc05e80bb00e20aac2a587310842137c5d2407586260c5403b8074a0b309e41554ce1855602fc05d807100de01b42a5873108423344670846f19d1415e1808c74a0ab01bc6aa4c178262305a7decfbd035607d410c4acd9c5a297434046998a9640d429282a28d2f0934162460d88761a5434b86990caa18342c28acca0a712e46ef8462a0a312c4818c301168d2a6629d8a989cf3103473c4fd788223f5a185c4bb0615293625b8a4c812303340484e898972) (ReplayFast.packedGroup 6 0x4841c18a2b18a630dc198806b01c233cc7ef8a71047630ec61e8c4308e605bc8238cbc94570e0c090823d19e60cc21cec615188a41c40908a5914ae0e74623837715ea071434684e718660d446298c4f16ce049c5158c41176709c407c8bb2873b109c8388c5109d20e72817d0711892186c1ba8394a03b0e24090823d0d7e33ca563c121057f0b0c15f4a2781a205047a9422f845e40721b5c36b062d080e0908221045233cc61f4121840630ec82d8121188e40bc1018c3b1896313c0c08c4302fe30cc13d8c3702f62b1c8388427026e289a1cec627073941ce09b8c4c8cc7198c61d507181b230da82dcbc30cc707946284121824230cc0bf8c4e8243312c1bb82031876019c0b48121189a30dc06c8c4f030205ec6218c35158e08c413d80811d3e330474d813517860cac62886631889048661b8c4b02d204dc0908e8d0b8e19ea090c137040630ec090905b04f6310a837c56d09f941b606b8c36a0b7060462746d796d2310a150c2a11785080e1018c33015e030436b8bc31bce00745b781d08daf080c61980c11882365c1468e828407416c36b8bc30542080a82dc0af0182074400e81971bce365c5e146d78dae02bc0e6811518a2095c61f81e90cca30e236bc0af01821b5c0e9420398a22f0c06081eb18723104741828d1866080c61b4d979b2e30e2150c135186d080e5e180d10182080c629906d03d630e47418aed20b609e42338c47189e05ec61a82a10b7237e430a85911ea6001c3088c4aa0db2f0c831c1ed187d080e5e180d1040630d40bd8c4ea0b703042428ae884072f0c101819720b5080e1018bc3167e03ac0408169018218e2101cbc3045e08a461e8c3f0406416e0f58c38995b031c122823b1876078c61f460f871202a22d8c383189d095e070823903a6379c6198c51003e00d4027805120b631146288c4b01c2095c1948c4706ee0b3c656860f0b620bbc1a8834d0c35095e6258c3718a23134196848518a60de4271825686830dd41688340a0ab13a437142df85a20b7a817c3291899403606280c10846313a754c4e71d513b7662880b3015e02c40558d97178633cc725c1e9187d365e0f58c5081ef03dc80646578586195a68cc0e1187e31440f181e91876341e6208afd187133ce03580e1018d053e47d814e997b020c1168e9e95830b6c5604caf98820a346194cad86322ae4233846f18a630ec36b900898d7036c31186e309d2314262ec46f18a12fce1bc8c5296f7038461f81e918a12dbe1468c4096d30a1c6204b4b83c6314259fc3791895189e1a883468bd3094c62845e595e230f2129c5e509ce036c11482528bcb0ddc2f285e91d3616f455c8627059a0b4c1a88c491f1a313a58cc37718952c4e62881df01a630e257cc4b316952b5e2138cf893970fcc1fa89ca952f07b40f38d3894ff34245f98139197929e609c813f028231aa531cb1916260d645314a6b8e6a040c3f14a5f882a0d9a35ccad71959186e30d8caf06ae312a30dc35906a63122288c3530c35095e06c8427073618942da8d06812314ac12e82af15de297c288852f04ba095c13c8cf30e5a0974295825704f20aa454b8a7914d6297c679851109c22dd40488af915650246048859f0b7a166c2da80cd0a560aa40b6812f0cf62cfc194832b16de2db41bb86b894f3097412b827914be29fa12bca5f04ba301c53c8b6904ba297c12f8257096a317400e804b03a6087481784f496d3013c58ac52d03ed29e653c851104ba2be679f8b7b0a560aba090c16d07aa048257ac3771c9529e653c852b04ba0abc52f85110a16144c297825d053e33cc5358ab3130a1cb454b4a7994be142c289825d14f20a7c53fc4a119e529e6295825d055d297e52f852b04ba0abc0f58b7e94e7017418746c981961b22537c3530dc612a4310c621162a0d0252fc25704ba29bc06880cb15ca3afc52f4a6f94e6144412e8a7f14ea29e457a905514dd29e61038af90ad614b4295852f04ba12d402e830f06da2da4296805d0a5e081c57c830f06a2144412e8d970d9237cc53c4a7394e629fe12e820f14eb14ac76e4a7384ba346401e82e90a2215ac25a84e106e2418c53a8a63040e365c57c8f530b2616f453c8a7f07161b8c1a48a728dc70d4c3714a7f94fe0de47c6839706a629ca831c51104ba14ac76e90558c3a365e297813b15a2400a68cc52b16d30abc57745118a5609741578d970a2203b468c852d1ce22c34016825704ba0af45b45013826a2bba6cbc51101da14b47388b0d1a3200b412b8b6917ff06045bd4b698a16144c14e81d103ba2cb2288c021004e00b42b5850b0a2614ac288825f04ae09741578bff1b2e03fc5599055018e404c0bc829d16d2074439b827b165941565ff8d1904ba14ac157852d1ce22c345ba80d520a9365e295825d055e14b47388b0d200603d4296852f1b2e06bc41a4bff9a3209742958bfea0ab346401d837300e600bc00d852d0a5e12d427090631ea6164c2de839706a24152831c38909e92cfe2958b3ea00714ac1578a969f3303541cd8b651ea5346600d825f04ba3172679c52b055228f262ecde7180d316e2f0839698ab0ddc1168f98980f14ac1578a3c95f300c400f8af897ff0abc577813b152d2b16562836b00220c5a5e4cbc91a56355c5fec1dd183d2f265e481e503be2ffa5e4cd1b03d630225e3c7490206)) (q (ReplayFast.packedGroup 6 0x53c0058c530d7e01ac0908253048e08820a7c14f08ce07f4623800b18a6314435f806b0002296452b80b101c230fc6258377032a30ec24181e9187231040278e83032e0a140198a7115820b341718c450632312474d8c6a832b314405980b10d7e06520a7cc510d7e053c61d822b016202cc0ca422b829e002c62986bf00d60484129822b187d094e5a58c3a846f002c62986bf00d60484115c23d04433a34063420380a2379a0a7c00b18a6091c8048ae9003a30e45bd8de68017314435f806b0002053c233846d08d630ec6238af1187a312c838837909c6002c61c804f032e00cc16682d505ba31145378c4880172dec628814f08ce11ac6238c4b08da30ec5788c3d0d7e30dc090832706523114626842700160e047ef8e4a829f312c0a78c4d03fa311c6288253187e138c838832b188a020c74d8c4f0c4628ac110414f84561c0c0fe8c4718a2138c838837f00d21afc61b8af50c4616f474d831906360b4c1ea8c49189e30cc0a78383040616aa115c1fd188e31441298c3f01c2138c838837f097a1afc61b8121091a3f7c1158c450656313457a86231d360c6416985b1189108ae0fe8c47097a123462886bf0242094c61f80e11fbe138c83880831d36313c311838304431b8c62441fd873a314435f806b000207f461f81e303d230ec61c804f032e00cc16a82e110a507f635f812101c23f7c5898c3a83b30e1411e8cf2839300042f2414f986e04840b58c4f186a0e0c0a7841a81070ddc32f406798a2004c8314027826a32ba009ce73186e312c001cc4104f20a341438c330006310a000c02f046e311c000837303f9000607a8067186619b40008c3b004e310c009823b0bd1004e0008c3b0026310413c8027188604845a582be802708dc6238001002630ea013c237188e019c6198001187609ec009c02718a6020c62e8067186608840328e9f1d9a3a6c0008c3b046e004c6234027800230ec11b8c4700ce30cc032822108e60724627802f010a37cc6244001989e00040628121084500066258067186600040138c5304560a82013c027186a03f407d802d14b2295c5b34001989603d40138c3501fa03ec0338c33044203940168a5914ae00045e18c3702da08ac6298a710106076413c8cc0845708dc6238067005a314412b8253187d00060338c33189603d411080e5005a000431c8175188600b449a4001989e00bc0908085000231247a983830692164c20d83510b7a3f42041c02d0106090c61e40278b7230ec2f4822b18a616e461d8067186605c40408237188e08840728027024208f407a861119e62f0c61b8c4b026a0ddc6208cc1189e09e413d8657188518461158e8d18a508ae11b8c47045618442dc8c3b00ce30cc11d8c4304f603d430a461181ea08dc6238611045708ac61f461180ce30cc2dc8c3b0c2a310413d8c430c222b1a30ac237188e0dfc0338c3302e2088404080650b5618547798e4f0b7230ec23980128c2308dc623837f0b7230ec2398067186605c40408065044209e407a81c99de616ac72786150027004c0e445b9805a16e4308906d1c1630fa308c5b9167e00b436b82450472310c61f8b6f0c211b5e2dc86d6967f08dc6238021004e04841b9837f18a6313c1238233018d24d65b481d08c23019c619808100ca24d461b45b980ce08dc0a285b902422c7c62745b9a07e417c244852301fd0f5e07d80fd090d08de0338c33046e16e461d8c4104f6310c1eb8bc304f204843088b3f057f0afc61f4b3f87ae07845e146118476078461f45b987ae2f0c11b8279005a168c2dc43d7846e09e40338c33005a0f5c621827b187640340e843d787ae00840138121064234646568c5087af00bc1ce80a8846f08dc1cec387189d08de1ce8bc307ae30ec11b85b98c2230fa11bc02d046e08e459f43d7a0b60e761eb85b90b7a0c9c1948c37189631146268427205e0e7461f8237203a2fca1ebc06718660f5c336c16d186d0f5e0338c3301ca0474150832920e630da11bc06718660194110802f07ae08e411d82371876310c61e8175010619b407a8e9e87af019c619822101ca00840138121018e33cc0648bc3186e04d40b6811d198237e400083d6967f2cfc629848503a519b6766866d16e12dbe13c81d48bd32d2c61f406780ce17a461f823918762c4c82d45e98c42019c058869c845717a46254205840a30ea033c067188608ac61d8b4b187e3d14620406780ce3a341158c3b004e08160ca8c5083fb0dec5328c48832b04840f181e5187e33cc5e1406780ce03d68388c4a80cf314c07a8c3502e608ac61d8067044200bc0168205187a06545b781fd095231246f98c4e96df02041108eaf167e3cd2115cb6f0455121e23f84870a511b5e01681d2845700b40e842218456088401681d10456341c62982350dad341e6838e8d8716313a683c22b04420084013802d0242031c1028c3d045a310c76e8d0696cf074c538c47d207108ae61d822b187a088401682048c432f0c308c1ed18a11796090812680170de4624861b205e12a41688620800705d40329071026a000c003858b031a39b42d9811d001600445388c53099e311c1bb8611197a119c2f24007a0e23d4a001c17500ca41c40008007000600ec08e8c390b723a34576861508ce1844623848518a629c61bc82351d3d28ae6228c47059e0ddc034808d20e2) (q (ReplayFast.packedGroup 6 0x1ad46de867f1baa14e4037806d0e36124c66c8d5304f615d238dc40b086d1c5635b86af80da01ac0a746ad9d2602b400b88fb09ae1c52249c4930d5e0f9435647158d1e028a389c06b00e20cc45f48025002e2b645368e968e23335464f470f97f633ec5fc81dd1a091b6625c884a851f0274147456389723fea249c3f307da1c6a1e2c3c51ff906160dd8b98807700ec62e80bd015a01bc0358267173900ee24987130ac6061400b8023037641447ad870f00761c422b1cc5d00de01ac5e4449388ce06142a78ff718ba158c038806f0925158e0c2806d18ba01bc38a82b10532158c36c4715897a1c546ed81848e2b119c7fa81848ac731740378ae2830b1c5462e85630309317603082af14b301ac1fe8a5898a70bf481e4c5181fa0582627ce190a2e1182626c41307a1291e28b851907f6291a17cc443115a0be42314895888a065c22f4893912622741f28894989715a427a4c4989c613a46c44c47856e0b1a562c40b075526166748d1718d2261465b436b9a2e109c6e2400d958a00341b54b0f81022c3a622c49f12a1310e19c8e1a935326cc25189a88bc30dd41aa83950bc2024a620c3f708160f42574cdd1079d081611b82048e630f546be43d7863e0f5c01940ff8a4603fa06ec04f1bce02c457480dd032e1cc423e88528e63310c398804f1bce02c46208ae89887013c6f380b115d203740cb847f10a531060cb8e4d03750b5e16b82fd069107de1bc84e70735037679880d31cc2013c0fb845b1bce037410d4c3f81da1c1c09341f7809e07da150c62b054130f602a81ba93f70f944fd4c3b81b6415261cc08b1d2130de028830e892736ac2498d56986b095c3a64c3386f23aa2272cdc309ca36025f9c8ab02bd0db620684fd06da037c5f94b7b89722dec7448b40981b0bac78482dc97eb146c292848a97e70db4704836697ab0e145c24bcb8752042a5e1c39109e114d629a849f0aa52ede09b8bca96f7117451d81b308c92dde7448f0494b301c4199483d8392091452c474f907a1d3a07fc0ff088d2dbe261838095c337545704b699906305c66141958a4a06524c5c52504e23c12118c3f3131508b6118822d1a7d090e1578194834b149428d85210a4e0694798824309151b266dc8dbf18ca30ac1aa86c881f703ec0aa43d98a6e0e942a88fc307b129fe0b58a7e95eb036457a4b678a7a15c2345c3f71fd10d061a9834083b30ddc345408d811a07625adc4111fa901f673a807c9697021c5bb471789661c5a543c0cb150d1c0612e8700967f12d465f4b378a2a147426a848f071226945ef8004963301ac8274b1384e2403a57cc13317e92b561378f5c958f06dc0dd819916352b0602c8e2a94ff03340c54a7b841e001a530c06502ea3bca52cc5191cc9295e25884d106423c4a515c109020e111a50ec4b705fa0d9a50dc2eb07de29824f6c39f0a463eb41d949d388763bf424a8ed505b9273625a884a93832d7428c8e38936f074c576844508bd24d61308a6c91ef066412142478a8e3af45c98ba1048e3a0a04ac09501c519c619a867106650f6e28183da8f9b07340d4460d892a130c3068ec28f772cdc2a847ad95aa154a3d1c40502023e2a3d0c40b1d091e562208a4c8e070f8418a46d787c21622368ce0d0add1a6e34d8a1d0996287a34dc4c10986286a336c2fd18e919a620883c88cc7046c140465f893a3eea0cac29d053e09140ca465999fe333409a8c088caf17c413b463986ee0e5a2dbc04305da16dc04946218026122a30ac109078a3de2308c3f7022117a60c08b1e89e713cc2b745e58a4a09c41378b4118e916e617e8dae8b6329941b445ad827a19ec2d686728907058c029816082cb016402a816488e7014c0504453a03614a220dc4b515f10e7629e85711dda2a9c34d812f18f90e061c884ea85cb0b941a6437f8caa17ac5ad845286370c6c1bf8d1f03ca300a1bfc1eb03be303218dcd3b185e07746b842e3896a3a8a16ec2eb08a10afe2208f90854314041da428f8976087a143c4b509f9095e081883a846f274c11b83f307ea26da129cf51139908de4e989ed13a60fc44e0422b89c6139c6c54205840a1f343d683e30f750886822822118de04fc5f24221827204cc5ea4205840a3f143d1420587de1e820fec78f0f2a0fbc3cf41c98a32149c14e41a39e2210fc33440f580de03d20a7cbb714fd048617d8d62819312e423140678a1629ea01dc2e90abd009e06984fc8027149428b829a8017043c5d5400781be01540518de11d61000e11c819715da09940db8fa91eb500060018001016602c4055820518962c64623800b17860de4629848500cd000e001802718762da40058bc30da2365a001c00b1786198c0098c3f0006310c0058bc31dfe30e401d8001039230cc61b8135189605d40648063033e30f465e818d000d000e0138c3b18960004005800301c503d60cb8ac08007002c0018bc2804f002c82d40018002004e0058620800330fc0008c508007000c61b400180162f0c00084670026000435f812108da11bc6298c47047a1962000c00b1786000403781e51875000635f800b178600040908a5914ae07940f5814f187630e46208fdf1dfe065c1478373050a03d45608c450642311c47b8027186d004e0098c3a832b068c0e9414f80162f0c0f281eb18762bb461c400b829e002c11b8c3e8017) (ReplayFast.packedGroup 6 0xa5618f8c1081d7153c56080eb08fe134c25e82af0a5e1afc14a82b108fa120c0e68293057a14841448bf91de9148626886bf029e29c472f81530942034c78b448388fa1afc56080eb0a9e11fc26884d3052a0ac425e82af206a39a4291817d0de6049c0768bf906660f2c070906e88fb1afc560854b01d6153c23f84d109a60a54157831f099e402c3798483053d0a5635f80eb08fe188426781cd097a0a5414486d71de90a56560854b01d6153c23f84d10c420abc267847d097a0a5414e85210dae14bc35f832d1dea0bcc35742958a5e0a5453885671c1a054c61f83ce8c43153c07582af0a961afc14d8e67063e120e51f880288ff2b0423f80c501663d3a23fc54f15820abc2a584830562188423f848916f60f84348447f8a9e1afc56084fb01d60abc3108293039a073c78e852f063e11fc2438c1114ba0c0c35f8cf30bee2d2c19a81b70782017a310c54b17ea0a7c0be8f2309f5120e2a780eb055e152c35f848320be122414e88ab1006104c35b816089072b042a782af0c423c7407586bf039a0c7c23f854b0a9e0abc2418802982314bc14486ae97db0c0c19a804d07a1120e2978413147e14a414e82891156120a310c54b0c4129760578e1491cf037419842e594ba1a520a7c7df09f503ee268832101f60b9424440fb89a23912075cac111ce304407d854f0d7e317410283ff17da0a541428cd9084202bc0bd8cef010203ac6cf8feb050a342406c82931b1a0a5466c817504f20c7c26786a31b4e0de411a8cc1029e04bc0268ca497db03ec2a78c111cb6152c5f64c5d982203ec2a78e5b084205fc7f34c39866a12842d84c1181f6153c1028bf187fe0abc6d14b7b88fe11f41998ef5135a13ea473c0c5016613447a747df9f9629c4377c56909f911ee2b3831f08f603e45624299899e3b9207dcbf1097a0a6426780fb0dae0ccc77a82331bcd03ee5608bf10532134435f8b570dde0a5414987df0ada13f407d818316f51f7e289852115822d5c27982870fbd1bbe5f8829908fa133c2a782af097a152c21985670ad614a43778c1105391bbe03080f9015e0eac00f82d91d550a662a782af15822fc42698c3904e21bbc81b829902fe239a377c43515822fc426884d3187210cc20685df0ada13f45ab8e67064a0ca4087854f055e12945e48829106a3afc3778ca29873153c1578ac117e2134c26884bd0a961afc14d829f0de608cc608c2b117f710d45fcc3e11bb12fc656084f50ada12d427d84331afe397c2114bed855e0a740bf842297d3086461e821a9763024472f4b7b8bee1f7a229c54b052a0a5c23f845296ef38041e54b418a66380a366c6cf079d0456716867f0c6a375429986cd16ce0ac425e8bf5091a0c44772811507bd2cae71b8a0695831294560415581de0552592c38b047a031a51fc4130a4e1a8c1818a3e96472c8c4f583ed0f952c8e1fa83e90f712c0e08386ce95d3152c11d823d0c412b2e0e690349583129c4a54017820e005a54bcb132031296615b80c6947715b41e44a37985a409454b85a31b0d28ae0808dac943717cc7bf498b85960b1c556818116ad1c8604e841502c502b626080ac8e370e9405e471580ea1c4c67b813919751c4e03a8bec8ddf1bbc1aa835318bd1bbe6c8835918c11bb615582ca8dd3086410e80df04cd04b609681608dbf05e40b04017802e2ba236dc01718710f5e00b83d681ff005c07f46cf802e2b02363c01716f51af600b8b768d77005c4c546b7802e28aa30ac0170c29179600b85e4888f005c22346b5802e384a357c01718211ab600b8a3a8d3f005c34f46a9802e4132353c01720011a8e00b90068d0b005c7204669802e2d02330c017159517de00b8a368aeb005c3424451802e384217bc0171bdd031e00b80c68067005c0194289802e37420c2ce490cc1045e14486ea821b140c16e40f7897619e205fc2eb143613fc2808b2b08a101c61f98070817b06bc24c87208177027c00f8df2815b16146a284ec805b00b47da40719e863b1a037c2f70cd101b60e68fe080d703b4093406181ee049a00bc06114b2005a01dcb031dc1005e00b8060804b0fa470240239a6e30ac0ee8d6c8043071c24e85f6802f00ec05682e3015a005c01180250ada00840da80bf1f0e3caa010c02508162fa4216840f002e008c0dc8021021a1a8c3678c90804b02b4037806b002e008c01282ab036a2f22012ce9300e201ac0128021002e008c0da806d02162fa419883f70d462c943678e97151a1a3a036c03b00de01b401080170f42044435685130a161aa415182c30e2502b608b80bb00de01ac0118017036a02f405682650921045e20786bc8177045c01d81851d2601bc036806b0aea02ec2b785130a160a8c1618490817702ec353821316461af2353c57500de01ac24845759d26005c011894f17e1061608b8e9300de01ac00b80230d521abc2ba856f09721a9c0c24575881e15d2357c0bd015a01bc0358017004609940da8b988d5301bc03685130a160a7a353c06f00d608445e44117822e1bbc35d86a90dd21bb42538e9300da01ac36382ab0d4e2ec40a78d0107c20fdc83085570dbe3f1c36d46a9881e3a4c296856f09721b1a2bac06b00da008400b810b17561aa2249cc9517a607746434117a0b2124c1fb85750042005c08b45758d6e1ad4253803b154a36d2249c7150d5e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12c4232830101c610645f884b108ca0c0449a83ff02d33cac27a83891fd5045600380a50962153c0dc830120ae40ec7c285230a3a145c222816904020f341f0833f022a0abc00982b11e16376208ac1b9014a0c0482b85230962153c003903b1f0a147428b816904020f341f08115053a28d4502812701863caa0b4c6bf0bca14b40b482428373001c2a780a5096206e405983ff1fd60c7414f433f83a640247af433d963219a4198431589621afc23290270cd106e6052800705fd05a635f85e5096206e40b482c314d90bfe2588f2a84b308e410c418381620282020c04116e5045617189350d7e1794258852d08ba3e14291851d0a2e11140c18d5d04b20ad437984f507120cc2003c0a520a2153c08a82ff09622d1c17a830514ae3e1c82886bf0bca14b449a80bb056e406c1648a35000e06d45028ad1112a2fcc7724115814a41442a7811505ff0abc1ff82050832368a08ac0a50962295c828854f0d7e179449a80bb056e0b8c1028a5709622d1c17a901b15760c147c381b5112a41447168681101a18ac08a89ed10610b661cc8a6c857b152c26981cf09150ae619380dd17250a7e30784f4840303b40858059050906e635f81b918ea01743518201054506e6258852503710a7615882c31e0237620c1c52503050a1635f846508be0a0e18686ac84b30a6c0e98259058908062588895201213e40da41b9888a0a8c8048aed09ed060e28b8169853e0a7444a9014814f029c714833482ab1f141f787a4829f0bcc35340fb8d7e12d42fb84fc814b0294252849f128d03ae018801f0371038e24f8252814b03ac56080e3014a043c5ab8fe907c203ec057817b083611fa07dcac101c60294075810f16ae108c35f80b3070e0bdc14180ef083503ae3d080e381d62b0417180a501c612cc799820109ea134427e826101761c1c07d82b7036e153c0a740fb896613d426884fd04c202ec15b816905c60d44270841101f60dc41b38dd702b2212c4d2832307f20d3c19f85d1067a01a462a40fb882214bc36840e3814a038c383854f02aa0ffc07d8157066905560758ac105c6038c15b80c3015e152c05286bf0a5e055420986b702120b2405181630bbe0014279848b091201b41eb4155814a038c56080eb02aa0b8c0db8ac101d610640528707056e030c18a81831caa0c6a141cffd0e5a0cc2071c0eb158202942a780e3021e0ffc07d801b01de055c19a84a11bce2bfc13084fc81f73ff4396833481c7106456080eb05c6152c35f80fb08a213ec27e84bd0aca14bc0db854b01d6029435f82c905960ac414182b901c61adc08482890a51038e15e8dd881771afc2288ee7018d029656080e3096603ac35f82e31e6613f427a826109a2031c052840d086605ec1a28161096602ec1b640a581d62b0407184b31e6613f413086bf09ea1344063854f014a0b8c0db82b7029f152c35f83ff1fd60c7c2678c3905fe1a8c15c82a3024600ca071cac101d60a140a780e305c60b6419a414f850a038c56080eb05c6053c21682d906620c84211817b02c206fa16cc4a105b1053e56080eb029e0a160718ac101d602942a783ff050a0cd218ac6bf188e1a12142c4a10a9e081417181bf0906059a071cac101d6038c171828504662bac16cc8fb037d0a1656080eb01c6053e1718b57037d038e0718ac101d60b8c0a7841f015e05ec5758314829f038c56080eb05c61afc05980c315d60bdc2b68167037d038e560854b014a03ac07d8f6702ae0b8c2a7820507fe053c18f8327061e0eac02b828501c60b64455831582be06fa071c6bf056e0ad422880e3018d0b662a780a5040a152c151831517e90a1620e84cf1896114c243828504421b220a7c1570a961afc1998ef51fd630dc22380af04c20b6481a8489024e053c14987de867702bc7be414f8d320b14142814e8573112419d40a5814a1e8420c41bf894a1faa07fc54b05360a740e78123057102960758ac10a961afc17181b701fe029415b83bd024203ec0df845109fa15b41e58bed0a4e1f3414443bd814a03fc0758ac105c606dc297854b077e0ef456080eb014a0f8415b82b10a961afc07d845109f612f46ec43bf856e14bc35f82f306060efc19586af1e3e29940df84511a8d029607f80eb15820b8c0db842f0a96029409080fb0bbe001420283d1189a15b427a84bd0b120af615e83f507d21d02202c6bf05e60c0c3518c1106770734036833b0351029607f852f1582152c23e80a5077b3f5c6fd8f550a3e149c7db40a581fe2b0423e8521077a0e7c560847d07c203ac17180a51f16129471686810c7e101445340a581d62b0417183e1036e0c54171854b0d7e13ec036848904c20a2419480a500bd14861f08ac109060f3a23ec52f0a961afc1798303077e1a8c2948f1f1c1903fe56080eb0a961afc29180ff056e188417d852101f611f41e546218d7e37ec1e780fb08fb15b423e452195820f8407580ff056e152c35f82fb01f6114418a84fa81ff148c56080ff079a0f3c1f084838ada11fe18a84f481ff14942918ac101d6152c35f830305f6111c07d80ff16f60f2c151856d024611f622884fc81ff2b04181854b05f603ec1f08ac101d61afc22382e901fe048c35a40ff958203ac35f84470a4a148c1718ee501fe053c228814d087238b434086550fd6389c22a407d873201f215ec4a510a1) (ReplayFast.packedGroup 6 0x114c6f880df0016367463183550e7918866d084b109fa10945c0852d0c42083c363868f15ba318c01780cf0bc20d346ce468d802e010430a854f055a3694310868d20a20ffa346c54f055a39ac571881e802f18542a782ad0082005c435852d1702135a342c109020e1ab200bc86b0a9e185431d8041002e0ab407f4017882606fc36383011d1206cc00b46219f0e409c0ea8da51f0a34ac6ab832b17f9173e78085ce8c2b14e448380410c2a15422e8c5d112d1185634086551e9118363c68e3712e917de25f83808ba3161c4af4487890e259211cc23915d102fe1f780be83ef036c0fb43d987d20f620d2c51303490f0e29d860c868b03641a2430d87860c32036c44900d916c62b38c7e8b130e9c5ad45838aca087610f85830439157e2b3804b009a059a2aac3c10c2914861ba8a6e8347132c0d144d3845230ca24fc4111ffd118611c89b687cb12dc1b8434586ee1a3218ac49f1fa504b637f812c855312dc22f409b81360f941f9877481371dcc1f6891a80b7026c02d8370850f3be4056868680bf026402f42858262339a088c3e1086e081207fc3ff1b4902964de811b0f51010602084d30aaa3a2425c80a5062a0a1425382870a7203fc230810307e60ef47c78110850b1afc180841320760a1400b80328223129c14380ff08c214e41f98ea0814b0104001855509a611c42a780a509720c540888345168e0ba425382a90a4224922aac041094e21f2088c68b05560442052c4d30082155443584b9014a29dc5a382e9094e25942af896c8aab000c269804110d612e40528471168e129c4b282a916460ba4290ce350765139662484e489f7103c7f988fa89e715b42b2852901e23142269c041158113462608b66890f161c4b64111881e3b2c165848717420afc55b88fb02c603bc0884487a05a0164241c20f156111fe09486ff0752394a23dc6eb058d0c56020831488c3127c3eb43d793f626fc1f987b8850f000c14343b39fc60eca154c5370a7223a2143c49f11f10106020847f053a11ea0dfc3011f090106020847f037e3b7c1eb4041837e0b8c230854f000606fc17182a908fe1afc23d852d0d8e295c744801b005e0d24143825f0b46010426b8de7040a0ffc60d81e51aa50f5e17183d6850f0a1c0df447f837e11f6171880288f70f5c17181be88c3127c48444538b720bf43368ad91d62110c2d8429d89621afc209905706020a14291829d0d59107e1d18b06883b3fa41f0854f05561c9c1634405934a0cc20aac9cb02a906fe0df849f10f106fe0df9051080906fe0df841d0006153c155898b10d5107620284b109ea12f44498588880b129443b42c1816202bc05982c10d690f5e2528906877f24ac1f68778837f06fc8288f5b05d21f8c2af87e4876f12f46404399897622e21b6c0ed1e7d074e57881d281ff127c4ed405980aa01640b340a5894e127c4c1400782060fcc1de4003800e1e8400184a7093e02944ed8533093e129c59587d6814b02941cc85650972129c0018899000603fc0d5836d0a660ef4081875e81ff000c052836d088214b435f8f89057e0ba417a80ff0d5e040c1cf9067076d0e6605284410006129c492853308ba0ba41b680ff02060e6207fc55f01fd0ef62aa86810c5617ac764827687331554340862b08ba0ba41dd434f8d4606d40e684410a9614b45c9848b06420d3a1b6c3e507e603fa186c0f31ff90b6623084650a4628ea07dc4b90d79001e001800701f509c60608259815e09920e9c25903a503ee2538c44800f000c052854b0882001c180846105b20294001800720621594220830108c2152c296833106420c7c186848b069e149c13880fa861b0294003830106620c7c2208461206215b42b280030d7e0734608805500b2059c18a40ff894e1ee2003c003014a0c3418280ff1bce0c9c00340ff814a14b400184410d7e0c3418282f50d460d142a783ff083a0ccc19080ff0a96122c1a7c54b20822f7c0308ee481ff0294296830d060a1afc22082f500060d142a783ff083a1abc13c81cd0066039407c80fe868b129c4e84315894e2052186c0a5000611042a5854f08c20ffc19a82d9809e379c06e88bb09150ade473846081ff10646898ce51da230aa07dc52d0d7e11742b2856d0d9902ee0e784da800f22ec7264003814a12c400186bf0d8e13f412f84f5005e001c38180e2800f0294258800709fa000c12f82e30d7e1b1c27a84bd0bca153c52b80fb055e03fc158818117f5000e05284b1000e13d479984fd0d7e179400182631afe03845c384b11d962d1c2a58f87060a0bd450281b51be2225416c8b9315760c94562843680070294258800709ea24d400182ff071202ec6f382b706620bd418642b7814a12c400384f500060bfc1c58389086a02ec1f08b570d7e29dc50286ad18ea0ba415b430d814a001c25884f5126a000c17f838b16ae29dc23282e901c60f8415bce2d0d02127c3158bc70776225a05dc4b109fa006c1828fb10629000e49a84b109ea13f435f85e50a5a2d1c2a58f8714ae02ec17a82b72036000c5c98ee508f615ba142c01b061a0a1481d852d0d7e1174291851d0a2e1b3214ec1071b59090e3958fea837302cc33841158d7e19a4356845c800f0294258852d0d7e045400381b90602415c81d85230a3a145c5818dac840322b4071c29f1fd5001e003854f014a)) (q (ReplayFast.packedGroup 6 0x16a440a473b82d21f7425c821905920ad40d346d9882604240b346d1800a0b0c0a946b1881e2d220d1cad303451a5e13787cc8d07324c65081e717b5197e7988d251d12090400943bb8a5a29a422f41f598e600120d1c3bb10f905a60b48041034607d40df868b1192232c45f88c51b6e3e020fac1a303ea1cec0d1804103ea197c46585570d1217f445f8e8b1189197e00382e3034621820fac1690a5a103c0fa87e1000e068c02088690b52219a2fbc6b112a10eee43a887910f617dc43641f589721a0c2b741a383ea0efc0fa816903461f9c02083bb095f1a0c36c44ad882603243429052877714e42a886870b0a21f443d886d1f0221d20fac1690d16068e1dd87e702d21a5c25c852d03461a0c7f78041174214e458886870b0a1a0472487070f5a13ac12688370432208c0fa898f095e27121ddc69709722e840b48697097214b43418fef07760fbc1f987e71139068e3f383bb07c21a5c25c816904d614e40208fe90da22e8425689dd1392276c19c81a2895b0fbc5098a031de228421ddc6970776032422084390fd2010429c85510d0e17743408e4909721f9c32f84ad0e0e07d478687ac8cbf010429c85510d0209ac34b83bb019210e433b84410a5a12e40b486830fd23fbc1d1865f0fda267c411899c8fdb14e402085510d1217f4745465f9402208c4ff43bb85d21fa40b48697097214b402085390d063fbc3f38ba11d1213540ea83bb0e0e1eb469e81db1ae90eee29c85510d0e1774340862b07763c843f6899d0cbe267a3f6c5390aa21a242fe82751a42071c74589fe8fd31a5c3f380410a72154434084b904d61fb417480c90872110433b80410a72154434385dd0fee0e8c3f447f79412121c50347ed8972010429c85510d0218ac34385dd0fd23c8450484871742281a3f4c0410a72154434385dd13ba121c5d089da8d2f01043f480070d2e21ea3f4c87d0fcf06fc3f382e3000d1f9e7c3804110f609ac43c88731de221ba3f0c24502d11ba625c852d1fde1a0e28e8d2485b30f847f44245896214b47f7851d204105a63418f87204e0754003854f02d2097459f88c7118105a63ed868302d2001c1228683008214e42a886810c563e1417182e905b105a600383e11f0e12c449a81688d071a0c40082450d061ba441d41a3838e068a374c68310be09ac02087ed0972213c1d18cfd17422172341c6e90ffe1fc43ed87f7067213c434187fc8dd309143f080410a721ba23f0c5390fc2213471b874a8fc3010400386978a9e130415586968dd3154c34385dd10721f8c41984f189722e8216cc7e31e421f9a122c301048a0f8416c424586022e5402086e9060206fc3ed8f89000e153c27882ab048a348a278c24d0a72154434385850fd21fb427883910fc123061558b988dd30c041fb82d883972bc40e586e8895b1c1c25688dd1d8a276202ac16102ce015439347bb8a6e1eea45cc4a101a6086a453c3ff1fd522763e487c70f96208c3b3483f907e24fa44cc4a31365224e2518a1e9103275c25189de8bf315142fc483f90462502241c055090520de4e78391132120ce41b865f0fe5061619c81849037255c251894c8fbf206c41883a510650efe3ef83be830b2d140c2865e904736f479d865e903b1bac51a442f8ed610ba40dc3a3074220fa40cc6290be60a022fcc5f91f2d1f7e1fa83e90ee90fb67e7875707da2272122ce7303ae091416447d999f6332c09a8c048f4b0ce44c9478d9dd2058a3b5cfed0ce11da61b88053013e0d9c0598ed685b70b6c6f6473d9f4628b2229c45306cd1cee46088c48d6b12cc24f43d787ae269a348c6b50d222f6a393c167014602bc71f47118eca1d8c3b6876b0ec21da44e987668e0f3ad475d42e78a4e0b9a381c0b101661372379c4950fb1108e21184348daf115c54e82eb13551b464d183ef13250aee34d82ba85e30bc419846cd983e343409a8cdc8d931a6c6e546bd9b0635ac0ed8d34850b32d41428c2c8d732eb40ee8ba88d6b2da409d813518ed186e30d86b919551a9e5e781db17a11a966878c23026a337a34cc24517491a4660b8bea8b4707b40f28d850b4635b2347c4411576159422e446f84760992235c46b08da11bc6cd446b9a9a11ac6ac468d9b4236541ac8c628c433454616813519cd18562d18ac90591183630681e10e21183664c8131199d12a66e58d79095236ea272c4e51b92361c2738dc085cf1494173425985960b1c556823b04b1174655e84470d5d161e28183b8821b04341894487887e132c76244538e560cba156c2e902023132003c007055a1cea003c00707da206c156c76f000e0fcc47f868b000e0fd448240079216001c45e42638f8e0e443cc40078ede0ab40038539110238dc441400b8cfe37547bb40078016098c156804108a614e42a886870bba197c24384b9174206ac00388fe890f25842c3896a88a714e43068964855b0ab4131886b0972010429c85510d0e177432f903112110ab6005890c84c7010400582630a7215443408655103a10f441142638016010429c85510d021954131878b1d0e1e32131c0410016098c020800b0a7215443408655090e3a1c2e842638a72154434086550a9e0ab4209812d19ba046c4b68e8712d1005e75988188017005c30a84b10a9e0ab4020868d14ee13f46d08f33021e32a435286211cbe35fc131812b19e6) (ReplayFast.packedGroup 6 0x76e69b8d8503b635b2133c0af04cd04ce5cd82850bee04cc09f8be303c62f822fbc60d1816078c6094285850a04cc09f8bea8bc3067c7398216879b39f41e6405f8212017a009c013060e36ba217c3f7085d174e61a84c3178d173e0458e590e65160e4558afe8aab118c2258ace89ff0c041eb845c89bf0fec7174463897211140d884628897148c74e8288881b388c70f428385060f5a1f6c0610896049a184cb7d06990c0e08483031b590b961728b66848b0e842a08b3084372b5c699405f8612017a10ac08b010e086a0fec4190951072606080c309bd053e0a7869e837f38ec5e5812082c3001c056c041037e091417d80ad037e2954056854f039207f405681bf048a0584299841507da15443408655042a21ec5ac8ed905d2058c7eb82d9894210120b0c4150dbe0bec0b04215842a21ea0b0c41505b20582201c2fb06d10b668198dfa848b02b40df8245055b2abc04e841502c603bc25d8ffd06e108562d4887c83fb153c6fa41c98556262a0dfc071035602b40e483e1037e3a5427f85530d020dfc156904a837f07242068215037e07f210ac1c905b202b20e4c0710356103410a85570d02195458b8917015a25040e48952846300c47524215889a01c4056840f00b206ec0d584030aae1a041bf810111f6058410a8e571096153c0568071089a100c20782ab205a083c16541fd8a9e08c40fe440d8a9e11346128403836e01c2056c007008202b2173c31f05cd0b162068e84815b1f7477c8687080612ec40980ad102a100c25d82c48a732a7457086528807010420187f10a7214840d58ddd087a20b2292c2b11435100e29985210356010477c8ddd0d02140c21e86550bd618fc3ff84571dc20434174810110723104426884710aa00941a984028a4301c440143b985d60ee2257c4490d2d01be1d3806e894b291c71c43f59bce157c250804f003a160c02685670a3e01441e78a6b151d0fce083855486270b44290430d82e22c3a129c26f0d7507ee7b68a7a8347058c76c816680e301040518ef90d02195403881a307e6094c18981fb094a072677c86810caa07241c881af08ae0dfc1748101189a0f845a041fb86263be4340865503f60c32189cef90d0219544a18e871281094e4a589131df21a1c2c2825283f73be434485fd0cfe18d434086550a6606bc0fd845706fe140c1748101189a0f843c089311f8210aa0dfc5331d4e3be43408655021a06fc29987a9062620dc1fa8e0287e701c43458ef90d0219541f984af021a1292257c1af162e248a1f9c1a30146252c2d48948861b12940e4cef90d0214cc0868ea7124506fe7a489ce8347068c59f84a10e020974798849080e306fc0388ef90d0219540e483f3061a3a1c416430d9df21a0432a8e870e9621541fa824187222d020e4c1bf00e23be434385850146090441441bf834612d412e8ef90cfe37541864071814601c40e481bf101d12960d78431962e245a0dfcef9037e1a021f9c5331d4e217a086c6550219072640788051df21a0432a8815100e2c2417581c880e3068c2528071086214cc3b8891107e6040c0d783bc80e312940d18431100e01c439c44a58146203a23fca2315fd10c625a825d0e022cfc4488f31118e10762e983428627284c4d780bf13b90c367808c80858b09742e74253927a3e044a4424190a2216c7c08858834709040d18003048b3be43408655035e2c5c43d41bf8caa06bc1bf8457020206fa120c0a310ed068e02081a283a7129425388b08347028c0d188771df219fc31a853310ea21840fd875110e2140c707410d85d604320e4c5030625068e0e4868b1df21a0405181a307ee1cd42a782ab08fe06bc6628d2702660dfa0e4c0a3083a07220e5c2eb08ad072677c86810caa1fac7138e4308ad06fe1748c4083471a2c3f5419585560b1207fc1dd14a1032612482c88147004c278830c8027094c18684af0026153c1028013034601042a782af01fd004e129840f034605a42a7801306020fdc5278acf0212041c1578523019206540e4883d2016028c3c641959e7e10c2009c245034605a4296854f061a12e40df80c90a4a145c22281cb055e06540099019024609020dfc253061a068c2a78245081e05a41828b271a4a1ab46928517097214b415781950396197c0098123037d072e0e581d2895b033c2f04245848a094a186c1a310d5094e0d18802832b0abc0ca4241848206fe7918218834705a439d81a308823e2415f8ba11a4a15b42b282f50602152c220852d164e1abc351830d09e61c9c0b041a38e76094c18081a3097212b401480872085068e129873b037e010434583bf03450f5e29186851b59094e39d804107ae0b8c3af824d0dd2094c39d83d705c61d7c374824d0082155c34385850bed1d7e1eb81690ebe0ad425c81a704311d7e39d83d709721d7c164825d049a010412982c907ae12e4020873b0ebe09742ab86870b0a09342fbc5f709da3f945e18b6a8bef155c33f8dd50bee254a3afc52d03ea3fba1ebc3d7056201046da43d785921cec0b480410f5a09342a7875f07ae3e7c6f4475f8a66154434385850d0218ac3e6875f09da2d3426188b48ebf2294740875e8f5b12c481089351f0a409c19f85250a2e2bac151906b17e5094e299825313a2130c3d647cd8e0e13b449241958a4614740ca473b8fba1cec12e80411026))) (q (q (ReplayFast.packedGroup 6 0xfc6a78387018e198411d8d3f1a82139c189807e802b35540498015006e325c0498d4b008e00fc6a7808d1a9a0b4c1bd836d084a0ff46a880d906a60e543118e9b0c0e355c04182ef08ce11343798717092d024e01f8d4f011a3534169837b00d200dc64b836d10b20cac6a88c091aae036401c8f530d7e22442c585bf1cda0c6423585751a9205bc65e8d3f0db605ec0a38cec802b02346a5803f1a9e35441a980d91a9a355c00a8ced02f6024c31c86231d36020c7d3846a81271afc42c84e909c635045928d58802b1afc01f8d4f1aa20d4c06c8037192e011c169837b00d202141b6885901d2004462b80cf18760e5c0498d411ab2346c11e857505be3524301882b002a34fc0c88208819f05ac31285b51c8d024e01f8d4f06a6216431c8c3b072e13846a08d59047a083c132408d807e353c1b683251a960b446a880d906a60ca46048d571ec216342c985bd09461b8a01fc03f0022315a01fc03f0bbe0e0c6aa407f864e352a01fc36106be211a008c151002200dc64b807f01ce33340748ced02ee354401f8d57065633fc6a984270126138c2748d591a8202342568d4e812735440088037192e0c9c0a4407f80fe024c1998037192e00fc1b6818b01260624604409380220c9c008818b01260d4439140939aa2353403f8d53019e00dc64b803f0126167c2de834519fd062e03f8d51019e00dc64b803f06da353c1aa80930b3216bc082801106da00dc64b803f1aa2354c6a78355062e302406780930b3e16f41ba839507c6070c41e407f82a20cac008cd511a960db436a8c09006e325c01f818b1aa600441d7818d109e19f42cc86071d3616541ac807f00d2056416781d901060bbc00a8541035a12541368a92831b00dc64b80e701d220ca008c67d0b3216bc067803f0b6e0044082418b8cfa16642d780cf076219cc00885b68313189c18b4149807e35341bb81490d3905661bb83590d3905466a88037192e00fc1b68c090daa352c18b814986a20d543918d4e81af035c0c4410b86da05fc2d98ccc819b3d845b2819c806f35444348c09019a06346a680371a962cb4597815906f212046ac40cd819a0544676814918120134085414999fe00dc6a5818b1aa6033442f842506da063c2c885b514fe052462b415182a2062c21a885e82a300dc0c580cd10be0544545810e831f00f4513418d90b2062c01b83110c8e0cba01bc037031621a41994037806e315c42c8b2f064e355c3cf8ff0806f217c2128327006e30220c5c85f019a0f120acc0cd10be10941b684731ec22d9430f40cd90be10941b680cd18ae014c0ac8cff19da05ac0c78d4b1aa203640c585c7031a3d8442e8c08831f033462b8cff02b233b40b5808110be10941b68d5101b2062c2e385cb031a16f41ae8d4d00d20ddc33a818f181233840e2839b049e346c2418d40831f35441ae8d4d06ee33fc42f842506da036442c832b031e354a1aec82d019a315c67f815919da05ac42f842506da354406c818b0b8e063442c8b2d165e338468d864f1fdd07161a8835d109a0e52066c0cd038a352c42f8c09084a00de6a880371aad032e2c58a86806f00dc065836d062e2a1c1a883550b26353c2de8b8517aa0dcc6ac84e30735033667f8d5110be07146a580cd10b20cac6a9842506da0c9c6a68377031f047c2be8ccc823f05b40c783d5023e170a0e2c1c5019b033467f41c590be10940e28d530b360ca46a88d4d06ee21522cdc36d18121b546a841c5838a333442d804306da216418b857d1811071602186c50c26166c0e280931a9a0d441ab86588d8b217c212836d0b6a16ce0c78cfe838b07146a84317950e032c362411f9cda16cc18b8011023d2246604836d10b22cbc0c6889088e721641a8835908e6315a448ca8718ae2e743cfcbc90c9e07ea391c7231aa9125e3cb879f092e1e62379c4970de521a642c864690bf10646aa40f3821e042c07983c8878b0fdc087436d86da33fa076c0ed07891a760678c5b01250db642c836d18121a74666812f0c8e325a42ec8591bcd16de1ac85b68d3b0db460488590d3a3cfc6aa436d80e60db46aa485b86b23542104c20903fd21661198d5490ab0d647e4867c909f0ca46a6484d86ea353a423cb2d165e15ba41ec3271a990db667f836d18110e5e1bc8396906733b44558ccc905b0c9c6044659868e353a1b6c65902760db464b482395422a7c2b74605813a18123fbc52d1ed51fc626a8daa851f097414784f88fdb122c247838916a10a3e14788f716851fae6498bdb03ba32723f4c51d09720bf422e407d800a01f457e81528b0f11542f385868caf197413586568fcf20d40b0874e8fc33b2c76947cd9ace36040f08c28865b0e2419646458c8a2d9a3b0c7670ec20e443b64433803a2e8a1cbc4e3072d0e2e1c584328f5b0d54631478d836e1d7c590405980b206d23afc1af11651d2e5a3873b864a091a399c1ab00e11cc62828b088e5b0aa4051472780823e7a380c1b3036200ca374c74105ca1cfa36fc3530dc60b4452046bb82ce058c077872c8d5b06bc442469f85722d1a34bd017079d0a7e14f83308d0b0fa4777439d87c60e841ce465f87ee048223cc499087611e20cec37506a6187a016c02d03391836094812b003602bc6f345f79b0a1cc466b42678182099a142cbd714f20a1457c813d17b90a1653c8bb71799) (ReplayFast.packedGroup 6 0x91e39c8edf0ea1090611d83fd1fd21ce20ecc23b03b20904252877a848308ec0ec85a109321df20ecc77f048e1e043b9877504821dec11d824f02d209b4174829907c2386428a81d8853337f43148dd509a109b6120877b03b21594815424f848e1e043b9877504821dec24e877d1d961dc412782e9168e12e43a8424f8efe0d6c19c8776848f09043bd82078efe024c103877084830904251878084831dcc24c877d0eea08ec2bd83e10efe10f429e8241097a0b9433382e905d60cdc3b887390966297a120c4f5096a1d4211dc78304821e04253823b0cfe375412087810eea13443bf42418ea20b8c3b7423b9df21e0a0ecc73903b21d42117c22f0ee108b61168781045f2b6c3bb422d845a1dec103c4b1040e1e0c3ba84a50ee6294c31f841f0eed08b621287510eee18f43b989cd08322eea103c75100823be433f8dd5040e1dbc104c3b709f1081e3c081ff80823f4a079c0f307a107662078a5a8393145c6294045826201120e2c69f1741070e29b8684835b39ac2f0417986021552085c4491595016673185671cae01641078eeb02f23c640dd810b2051056603986b8815702ac1604043808605620cece250d85064e0018ef8831f081c27e418d952a121a0c4c2f5168d05ee3108c6682d30634462818f1286064c0bd893d02d22514252891f0ef224ac0c485450742046c372893f10ea18dc25c83dd0622091a0c9c193127a05ee0c687791282063c4a188c5035e3a1c0bd865d123e17c47714193832a25142528192832b063c4a1818d02d105ee0c68173128a16840bd4193923e1de41f3892a82e705cc0c6c18d031f24141718874831b06344a28bf7120906364a18779000624ac824867f1baa320426089408317040c60641698a9e1de446289451b7a1a042f588750972062c49f880d1dbe05a40d58ee1020640c448f418b928a2414056818b127a250c0c487788317251446281c710ea14d412e867f0a4a06520c4c8c508ce062441f8944831323140e385431ff224ac08d82810bea1b94252891e82f705ec4a188c5127e06060e381af153105ee3bc88c5127e129449e892b0236071c24c890510ea13e440e86f719a505ce056890482d715ec258873b1eb500ee081803b17810546261849b1ee5009626086448017002c1fd8782801700940058780804b010401290570a3a12c44258738804b00943bd4149896213fa012c739004a0bec52a8750804b1dbc1f085570d0219543998b170efd002e1fb80250f920f843d8800b1b9d00961f08533029201042a8867f1baa00940a884d11d861e6c76587d482a30c041f087910f6e104425b8ecb0e7a1ed2012c3e10082009436987b6804b0f8429980410aa219fc6ea8f6f099213440a886810c7e058413c80250f8105461f085330082154433f8dd50f6613443e8414987c20902012c3e9004a38841d2838f07260c343dd41478dd60b2208fcecf08bd02d605a811f16ae1e8421a83fd028e01046d44147821e1d3c653411f816a10d41fe811f05c60aba08fc0b5086a0ff45ab87a1021e29ac3f78041196d02d605a84b1028e052408f80b501263e84258852d018606040bf8a35000a135c27a8f2b1f0e3d6c0a8856f0a9610b415c825305320cca0a8c007102d052605a84b1028e3f6c0e48f56823f3d5c119811f01262c7c0bd81c90d623f6c40b411f8082047c73d414784660bda08fc4bd1ead024e17e8ecb012616e2085c7e914b5039e0cc80e6820b1d7c58640e9835e1d62073c1ff15be39ba06cc4150976181206bc6ff1f4a37ea068cb391d01033e7b8830720d20f5a066c53700821a1419b8e06812729b406984b118ea3ecc170829e811b324464d81dd17b1020e0938de480ff01fc35681b7055e34aa03fc1d31115011e4dc87b307e2279a01fc173197900e63578b82806f0b2c23782c6802b0dac6e34011816208f47c1400f99fe002601f8d4f00120dd46a84009801e35640088d4902de00546a98d55007e353c0428037192e21640048c090072034451380830b2208b42da86db0126042a004c037192e35540078d5910b200446a4807f0012023411686db02f633b4074817f199a05bc00a8d5306da354421385ad023e20f46a54009802a354c01f8d4f006e325c00480691a9a35441938d4b07620d4c023408d8022352400a808d1aa5024e2138d50811b05bc01f8d4f010a18042e1836d0cf63542041c0630105003e0088d49046a05bc00a8d53007e353c0428037192e003c604806300720344041ce7f144d003e0078d4b0022352411a80151aa60c9c6a680691aa205bc01f8d4f010a0db406c84270ce9003e00a8d53007e353c01b8c970762003c004804706a63542023c03f1a9e0b4401b8c97008e0db4176860906960412007c0151aa600446a4800f00ff03646a8400f807e353c042816f046a01fc60482d1006e325c1d8804706da3a7c79a837d0b5e181c75785c305da0d441ab8c570096035c3398d41001e2b9c1178d3e80ff018c0688e7f031d004600a8d531aaa00fc6a78037192e0db442c8d51002203642138c57010e15d46ac807f181200e40668a271f32352c2c5859309ce015c2ed85bd1a82071457384831a7e346c0c9822e80ff00546a98d5110b235540088c57010e15d46ac80d900fe353401f8d4f05a6355c2718ab91d36188c57a407f90b2021c2ba8d590302)) (q (ReplayFast.packedGroup 6 0x1d40608117001a05040c1c17b0e69051e25b8a66828305045358c9f03d232d20a0ca6b191d022e06084bb0282051c04580751c5e386428b8c531ce204a40ce408b9c5e128406982c1011638620a3c4bb028e128410f80e1040638642a3824309420da20a3c4bb00ea030408b841914ce00347178e190a8e060c41a814709322f1a0c1c5471c5e060c739808c82f70f9c1f5891e828f20d40f88f07035e1514135843d162e194c3ef8576828312ec540407581822abc0ec81170ca238bc00680c1082a04b40a08103123e0fac03a4141836e385c20c8c9082730e1c30c40c1822e043c09c800d018221d41f581d8827314ac830809d0b622952060c117021e1054099865102f6030407b8e168267043c090c4a10d7503062958121021e10540bd867901823ff41b28ff28243043c5688a051ce21fa483041179cfa38ea060cd2f1c5e1bfc6638c01007a01dc67b40ab9cfa2e2a050cf1b059101d60808be7094237fa010c2dd0a060ee2006c57b027238bc0108075001a028473881290c2e0a140108740814306ac03987f5038e027c421400d80420034422409f89321752006ce2f0042027c03a87f5108612643f2800d167e212203ace190a2e01d469280a080eb00843f28e190a2a0084252807514b602ac05a8416815700843a08e190a2e12e422e82f5094a01d47178e6b0042043c04582850256030406180a909ba0b5c05587f504ae2f1c2e9849d038e35d2055c141125a356c0e388d0811712e428b860d1172034c04582c901f6288c81f407580ea029e0e48e1880eb008471780750c2e06dc73884bb02523a640d68285009e2e2445c40758042029c03a810f009a06fa03ac1171c5e029c0a3860d0042048409980ab09662b64070807482671ed45e3818c822f38bc053809f00422cfc25d81ad043e3c5473c812110821fd441888491f7e210a053ce2f0042029c7d28b5d0fea211442187df0179029e04f80a11c5e2cfc0d68117157e0e62050c0210fc9027e0108e2f0942029c04f855b03aa39ac0eb8e73003a02c405040a79c32145c62980a71a4a06e4787409f89420084717809f0c2e39c4758812902663c3c05880b31a860a140d641339c5e04a456c8133035b1ed43d984990359027e25080210402027c08b812100a606fa08bc021021e0a143a0409f9bc61284717852b022e04a4095801b005e02bc061809f0152406c25d8363065d080625080210402015c7de84908403128419a41ad8eca1ed43d9800d0f7105065e88c99028231ea0c1c24f0ab607540eb81ad044a00740c141f18e6e040c3f9419d850a1ce2050c09f044a02820c7c25d0fb9063663c8c8f026e31b209ecc0b027a2fba09cc845004304e40108f6302f7145470c4021827215ec0108e2f11ca09ac3da89991c32145c0ac817b1376040c0c089ef096231d417a80e2830306bc17582770bda17bc2e4858682f704e470c85150af600844e688a082bb23e43eb8a1513b606bc08186570dad04e60ae80210a56386428a854720c227dc3da8999027227bc25181af13ea1a847f4839113d104e62959061133212942b189bb13d2278c081813882bb008470c85471141051e0d7889e8043008443840ab914a218c44f849d0019011e7bd86708043011c2338de31c5e00842508e190a2e051c47d815d05920384069816702be080c6928419045e05ec055849d0986372a0bdc32d1cb90576161816702be288c58d41479c3214547178467094206b402386471e2a02cc16487031fd20cec0a3817b10963b6c0ae417b88ce12e4118815d81522e9a0a3c21f08fe085a09cc3f107221032006c1c704d6150c21d81af1612194c32e85f30b8217642f8827d050211dc23c81ef03e23b840ba8235098a0944098800c8043011c2338e2f004215b425c812d09aa02ac24e84c319d630c46e481390eca06043d940ab91d227cc4fc8499035e063454e40219c32145402384671c5e212c7fd8419004239cc05588e90f7226fc4f581c707e235b2055c49d002a1ec447181c71a0a303c0a08d6e8043386428a8ffb083219e4425804708ce38bc0a38215015606b45e282c90d820ac4010815d11d227944df819d13d5057624e817a80431ee4010876482b708c453983348157145c0ad815d207e0a1407d87b907861eca023c4671c5e386428b80ab0ada3a3c0ac804704ba2bdc40e84f9097a080424881ab031e056c0ae903f02660b2407d87b30562126429c418f84ba38bc233856d1d1e0804248818f163505ee0bd8c2f02821872100c4a10cca087a023c46702b202ac2b68075008d056605880b304c2350a03ac4671bce007c0714047815615b470c85151ec613f4130804715d60cd2023c467015615b420984fd04c238647178e8f081e145c10090210e1e1d54168807502b206bc02342d18dfe2fca100c467040102ae2338e2f01563fac077ce190a2a407c0338f631c5e02ac077801f063a0b3e6f3867081df02a4061841b1c7e006c07788e082b305643898c0b038e2192160c21f009e2b1a14fce7115a10a661758faf07710a3e1df87a1013509b67b48f9b080217e2127c4930d4e079c0f08c84848f401471c424187d61922117c56d1e9908b675c8a0e840f22a46f341d98ede1ce43a8824102d207643bf8207045a1e041478770840f1d44103877b03b203641174207848e081c3c0822f0efd) (ReplayFast.packedGroup 6 0x152c81a80bb091104de17581af0302141428384551daa0ee2095c4b90fd207d2016c3ab0a5a00b419e40ab9f56043a01ac74f00061f9a004c2e30aba2cd45fb851700120b2c739825b001e00d430680d31bce349402681df015633d4662812f191100d61718b3517ee0024165847b006a39cc00781e517ca1354610812b09c63062095c9f711f2046c3eb40359ce6003c23681e509aa3082004cbf708f633741658d0d04b605b400484a11bce318c01a804d195204bc2e24009966a2fdc1658e731a1a002423d82e302561b340e3876d09861fc2095cb3517ee0b8c23d86cd0fae1f5426087f081e7247c4c48391139103be1c88024814f027447d408589323c0a040c0a70102021429980a6810b154c02080a681031a0431f8081010a101c37d40a7814e1bc2071c103123d029e053870d01830ff400640a7814e1c3437d86ab0182003404283fb0e3a2fdc7cd86e08183021404084090c8218b436186aa814f1cbc3948bf70dce1c7c00683e101023d94359409f856a2962046cdab19ba318c6bd8d0d1b2a1a346d0806502da08a4318408b8462087203ac27710de015e081823a808f02b40aa40239cee0b2a006c57b001900760cb8c3c801b0034053802300ae05ec71780470c1a007478a84190115007602380751bce007400f81391de90076717804700ea379c00e81d5001a029c02b802302f619940ed40759c5e00340538057004605ec058833b03ae371c6b681e31b09015e02384a100e6008c717805702b2191c101866501c62cfc07487590eb6126404f8d391a62324c0e3820c80af011c01180a700ea003471780c10ec2015c05580e301620cec0eb808d01de1f5c3d581c7155503be24e8262811b1f2c24e87c680af01d405380c11c5e1d840238023001a03bc0718057011903be058833b0e06075c00a87cb0f8e071c2618d7481c7080c0a040c1804638bc00680470c1a029c0608dc119c60f546e28db102720cec7a040c181821f1c3d387d707c600943ea40c1893a1f2c3b687ab07420f8c322842908d217f428440ab8156126424e87d281571f3c25187d680af02ac02b87d307221e5a055c26302b9015e0d785410e22015c781826b038e1e3c3d586530cb617042fe8a9308f20f4c745408d923e0e840468a0b13421f1c0d78103053102362a080570f8a23c4740826b0236071c40c40578a820e840d78f030cb6179c740871104d62a4a023ce2f1bc601d4011804700ae056c3b5831a80af386428a8056808f386428a8de31c5e011c02bc0c10665011e006807500ae02ac023819d004612440468491115a0cd4199876b0ce21cac30780f301660f8c57587cd09ca309c71e8bc48157008c74484b91c3238bc28b80e30156117417a82e90a62015c053800d06661dac188860f01de03cc1f18dd281e71eac3d38707093a372a077c91f0ece1f243e587c7074209ac75c843f093a11d2071ce2f0256030c33840ab801a029c011817b1c5e106431085a3185502360118e2f140a04a4568828480af015c70c851718ea12c417a893501c5015e19a805705aa0cca02bc07500460cd40ad81571ffa38bc09480a7061e007402b81d5167e0a14074808d06661bf410d8874811b28dc60081e51a39008e04680ab0045023601184131c5e3dd47ec8b77011a3c5410382c8811b008c7ba8fd9020e104c5bb82f30046104c70c80670a8e145c28d8515011a378c7178671066603140598df7018206a4248820b01de0992046c0230826023473e83c908b62a02046c023015608c403a805d0af606ec0cb81990322008c209852b036e386428a8067139a19ac108808d178a1dac26a834d182a12a46bc8c2f04461672046c023082614ac0db823100ea01742bd8e190a2a273426a8067042219ac0dd81971c5e003409680a70cca0c9c059833b069202342fb8ba703c6340c62c8cd11ada35846b4813706aa1e62046c0a7002a05a2011c023011a128402780d3094a2b1c30b80f31eea0f2a046c023066a00347178e190a2a151c04684a51ce204a4142813c811b185c1e3845b0cf1008e0a380a71c5e023401183cd066a10cc25086471e2a013405880f3094a07442b682c103b603a410d8756804702341e6808d1c5e10cc01184a10c8e3c5402680b101e612940e8856d043e0632011c4a5001a38bc37f81470e2a04fc0d780a700460fac428413f886638bc30a408d814e051c0068e2f030606b40dc857b094a023439c8715035e203a09ec7470e861d2438d8736811b1bfc39c8023011a0fac09f823f027906e62bd8e72835b060c0a381ad0dba378c2958e191eea151c34c82c8818314ac2bd80c0835b12440c1c147001a38bc3068327040615ec05880e103ae060c0ce801503d217da0cec0a702d1060e0a380a7030506360a380a71c4e060e0ed821b02d1051e20c80a7886e15b40c18a671c5e00340a3860d094201cc205840f021e3f6c03a84350466080c6f3801f0dfa3e3405381af021e20d430d88288307051c33280af0166108a0a3cfdb0ed610d20a0c665189d045e0ef87248183075c06281a0814f2d840f88bc7106a071c04f408b996633940978d1280eb39e40458075014e06da03ac57b011601d40608117028e05040c184b31eaa09847f580e30712007c16741839c5e378c73982c3001a389c138812b0306323c6968d1d198e09ec0f841418116)))) (q (q (q (ReplayFast.packedGroup 6 0xaac0018b010ad614bc01a8fab02ee01f6561811f03b100d629582ab00062c0408a852d00fa39c40a681230e422c84561811f01d10046008852b047615ac296852f006a02440db81050ebe02ac517808f02661aec3a78a8c81572b9429582ab0ad614bc09d8131151a05dc09180aa806b004401a852b0a5a206a01ac52b047615ac297856916022dfc08f82ab158605dc0918fab021e1d3c41140118a56037c29680110ebe024407080c7006a285c07d403581be15ac295852f06423cf41c588a680230044070852b047615ac297803507c210dc11b40e184aa042a01ac011012214ac11d80df0ad614b4286852f0ad2031c07081fb1ce21994568902d024e00d43a7811c81c315ac296852b0a5e2c8458e8a1707fe0c841c58f3c8023037c295856b0a5a14bc0db801114ea11440888c4b07160ffc58e40df8a5615ac296852f015e02cc07080df022203e4130825b027203b411d875f15ca28bc098813b00d62a32076c56b0a5a15a4038837102b203a40e9856b0ad229445808bb5027604d441180ed158505662958b21161a055600182aa81f30384057852b047614ac1578aef180e04ec07c806b2005051e0d7894c82832ffc163413f92ae13044aa40118a5a143c285852b04e23dec13280fd0022285a09ec52d0a5626a209cc52d15e61aa40db41318a5a14bc09d813515060a7c55440f981f22aca08fc56b0ad204d40978a511e2a208a082c52d0a5606dc082411d944a04d454441159762099a01ac52d0a5614bc56180351505042e295890e81fb14b4295878c81f714ac26a869b177d03e68098a3c81eb1d7c54640c9980633e409a8cc8817f071c64e40b9920e05cc483800311fe02fc47e40938e0a37344df407d9ce201c2016c23d0191009e05a8419096229b4013809301ea129401680b9205a0eea016c02d00fa2fdc0b582fe805b12c403e8bf702d63a3c006802d08ca0cac18d40b9804e1f72016c07d17ee05ac2528027140a12c405c88ad1eae0e242b38e8f001a00b42ac80f181f2003a03eca6d004e12c403e8461112a2d1c7c38305036901f6258807d168e1104085407d94da009c3498f56804f009c28b8e19097201f4232832b1d12110419f8115063501f6536825f004e110422181b308b20474755402781e212e408f87f908be009c04980fb1eae29b433c8bd51f7a01f2078c4b908be02d4171863b004e3a2407882a7166a106419f800f1b52079460e40f19dbe12e422f87f9004e14b42a482f50d8e1794536834d041e01f429480f101fa057a08ec60f1ead045605a84188217151c2bd8325091d03ee05a84a50126105a07cc879038e218207ac48301be2bac23240618916410403040e58a6e0f7a06ac9c70982272203ac1930cfe20245de880a80ab149c1348b3d079d00e6220872d007201d43ee80550a4e09bc18181b480ab40c42b685650882415c1808ecb0d1e0ea402a810901c901d601c84410e5a026c0c986810bd606ac315854f00ea08ec2838f4b10dd00e60c98681088218ac23887f905d20a3c01c86f91bfa1bd201cc0030a9612e40e2824b0882062406a8471007214b435780fb1bd62ecc001854f0d2208ea072c8ad15f60d3a06ac1b30616028a065c4b7204502060408a6081130204269406d810216aa01fc0810b0100e601f844100da1fe459a80390006032c06e888b058e0a5c7978088819711040368c7508ba15943fc803f0a5a152c5c9848b06422f7c26d8d65047235745ce406d8a96157417a86bf060a1a8c2a5852d088201b4085803f0572054c55d845b022a03e40788089975608ea036c32100721afc2a5852d0882000c1928561007e0ae40a982f5060a1a8c55d80d50cd201b407a829b04923ca40be80c70e022f7c49a888a807f1afc220852d0a96408459a8f8917420afc17a85650d5e00fc192832701aa19a40e687ed095d00fe01c86bf1f122e8417a852d08820afc3518d25166a000c2a5810b007e19a201cc4410a5a152c04480cb021600e459a8f8917420afc69282f50d7e19a4351803f89e61fba01cc441019640d406e8d99007200fc19840cb80721214190844101960c941948c750239032e04480391d960d1c6ce8da11702152c220852d090a2c4c2b080cb01f6021c3d68718819703942338327183e00e4242800f04f20774695845b060236942b083211702110408e80b5057a08dc5188b9d1aee07ec5b88c630b9a032a08ecb9d0472136a072c561011200e476583471b3a3684242831f17021104296854b1f12365419a8353009e1c643518a9680730224220854b0916393403681cf1b420c7c220848b1d960d1c0728325064e00e2072cd9d1d9611043fc8d950b1e0d4c72c8b35136100e6220848b170214b42b08335060a173c01c866901ab03e407882210475022609c813d08821cb481a8d99056e00fe06e8c1f08b6368401f8d9d070a1f8201fc0d506ee01a42338acd0c263a6c6fc80e504a6069414980891aee363c01f8cf081cb0c045c084410a5a152c55d82db170209e407280f901fa03c466e8cf1195205c4098811c827b04e425e8ecb06420c7c242800f1b420a3c2268da5064a0ca46ca8c1f069200f406a8d9d0dbe155c343858503c213b209cc4410e5a3b2c226854b1b56122c72680dd06420c7c60f8da106f20a3c6d283250ff236542c78349007a39642888d9c8177) (ReplayFast.packedGroup 6 0x7e00a82fb0822007c2028366803f03ac2c4805100de002c1f083a7059a007c0188015009e00b416282fb06a215941b0802b142e0cc4170802f083236a41d6829105161a943ec804905da180c2ff807f0fb21064164804b115e2b7c5a08dbb09520d02017c00f0aca01fc5998097083200dc0d0831a8057003c00f802f00560b9c2e84051802a0bec2028368802b013c01682c500a20bec250836914ca007c6f3833b0b1230fc20889ad1dae269406586b50176285c04680150d91014625080b31bce1b643ee404f89be21aa016c9c10059012e20c81b70ebe0322016c02d05f610440258331134a28747eb807e8097104425086b5019601fa016c04b005a01342508de70d6a22ea016c00f00960bec19a8331078226941c484cf1fae100c59b808700a6120401684d9088e2b5414a404b801e0bec20883cf0b12146428f85230a4e3edc7eb840309420cc43078321090a2f7c0308de48037017c35b8c10803301ac09383a9079d005679680030942005403886b50096379c05780b30f42108445d82fb0942104435a80190036008c43e86bd0456372a025c00f09420054038841105f6000c13c801f009a012c1e8865f079e377c19484190a32148c29384031f6e299424480c307da261200dc9ad05863c5432182710036020c1e74019894212ec24f40158cca02bc3d0804f09420a3c0b48015065600640db81b5088a11742b68eeb0fb9006633280b101a6037402780190942014425c81a7117101461188ac70d460b2414581a300e9005633280af0f4202cc00184210029012e2b385650abe014402583710a4101f608182a107790196007856e80bb003c7ac81bc80b7003c20784bb014e418404e872100b6395c0dd821c804b019403e84a501022fdc4058651001a0ff44948065001a0f84012802700ba05a41ce80f30c890176032802700ba280c2608a0080bb019400683e1004e017431b860b0c5619342148e8101e501760328027089a022404884c300ba27247f18e0e812323b470e89c4811312f429e8065004e3af4188857901a9009603280270f7a1ebc3e18793072200943e0408180ca01f4252896711fe02044b78089073a1e1a044c065004e25d426089728103019403e880b1e4a14542b1888280fb019403e83fd1bc601f403283fd001a3f74153407d8102230c0328089001a0fec1f0807d04d602443d789b50206226c09b8b4f132a3a644f240918a7e019400683e10122247c3de811b01a1024648e808f971e0762044c08108320194405896712de23343c383eb02362e3c47f841307f604b4672408180ca02045fb8786810301940408bf712cd0206032808912de020482e88fe81030fac29e8279073a2e3406881030c560464548864b046a10ac385807b8566061c03d808081132fdc032407d80ca25c44f0800d07fa0fec3df89fd13862e3c5fb88ea80db3f3477e4065920621cc49d804100ca16a449b406585c624e2031c0410b510176475802711dd011600f89ac803b12e4008c74b0019003e2b5852f001e14ac088400f801e00442b484f700ba00440228b5f176a018c02e8045176a003c00e852d0a1e142c29580dd20c9011600e852d0a1e15a4195806510a601140db4065803a0cac007806d00ca2efa036c00f003a0ca40474065803a00445b18baf09ce07e45cb8baf002215ac2b48371043e29f41ac888e80bb003c008856909ee01742958bb50a5a285c007801116be2ed400e850f0a16122c06e806383d22c7202ec00f002214b4295856900ba13dc79e8063084a285c0078011177e2b0c5b18baf173e2c04032816d045207dc06d83770b7a01b2031c52b0a5e0ffa02ec3290039003e00e852d0ad2003c02781b7129e01160cc88b8801f003c00e80110ad614b42958569008a0cac27e84a1043e0dc407e875f14c604f2022c04500ba0404007852b0a5e1d3c102801d094223ea02ec00f003a0044296852b0ad22c743af84a1043d011600e856b0a5e04cc2b48011008a087c007852d0a5603d2007c4bd1cf6003c2958154808b128400e40358e8a247a007c01d0022003c01a83290dde2dfc0088b53003a14b4287850b0a56285c24781e901ba2c3201acb790a5614bc102400f96fe00445a98b75006a0074296852b09d23ce41958b6d03c6003c06e8b0d089e010450c401d803a00d600886ee803b00740088035165201f45b14035803a00d40f681e1167500d600e8a3300fa294200ec0110a5a14ac00e8a1715e229445b180c7002214b42b481970069007606f80ab012214b42428a51175e2efc03181e716fe2c8402e801d15fa01145cb8a7d1722022456140df8122037c528408986b205d404440df81560244198805d018f079c59040ab812200445b14091812214ac00882ab1cee0aba048c01101222d4a02ec05d162902460f68a49002215ac296856903d228bc0cb8b15003a06dc02e837114422fa4521819f06b2000c09e408f8a5a143c285852b0912285a03ec01103ca078c51c4045802214b42b48197051a067c01acbe9036d00467dc8011006a01045bf4035806a004429582ab00062c0403e852b055614b414681271676006c73889ad01fe2c8201ac52f002214ac2b58569022a050415582c30006064c58086870bae00d40878823008a05fc5dc40458a560aac13c824d0a16144c56182a3008a07040f940358a56)) (q (ReplayFast.packedGroup 6 0x12424389531d16245a024c9511d162452023c6870b0a2dba01bc3a3004900b601b802d032619fc6ea881510261344404403f8082201440a8f81102500b60018031006e026c01f81930d0221bc02381ab01461a1c2c285dd04ea3b2c016404783261a0403e81d8807f3b7c05181ab007e00e40c9868102d21a1c2c2807d007900fe2a7823a807b0104492870709d60e0441b8315122900b6315886f076a140c280804110fa21e40a884c309d600b41de40378006001c17180310fba0b8c328802502d221ec4378a2910d9001e0038031000600dc4358edf11fa05a4485829d001e23fa01bc00708fa21aa003c031000621ac48688031dbe001c0c986870b0a01040ca88fd1f02242a019c4b9168e0a3c7ca4031800600c405a88151026018c4018031800600c401184b9016a02dc0bc840f0242000c018854f00460abc207815314b500c601980310006028c0d580411df219fc6ea8037111200f412682c9056238c201ec0411df219fc31a86870bae3dcc0f78151097a070445a828f0072228c246875d10ce046c18880e4806f00c400180411df219fc6ea85330e4e0c54542824d05620b240038039110d00ce01980031dbe010401b85a910f500de0208ef90cfe37547bb88888067000c05a8edf10f900c600180b510f900863d2809280070084001880e8043000c4a48021000607fc4a540218006241c0018021004621da010c031006e00840198192806f001c01b8047000e38b4019c67f1baa0822018c00310ed004e0518795002500860018906801f28a4012400382c2000c0c986810caa00cc007803f0a41003e01080490a4e06ac28f85190066003c0b08003004a00c42a7803d12160ce41578d9c80430124010841302c2064c340863f000600941cf87a306fd01260b081af0006064c340865508ae0ba40108b1700920dfc51588208093064c34086550006008401980710356115c17480491b5a04041bf40498006064c3408655006601c401fc1ab162e204a018c031007e02b201bc02b139900860108160806300cc47e4021806600c4010803711f9008601881930d0218ac32a8003007e008413a81ca807f00cc03880330006064c3408655035610c201ec03300e100de0c9868100060432018c03100662442018c1930d0e16140018037124a00c401e88ff0046247c7c08922807b000c01981930d02195429081ab162e20e201bc00303261a0432a803d035600dc019803f0396000c0c986810caa2c5c4ae403f806e000c0c986810caa00f40d58b1712c500f601880330a4200dc25a854f007a00a415781530942157c4d6821e807b00cc01b844d017100de1718030806700c4019816103261a0400181af06fe04045574033801600cc0b08003006212ec01b8c35050e3c1a01bc16103261a0400181af06fd00ce01882e302c2064c340865500063d24410403190f621ac056800303261a0432a8b17089a385a015c02b0aca00c410f84a10056159401882191e621072018c02b0062027425080330db900c62b38565043a395c0b1402b8056034c2b382c90942068a015c15300560c8c00280310ace083c02c816280630cdc09280690686089c5aa80310bbe3e841fc8373070a15fc01f84e7099900c62b3800b013a357c5a1402b85860d0c45b85e90db9008e0118edf081e296c17184b9018200ac5d080a3057604aa015c023161605e42078a5b205a128410780368047103c01184a109f623ec21b804d0c21008e01882c916ae103c0608037005636cc1658b0b012a012401e80c105960c842468023055501265ab80310592016c207842f00920e1c198815720210126018809505922c2c04f803101821bb201ec09f055500de16582c9068622dc2f48b568063016c0188b5700673e8436840319fd2103c032821302c600940a2821104ba030402d83e107ee160c038823b129a00cc01887d8806722044498c43113100c60d58071028d00be5cd81ed03d22bf45e7402d89ce3b02007c00f061100ae0078d728053003c26b401f801e418200dc00f0a5100667a388108017270400540158a8a198a005c02500320b1400d80150015006e00c881680170064005802b102d006634580cf082200640058167013a006a00cc019001e007c014800b05f6104476584b707ae29342a68e33055619940cd81530a520f04229401980161064155802d097606dc69480190ebd00b600582fb01ae0aac66d8d93021238cc6f38c1d007a01dc685401f85f600b4208801f06de0f9408481070066002c045801a803f12ec25b801e805b002c04e802d096e006a016c4190e12212a015c161101d007e005801b90fe00660b08876802b05a406688088017002c25d849f05f6104416c814a8017104416280150056003c00f801505f6104400590691d9612dc50e845300321a5c50283c100ce003c03c86ce803312dc83482fb08220aa46ef83d70ed1002e00a82fb080a007c00a804f005a0b1417d841106ce100c2b2800b0032006c190838c8037021c03f81b70fba025c04c809f051202842574019801e152c17d8087082237ec56a805d00361f72005c2fb08220d9c00f8015009e285c19a8331001602a406280c31ef6006401783c10d2100be0078a170aca1b345d281b70921007e00a802f003e0c74178402f802a0b14208802b8966003c20c86dd0add007e00f84b705f1) (ReplayFast.packedGroup 6 0x3e744df40118026002c00889930f3a040c00e8b0513350076001800b00120a9446c826b0f3a004c4c98103002a266a008c2e310d9002e01b80050066008c3fb801d0016004c016891f1222248c1c8886f09720094008804d030a24b201bc0030016004c016891f001a0024002803300461fdc15288cf07220f8401288dd1496236a019c0030016004c00482a50fe609ac0198013003a008c005802d123e20940128c53106210e413640338016004c3f18351005a004c0028023082e296a00ec0030012004c00580330f1e0a943b180230ea6007401287a7030a1ea2019c023000a1fdc00580130e7d008e0058013004600cc01b873e8067000c011800b002600b448f8009054a00cc01b803d0fe609ac012826d087a20e201bc00b0026007c43740338016004c49040238006002c0098033005a263400481af054a233c3c789870046151475b8836806700cc01b800b002600b448f8391007100f60058013106100e625181af0d42002c00989bc806f00cc0058013137100ce001800b002600b448f800d07c200cc07789d48067000c0058013005a247c1c88009054a00341f080230ec61514214864b0c9a00cc32a860b07b62c22019c0030012004c00581af054a1d8c251864b0caa2c5c0524023894606bc0118d3500260a7c658812f1a21008e00184a3035e00241528d351ce204a4671400b8016040c0ec400b800600341f0800f03b2002c25c8033003e00941d180231c3e18bc31486330c56178c2f8864b006e004474584b909c200e40018009054a23cc5078ee1067206ac692822d095500e60018009054a00c47c988f4806f000c00683e11c3e18cc2f88629074612e400482a5006e234c00e8031134100de3618629000618d46ea84b900120a940088ec3125a3e5c46b40118006002415280108067000c25c8009054a0034019874b0006002415287fd125a09ac00a8e808067000c0048013021e3a2427082a508ce12740ea80bf0ffe12fc26a8cb88017000c0ec800f001a0f8401b8f4b0066000c00f80230c56192c3148dd50c5e16142e4800d07c2002c01e8039002a265c4f3839113e214fc260804e802b000c31985f104ee16ec31485f3001a0f8400a403980060024152800d07c200e201ec003003e008c00482a5001a0f84135803991e23a2c46a4033800600341f081d9006e3d2c31785c900120a94019826b00161fea019c003001a0f840ec80371e9618cc2f885bb0c5217cc13b803300060024152800d07c22d3c3fd80158236050c00a4033800600341f08b4f108500c67708f271e6d00b60608002801f000c060875102d2000c00482a510e22e3c430400980062fdc001800910e2000c004801310de000c00481d9001e2182015cf970049007e015801e804301cc341802f03d6321a00dc7eb022e00f200cc0190026008400d8c348043004c0108005094620d452d8a6a8043000c002802101ee00b2010c013000a006401a8021186a00b452d8f07106a3a1c32986551baa19bc2688f81104d00b60098a6a8043004c00dc4b514d500660018679000b000c00683fd08321b7400180190a2a15742b38565001a14745fb832b094211741b880051df622a473a8e2707e9001600282c9008a0d3200cc56700260484001800d07fa106436e40138072000a007c545023609ac37285f5154a09fa005c731169d001e2bd8003805a000c025801b000e1a2c001c033000e002c11d803102d2004c001800f008d001e00c802100ae001a010c03109c200b40108023000e05a40098003154d003e0b48391001d013e2b98ef709dd01361d282408097008c00c403987f6003200ecbf7003900c601c803080930f9c068404787d61912020c5fb004900fe0db87eb1c4e00f65e781e5190900e6016803385c60082001c003027d00c60018956805b000c4874021800621fa00dc0030fdd006600188168027000c499400f80062462003c9270007000c00380390035001e001800f0032001c00986cb0291004e012801b0006003c00c80130062064c3408169082619fc6ea863f008200b40b28033036200841ec83a503860c442cb83370b4a041c0a7828307e500ce6408ead10f500b6012801b03261a0431f81451c4200864968931062a24ba00cc01b032619fc6ea80191025006e00780070062000c020854f0602002c05181ab004200b4171854d1df21a0434385eb0b0a006c01f8194803700ac20980550d7e118c1eb844b003500b6001800f0016028c0108e6b0a9e0aac07840218006003c82884710a9e001c1558258801f000c0188007001e00b401980411df219fc6ea8f770082000c0188007001e00b477c86810c7e18ac01984b905c63b2c5a3828f05d200941d9802080670a3c17180410a66154c34485fd0d0218ac7658033123e27747458990806700cc012402d90f600b400780310006010477c86870b0a06547c08ecb10d900b643e8003006201040078441096219b47c38a5701ce3b4c77c867f1baa320425e81fc801f00b443c802d001e000c76f8810805b003c01680070006011c1718edf102a0c54409400f805a00c40038003007a0b8c0b4800f008f010443d8ef90d0e17742438860801f225c45a800f111900f60208ef90d1217f43438585032a00f41f7804b008e0122025c04b1195011e0208315008e245a025c0411df21a242fe86870bba))) (q (q (ReplayFast.packedGroup 5 0x5e00b804d008a05a401d8005011e006a00bc04f0099000e01380028003000400b4053800221aa028cfdb0005013e1fe8002809b378c001404b9c32000a023c549000501161fd8002808700044bc403f800225fa01ec001103d00ee0008900807300044ac40378002256a01ac001130100ce0008976806300043c2402f80021e2a016c0010f1100ae000897a804700044c140218002221200fc001110d0076000897c8037000445e40198002241a00ac0011219004e000890880233c94001400f9fba000a006c1130005002e001800107f6091a004c001054d001647f80018026001400d800300160044013800f04d600040098005001a00242ac83e100761d043a386e90742151425e8b31017a374c21c8ab50e910046001802705c60042007c00300120a940028020800300140098001001609743f1800100160974007400b800a002c01180150032007c5c7874c800300740004019800a002c42440018006003400c8329094203040098005021e002c01a80230002009c17188af036e32340218c8a803b000c0048005054a0074010c01f05c61f6a00fc003000a002c00482a510010076001800900320074152860d0942004c002810f0016007c0138c3500020084015835918e21d3408d884880570014005882e8043000c00980050016009c61a800d0032128417483e10055007e001800d0032007425082e90026001400583e1003e30d4010802b86d20cdc52280248043001400580131ca22e3c424401f8026001456c82e31c85007600980050037005417187e28033004c00280190036201c002801d02061ce200ec2c90012004c002810f15fa0084341802f17a5006e002800b102a00140c740198026001400c801b002a09743f1401b800a004c087800b003a30d400d80230356007a011c003018200140058856803f000c002800b00120a944008013000a002c61a8ee10bde179c54d8848803b000c0098005021e009c12e8a6b007d0066001801301820014087800b173630d48378018802b004c002800b107500467138005800603040018011003e00147b1800b10f90046001801d03b2040c0088137002a0b8c0138876803b004c00a82e310dd00560ec80030016002415288cb003a18cc2f886290022002c009826b002a247c07181810056283200ac01d0c6617c431486350016004c00a80230057002c0818ee1035621f425c84f1004a0e8c0188950802b00741358011001600ac0818181002a27ca015c01d0c5218d40058013004700ac4df401d803a000c0058009054a004c46f8103160a23a200ec011004a004c005801d123e27ac0718b04803b002c00986c313ba) (ReplayFast.packedGroup 3 0x3624c81af06fe1a5429d800d0ae1000e001800880231384004c1d9001600240818004801f0f8402540098012003c0134009802a002c0088005001200ec00b853d152213242638aa3009205bc03d401190ea002c002801d101a00440198137094600e406c802a802300744068edf007200ac020803a801b132c26184bd004e011c00a80110006002c7aa804b000a00ec1f0800d00362e3431785c9010a00fa00dc003000a14ec017803108761264606827300350036019802d007210ec24c818a8013003413c8008804f0024006401780762a9c002400d801a005a00dc43b007600141d082450cee0bac52984b30061)) (q (ReplayFast.packedGroup 2 0x1e005803b000a001c1f08fcd1bf90056005803b003200141758a530c563a04018400f801a01440278023009614540078029003d003e01e800d8016003400a80050006009c023802f0206004401a84b5004a003c70f862b14a600ea00ac003004200360058005001a10ec1398085004a172429d83a30b4d) (q (ReplayFast.packedGroup 1 0x340058f5500a212f40008017101900360058005055a014a003c00d002500160088009001600ec00c800f000a003402984b5002a001c01b806d0085) (ReplayFast.packedGroup 0 0xc00280070012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29300 : (runProg 6 (evenMask 217) (s29300,get4 s29300 0) p29300).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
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
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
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
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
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
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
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
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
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
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h26 h28 h30 h47 h63 h64 h76 h80 h84 h90 h93 h100 h104 h107 h109 h116 h117 h127 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u29 := (R u62 (R u30 (R u26 Z1507 26) 30) 62)
  have u32 := (R u62 (R u30 (R u26 Z1513 26) 30) 62)
  have u22 := (R u62 (R u30 (R u26 Z1518 26) 30) 62)
  have u14 := (R u62 (R u30 (R u26 Z1519 26) 30) 62)
  have good : Claims4 f s29300 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4963 u14 14),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R Z5819 u109 109) u117 117),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z2313,Z6802,Z2313,Z2313⟩,Z3620⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5237 u22 22) u32 32),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1365 u28 28),Z6100,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2656,(R (R Z7079 u47 47) u80 80),Z2656,Z2656⟩,Z3859⟩,⟨⟨Z440,(R (R (R (R Z5512 u29 29) u32 32) u93 93) u107 107),Z440,Z440⟩,⟨(R u100 Z1752 100),(R (R Z6342 u80 80) u116 116),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u57 Z2940 57),(R Z7419 u80 80),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4402 u29 29) u93 93)⟩,⟨⟨(R u71 Z751 71),(R Z5640 u32 32),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u71 Z2016 71),(R (R Z6564 u28 28) u116 116),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3326,(R Z7723 u104 104),Z3326,Z3326⟩,(R (R (R Z4823 u29 29) u76 76) u93 93)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z4987 u14 14) u32 32) u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1129,Z5954,Z1129,Z1129⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z6847 u28 28),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3690⟩,⟨⟨Z295,(R (R Z5280 u22 22) u107 107),Z295,Z295⟩,⟨Z1392,(R Z6164 u116 116),Z1392,Z1392⟩,⟨Z2677,(R Z7126 u116 116),Z2677,Z2677⟩,Z3967⟩,⟨⟨Z518,(R (R Z5545 u29 29) u93 93),Z518,Z518⟩,⟨(R u100 Z1797 100),(R Z6394 u116 116),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u121 Z2960 121),(R Z7499 u116 116),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4602 u107 107)⟩,⟨⟨(R u65 Z851 65),Z5733,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u57 Z2086 57),(R Z6648 u116 116),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3382,(R (R (R Z7761 u28 28) u104 104) u116 116),Z3382,Z3382⟩,(R (R Z4859 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5022 u14 14) u107 107),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u71 Z1169 71),Z5996,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2535 121),(R Z6891 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3737⟩,⟨⟨(R u71 Z330 71),(R (R Z5421 u29 29) u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z6224 u47 47),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u63 Z2827 63),(R (R Z7199 u47 47) u80 80),(R u63 Z2827 63),(R u63 Z2827 63)⟩,(R Z4082 u14 14)⟩,⟨⟨Z564,(R (R (R Z5568 u29 29) u93 93) u117 117),Z564,Z564⟩,⟨Z1894,Z6452,Z1894,Z1894⟩,⟨(R u57 Z3032 57),(R Z7578 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R (R (R Z4742 u14 14) u76 76) u107 107)⟩,⟨⟨Z917,(R Z5759 u107 107),Z917,Z917⟩,⟨Z2166,(R Z6712 u116 116),Z2166,Z2166⟩,⟨Z3447,(R (R Z7844 u104 104) u116 116),Z3447,Z3447⟩,(R (R (R Z4879 u76 76) u109 109) u117 117)⟩⟩,⟨⟨⟨Z88,(R (R (R Z5208 u22 22) u29 29) u93 93),Z88,Z88⟩,⟨Z1228,(R Z6044 u80 80),Z1228,Z1228⟩,⟨(R Z2610 u116 116),(R Z6995 u28 28),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3786⟩,⟨⟨(R u71 Z366 71),(R (R Z5473 u107 107) u109 109),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u65 Z1701 65),(R Z6288 u116 116),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2878,(R Z7275 u47 47),Z2878,Z2878⟩,Z4331⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R Z5612 u32 32),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1960,(R Z6524 u47 47),Z1960,Z1960⟩,⟨(R Z3121 u116 116),(R Z7620 u47 47),(R Z3121 u116 116),(R Z3121 u116 116)⟩,(R Z4802 u76 76)⟩,⟨⟨(R u20 Z976 20),(R (R Z5790 u107 107) u109 109),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z2242,Z6751,Z2242,Z2242⟩,Z3524,(R (R Z4926 u14 14) u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R (R (R Z4970 u14 14) u29 29) u93 93) u107 107),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1105,(R (R Z5832 u109 109) u117 117),Z1105,Z1105⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6808 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3637⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z5243 u22 22) u32 32) u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1373,(R Z6110 u80 80),Z1373,Z1373⟩,⟨(R Z2660 u116 116),(R Z7085 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3863⟩,⟨⟨Z484,(R (R (R Z5516 u29 29) u32 32) u93 93),Z484,Z484⟩,⟨Z1756,Z6356,Z1756,Z1756⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z7449 u28 28) u80 80),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R (R (R Z4408 u29 29) u93 93) u117 117)⟩,⟨⟨(R (R Z779 u14 14) u32 32),(R Z5709 u109 109),(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨(R u71 Z2022 71),Z6580,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3341,Z7729,Z3341,Z3341⟩,(R (R Z4831 u32 32) u76 76)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5006 u14 14),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u7 Z1139 7),Z5964,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R Z6874 u104 104),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,Z3707⟩,⟨⟨(R u7 Z317 7),(R (R Z5287 u22 22) u109 109),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1442 u84 84) u90 90),Z6178,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2735,(R (R Z7135 u28 28) u116 116),Z2735,Z2735⟩,(R (R (R Z3994 u29 29) u76 76) u93 93)⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R (R (R Z5551 u29 29) u93 93) u107 107) u109 109),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R u100 Z1853 100),Z6406,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u121 Z2964 121),(R (R Z7528 u28 28) u47 47),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R Z4623 u109 109)⟩,⟨⟨Z859,Z5741,Z859,Z859⟩,⟨(R u121 Z2119 121),(R Z6668 u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3388,(R (R (R Z7766 u28 28) u47 47) u116 116),Z3388,Z3388⟩,(R (R Z4864 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5026 u14 14) u107 107),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u71 Z1175 71),(R Z6010 u104 104),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2548 121),Z6895,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3758⟩,⟨⟨Z334,(R (R (R Z5427 u29 29) u93 93) u117 117),Z334,Z334⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R Z6236 u80 80),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R u63 Z2834 63),(R Z7212 u47 47),(R u63 Z2834 63),(R u63 Z2834 63)⟩,(R (R (R Z4197 u22 22) u29 29) u93 93)⟩,⟨⟨(R (R Z623 u14 14) u29 29),(R (R (R Z5573 u29 29) u93 93) u117 117),(R (R Z623 u14 14) u29 29),(R (R Z623 u14 14) u29 29)⟩,⟨(R Z1920 u117 117),Z6472,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z3048 121),(R Z7588 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R (R Z4746 u14 14) u76 76)⟩,⟨⟨Z943,(R Z5765 u109 109),Z943,Z943⟩,⟨Z2183,(R Z6729 u116 116),Z2183,Z2183⟩,⟨Z3472,(R Z7851 u116 116),Z3472,Z3472⟩,(R (R Z4885 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5219 u22 22),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1235,Z6056,Z1235,Z1235⟩,⟨Z2614,(R (R Z7034 u47 47) u116 116),Z2614,Z2614⟩,Z3805⟩,⟨⟨(R u1 Z392 1),(R Z5478 u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1712,(R Z6300 u80 80),Z1712,Z1712⟩,⟨Z2897,(R (R Z7290 u47 47) u116 116),Z2897,Z2897⟩,Z4346⟩,⟨⟨Z705,(R (R Z5619 u32 32) u107 107),Z705,Z705⟩,⟨(R Z1972 u104 104),(R Z6534 u28 28),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u126 Z3204 126),(R (R Z7624 u47 47) u104 104),(R u126 Z3204 126),(R u126 Z3204 126)⟩,(R Z4807 u76 76)⟩,⟨⟨(R u20 Z983 20),(R Z5797 u107 107),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z2248,(R Z6761 u47 47),Z2248,Z2248⟩,Z3551,(R (R Z4930 u14 14) u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4974 u14 14) u29 29) u93 93),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1115,Z5844,Z1115,Z1115⟩,⟨(R u126 Z2391 126),(R Z6829 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3645⟩,⟨⟨(R (R Z268 u14 14) u22 22),(R Z5266 u22 22),(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨Z1377,Z6120,Z1377,Z1377⟩,⟨(R Z2664 u116 116),(R Z7092 u47 47),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3880⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z5532 u29 29) u93 93),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1765,Z6368,Z1765,Z1765⟩,⟨(R u121 Z2952 121),(R (R (R Z7481 u80 80) u104 104) u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R Z4434 u32 32) u107 107)⟩,⟨⟨Z811,(R Z5713 u117 117),Z811,Z811⟩,⟨Z2044,(R Z6594 u116 116),Z2044,Z2044⟩,⟨Z3355,(R Z7742 u28 28),Z3355,Z3355⟩,(R (R Z4850 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5012 u14 14) u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1146 7),Z5976,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2503 u80 80) u128 128),(R Z6883 u116 116),(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,Z3713⟩,⟨⟨(R u71 Z321 71),(R Z5300 u22 22),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1553,Z6192,Z1553,Z1553⟩,⟨(R u126 Z2809 126),(R (R Z7165 u104 104) u116 116),(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R (R Z4018 u76 76) u109 109)⟩,⟨⟨Z548,(R (R (R Z5556 u29 29) u93 93) u107 107),Z548,Z548⟩,⟨(R (R (R u100 Z1867 100) u104 104) u116 116),Z6416,(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116)⟩,⟨Z3018,(R Z7544 u116 116),Z3018,Z3018⟩,Z4702⟩,⟨⟨Z897,(R Z5748 u117 117),Z897,Z897⟩,⟨Z2151,(R (R Z6684 u104 104) u116 116),Z2151,Z2151⟩,⟨Z3417,(R (R Z7825 u104 104) u116 116),Z3417,Z3417⟩,(R (R Z4869 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5036 u14 14),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u20 Z1201 20),(R Z6022 u116 116),(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6899 u116 116),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3763⟩,⟨⟨(R u7 Z339 7),(R Z5455 u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u1 Z1666 1),Z6252,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2857,(R Z7224 u47 47),Z2857,Z2857⟩,(R Z4236 u22 22)⟩,⟨⟨(R Z647 u109 109),(R (R Z5578 u29 29) u93 93),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1924,Z6492,Z1924,Z1924⟩,⟨(R (R Z3092 u58 58) u64 64),(R (R Z7592 u28 28) u104 104),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩,(R (R (R (R Z4770 u22 22) u29 29) u76 76) u93 93)⟩,⟨⟨(R Z964 u84 84),Z5771,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2188,Z6735,Z2188,Z2188⟩,Z3503,(R (R Z4890 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R (R Z5226 u22 22) u29 29) u93 93) u107 107),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u121 Z1277 121),Z6076,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2625,(R Z7048 u104 104),Z2625,Z2625⟩,Z3829⟩,⟨⟨(R u65 Z421 65),Z5488,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u100 Z1739 100),(R (R Z6312 u28 28) u80 80),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R (R Z2904 u54 54) u64 64),(R (R Z7360 u28 28) u116 116),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩,(R (R (R Z4371 u29 29) u32 32) u93 93)⟩,⟨⟨(R u7 Z716 7),(R (R Z5626 u32 32) u109 109),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1976 u104 104),(R Z6544 u28 28),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R Z7630 u47 47) u116 116),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩,(R (R (R Z4815 u29 29) u76 76) u93 93)⟩,⟨⟨(R (R u20 Z994 20) u28 28),(R (R Z5803 u107 107) u117 117),(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨Z2255,(R Z6782 u80 80),Z2255,Z2255⟩,Z3570,(R Z4955 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4981 u14 14) u32 32),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1124 u94 94),Z5860,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R (R (R Z2448 u107 107) u109 109) u127 127),(R (R Z6843 u28 28) u104 104),(R (R (R Z2448 u107 107) u109 109) u127 127),(R (R (R Z2448 u107 107) u109 109) u127 127)⟩,Z3663⟩,⟨⟨Z291,(R Z5274 u22 22),Z291,Z291⟩,⟨Z1388,Z6144,Z1388,Z1388⟩,⟨(R u20 Z2670 20),Z7103,(R u20 Z2670 20),(R u20 Z2670 20)⟩,Z3884⟩,⟨⟨Z500,(R (R Z5540 u29 29) u93 93),Z500,Z500⟩,⟨(R Z1788 u36 36),(R Z6382 u104 104),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u121 Z2956 121),Z7490,(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4548⟩,⟨⟨(R u65 Z843 65),(R Z5720 u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2054,Z6632,Z2054,Z2054⟩,⟨Z3375,(R (R Z7752 u28 28) u116 116),Z3375,Z3375⟩,(R Z4854 u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5017 u14 14) u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u71 Z1161 71),Z5986,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2507,Z6887,Z2507,Z2507⟩,Z3719⟩,⟨⟨(R u71 Z326 71),(R (R Z5307 u22 22) u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1601 u93 93) u127 127),Z6208,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u126 Z2816 126),(R Z7172 u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R (R Z4056 u14 14) u22 22)⟩,⟨⟨Z555,(R (R (R Z5563 u29 29) u93 93) u109 109),Z555,Z555⟩,⟨Z1879,(R Z6440 u47 47),Z1879,Z1879⟩,⟨(R u57 Z3022 57),(R Z7562 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R (R (R Z4737 u14 14) u29 29) u76 76) u93 93)⟩,⟨⟨(R Z913 u84 84),(R Z5755 u107 107),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z6702 u47 47) u116 116),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3430,(R Z7837 u47 47),Z3430,Z3430⟩,(R (R Z4873 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5043 u14 14) u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1217,Z6032,Z1217,Z1217⟩,⟨Z2596,(R Z6968 u47 47),Z2596,Z2596⟩,Z3780⟩,⟨⟨(R u7 Z343 7),Z5461,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u65 Z1694 65),Z6268,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2874 u117 117),(R Z7253 u28 28),(R Z2874 u117 117),(R Z2874 u117 117)⟩,(R Z4318 u32 32)⟩,⟨⟨Z683,(R Z5601 u32 32),Z683,Z683⟩,⟨Z1937,Z6508,Z1937,Z1937⟩,⟨Z3107,(R Z7596 u28 28),Z3107,Z3107⟩,(R (R Z4778 u22 22) u76 76)⟩,⟨⟨Z969,(R Z5779 u117 117),Z969,Z969⟩,⟨(R Z2210 u47 47),(R Z6745 u47 47),(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3515,(R Z4901 u76 76)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R (R Z5230 u22 22) u29 29) u93 93),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1341,(R Z6090 u47 47),Z1341,Z1341⟩,⟨Z2637,(R Z7068 u80 80),Z2637,Z2637⟩,Z3839⟩,⟨⟨(R u65 Z428 65),Z5500,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1746,(R Z6328 u80 80),Z1746,Z1746⟩,⟨(R (R Z2928 u104 104) u128 128),(R (R Z7408 u47 47) u80 80),(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩,(R (R (R Z4388 u29 29) u93 93) u107 107)⟩,⟨⟨(R u71 Z745 71),(R Z5633 u32 32),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u7 Z1987 7),(R Z6554 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3318,(R (R Z7685 u47 47) u116 116),Z3318,Z3318⟩,(R (R (R Z4819 u29 29) u76 76) u93 93)⟩,⟨⟨(R Z1046 u22 22),(R (R Z5811 u107 107) u117 117),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2280,(R (R Z6791 u80 80) u116 116),Z2280,Z2280⟩,Z3609,(R Z4959 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R (R Z4966 u14 14) u29 29) u32 32) u93 93),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5820 u109 109),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),(R Z6803 u47 47),(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,Z3632⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z5239 u22 22) u32 32) u109 109),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1368,Z6102,Z1368,Z1368⟩,⟨Z2657,(R (R Z7080 u80 80) u116 116),Z2657,Z2657⟩,Z3860⟩,⟨⟨(R u26 Z456 26),(R (R (R (R Z5513 u29 29) u32 32) u93 93) u109 109),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R u100 Z1753 100),(R (R Z6344 u80 80) u116 116),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u57 Z2945 57),(R (R Z7420 u47 47) u80 80),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4403 u29 29) u93 93)⟩,⟨⟨(R Z754 u80 80),(R Z5644 u32 32),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u71 Z2018 71),(R Z6568 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3328,(R (R Z7725 u104 104) u116 116),Z3328,Z3328⟩,(R (R (R Z4824 u29 29) u76 76) u93 93)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4988 u14 14) u32 32),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z1132 7),Z5956,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R (R Z2453 u107 107) u109 109) u127 127),(R Z6861 u116 116),(R (R (R Z2453 u107 107) u109 109) u127 127),(R (R (R Z2453 u107 107) u109 109) u127 127)⟩,Z3691⟩,⟨⟨Z296,(R (R (R Z5281 u22 22) u107 107) u117 117),Z296,Z296⟩,⟨Z1393,Z6168,Z1393,Z1393⟩,⟨(R u20 Z2679 20),(R (R Z7132 u28 28) u104 104),(R u20 Z2679 20),(R u20 Z2679 20)⟩,(R (R Z3974 u14 14) u76 76)⟩,⟨⟨Z531,(R (R (R Z5547 u29 29) u93 93) u117 117),Z531,Z531⟩,⟨(R Z1817 u107 107),(R Z6396 u116 116),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u121 Z2961 121),(R Z7512 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4606 u107 107) u117 117)⟩,⟨⟨(R u65 Z853 65),Z5735,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u57 Z2089 57),Z6652,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3384,(R (R Z7763 u28 28) u47 47),Z3384,Z3384⟩,(R Z4861 u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5023 u14 14) u107 107),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z1171 71),Z5998,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2541 121),Z6892,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3738⟩,⟨⟨(R u71 Z331 71),(R (R (R Z5423 u29 29) u93 93) u109 109),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1637,(R Z6226 u116 116),Z1637,Z1637⟩,⟨(R u63 Z2830 63),(R (R Z7200 u80 80) u116 116),(R u63 Z2830 63),(R u63 Z2830 63)⟩,(R Z4084 u14 14)⟩,⟨⟨(R Z570 u28 28),(R (R Z5569 u29 29) u93 93),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1897,(R Z6456 u28 28),Z1897,Z1897⟩,⟨(R u57 Z3033 57),(R Z7585 u47 47),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R (R Z4743 u14 14) u76 76) u109 109)⟩,⟨⟨(R u20 Z921 20),(R Z5762 u109 109),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨Z2171,Z6713,Z2171,Z2171⟩,⟨Z3469,(R Z7845 u104 104),Z3469,Z3469⟩,(R (R Z4880 u76 76) u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5213 u22 22) u107 107),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1229 u84 84),Z6046,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2611,(R (R Z6999 u28 28) u116 116),Z2611,Z2611⟩,Z3787⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R Z5474 u107 107),(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨(R u65 Z1703 65),Z6292,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2884,(R (R Z7285 u104 104) u116 116),Z2884,Z2884⟩,(R Z4334 u107 107)⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R (R Z5613 u32 32) u117 117),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1968,(R Z6526 u116 116),Z1968,Z1968⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z7621 u116 116),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩,(R Z4803 u76 76)⟩,⟨⟨(R u20 Z977 20),(R (R Z5791 u107 107) u109 109),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z2243,Z6753,Z2243,Z2243⟩,Z3525,(R (R Z4927 u14 14) u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R (R Z4971 u14 14) u29 29) u93 93) u109 109),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1106,Z5838,Z1106,Z1106⟩,⟨(R u126 Z2386 126),Z6814,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3641⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5245 u22 22) u32 32),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1374,(R Z6112 u80 80),Z1374,Z1374⟩,⟨(R Z2661 u116 116),Z7088,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3866⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R (R (R Z5517 u29 29) u32 32) u93 93) u117 117),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1757,Z6360,Z1757,Z1757⟩,⟨(R u121 Z2949 121),(R (R (R Z7450 u28 28) u47 47) u80 80),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z4414 u29 29) u93 93)⟩,⟨⟨(R Z780 u14 14),Z5710,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u71 Z2023 71),(R Z6584 u104 104),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3351,(R (R Z7730 u47 47) u116 116),Z3351,Z3351⟩,(R (R Z4832 u32 32) u76 76)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5007 u14 14),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u7 Z1141 7),Z5968,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R Z6878 u47 47),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,Z3708⟩,⟨⟨(R u71 Z318 71),(R (R Z5289 u22 22) u109 109),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z6180,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7146,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R (R (R Z3995 u29 29) u76 76) u93 93)⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R (R Z5552 u29 29) u93 93) u107 107),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R u100 Z1859 100),Z6408,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7529 u28 28) u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4630 u109 109)⟩,⟨⟨Z864,Z5744,Z864,Z864⟩,⟨(R (R Z2131 u107 107) u109 109),Z6672,(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨Z3390,(R (R Z7768 u28 28) u116 116),Z3390,Z3390⟩,(R Z4865 u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5031 u14 14) u109 109),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1177,(R Z6012 u104 104),Z1177,Z1177⟩,⟨(R Z2556 u117 117),(R Z6896 u104 104),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3759⟩,⟨⟨(R u7 Z335 7),(R (R Z5428 u29 29) u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),Z6240,(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨(R u63 Z2836 63),(R Z7213 u116 116),(R u63 Z2836 63),(R u63 Z2836 63)⟩,(R (R (R Z4200 u22 22) u29 29) u93 93)⟩,⟨⟨(R Z625 u29 29),(R (R Z5574 u29 29) u93 93),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z6476 u104 104),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u121 Z3059 121),(R Z7589 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R (R (R Z4747 u14 14) u76 76) u117 117)⟩,⟨⟨Z954,Z5768,Z954,Z954⟩,⟨Z2185,Z6731,Z2185,Z2185⟩,⟨Z3475,(R (R Z7852 u47 47) u116 116),Z3475,Z3475⟩,(R Z4886 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R (R Z5222 u22 22) u29 29) u32 32) u93 93),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z6062 u28 28),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2619,(R Z7038 u80 80),Z2619,Z2619⟩,Z3806⟩,⟨⟨(R u1 Z398 1),(R Z5482 u109 109),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1729,(R Z6304 u80 80),Z1729,Z1729⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z7292 u116 116),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,Z4350⟩,⟨⟨(R u7 Z707 7),(R (R Z5620 u32 32) u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1973 u104 104),(R Z6536 u28 28),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u126 Z3205 126),(R (R Z7625 u104 104) u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R Z4808 u76 76)⟩,⟨⟨(R u20 Z986 20),(R Z5799 u107 107),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z2249,(R Z6762 u116 116),Z2249,Z2249⟩,Z3564,(R (R Z4931 u14 14) u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R (R Z4975 u14 14) u29 29) u93 93) u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1118,(R Z5847 u117 117),Z1118,Z1118⟩,⟨(R u126 Z2393 126),Z6835,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3647⟩,⟨⟨(R Z269 u14 14),(R (R Z5268 u22 22) u107 107),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1378,Z6124,Z1378,Z1378⟩,⟨Z2665,(R Z7093 u116 116),Z2665,Z2665⟩,Z3881⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z5536 u29 29) u93 93),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1779,Z6370,Z1779,Z1779⟩,⟨(R u121 Z2953 121),(R (R Z7483 u47 47) u80 80),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4450 u32 32)⟩,⟨⟨(R u1 Z817 1),Z5714,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z2050,(R Z6596 u116 116),Z2050,Z2050⟩,⟨Z3359,(R (R Z7745 u28 28) u47 47),Z3359,Z3359⟩,(R (R Z4851 u76 76) u109 109)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5013 u14 14) u109 109),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u7 Z1148 7),Z5978,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R (R Z2504 u80 80) u104 104) u128 128),Z6884,(R (R (R Z2504 u80 80) u104 104) u128 128),(R (R (R Z2504 u80 80) u104 104) u128 128)⟩,Z3715⟩,⟨⟨(R u71 Z322 71),(R Z5301 u22 22),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1574 u29 29) u32 32),(R Z6194 u28 28),(R (R Z1574 u29 29) u32 32),(R (R Z1574 u29 29) u32 32)⟩,⟨(R u126 Z2812 126),(R Z7167 u47 47),(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R Z4023 u76 76)⟩,⟨⟨Z550,(R (R (R Z5557 u29 29) u93 93) u107 107),Z550,Z550⟩,⟨(R (R (R u100 Z1869 100) u104 104) u116 116),Z6424,(R (R (R u100 Z1869 100) u104 104) u116 116),(R (R (R u100 Z1869 100) u104 104) u116 116)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R (R Z7558 u47 47) u104 104),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,(R Z4716 u117 117)⟩,⟨⟨Z909,Z5750,Z909,Z909⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6688 u104 104),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3422,(R Z7827 u47 47),Z3422,Z3422⟩,(R (R Z4870 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5037 u14 14),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1206 u22 22) u32 32),(R Z6024 u116 116),(R (R Z1206 u22 22) u32 32),(R (R Z1206 u22 22) u32 32)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6900,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3775⟩,⟨⟨(R u7 Z340 7),Z5457,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u1 Z1672 1),(R Z6256 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2858,(R Z7225 u116 116),Z2858,Z2858⟩,(R Z4244 u22 22)⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R (R (R Z5581 u29 29) u93 93) u117 117),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨Z1925,(R Z6494 u28 28),Z1925,Z1925⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7593 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,(R (R Z4774 u22 22) u76 76)⟩,⟨⟨(R Z966 u84 84),Z5772,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2191,Z6737,Z2191,Z2191⟩,Z3505,(R Z4891 u76 76)⟩⟩,⟨⟨⟨Z141,(R (R (R (R Z5227 u22 22) u29 29) u93 93) u109 109),Z141,Z141⟩,⟨(R u30 (R u26 Z1294 26) 30),Z6078,(R u30 (R u26 Z1294 26) 30),(R u30 (R u26 Z1294 26) 30)⟩,⟨Z2632,Z7049,Z2632,Z2632⟩,Z3830⟩,⟨⟨(R u65 Z422 65),Z5489,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u100 Z1740 100),(R Z6316 u80 80),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2908,(R Z7398 u80 80),Z2908,Z2908⟩,(R (R Z4380 u29 29) u93 93)⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5628 u32 32) u109 109) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1977,(R Z6548 u28 28),Z1977,Z1977⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7631 u47 47),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,(R (R (R Z4816 u29 29) u76 76) u93 93)⟩,⟨⟨(R (R u20 Z995 20) u28 28),(R Z5804 u107 107),(R (R u20 Z995 20) u28 28),(R (R u20 Z995 20) u28 28)⟩,⟨Z2258,(R (R Z6783 u28 28) u80 80),Z2258,Z2258⟩,Z3572,(R Z4956 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4982 u14 14) u32 32) u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1126 u94 94),(R Z5864 u117 117),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R (R Z2449 u107 107) u109 109),(R Z6844 u28 28),(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,Z3665⟩,⟨⟨Z292,(R (R (R Z5277 u22 22) u107 107) u109 109),Z292,Z292⟩,⟨Z1389,Z6148,Z1389,Z1389⟩,⟨Z2671,(R Z7104 u47 47),Z2671,Z2671⟩,Z3885⟩,⟨⟨Z503,(R (R (R Z5542 u29 29) u93 93) u107 107),Z503,Z503⟩,⟨(R Z1790 u36 36),(R Z6384 u104 104),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u121 Z2957 121),(R Z7491 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4554 u107 107)⟩,⟨⟨(R u65 Z845 65),(R Z5722 u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z2055 u36 36),(R Z6636 u104 104),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z3376,(R Z7753 u28 28),Z3376,Z3376⟩,(R (R Z4855 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5018 u14 14),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u71 Z1163 71),Z5988,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2509 57),Z6888,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3722⟩,⟨⟨(R u71 Z327 71),(R (R Z5308 u22 22) u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1602 u93 93) u127 127),Z6212,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u126 Z2818 126),(R Z7188 u80 80),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4062 u14 14)⟩,⟨⟨Z557,(R (R (R Z5564 u29 29) u93 93) u109 109),Z557,Z557⟩,⟨Z1885,(R Z6442 u116 116),Z1885,Z1885⟩,⟨(R u63 (R u57 Z3029 57) 63),(R (R Z7564 u47 47) u116 116),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,(R (R (R Z4738 u14 14) u32 32) u76 76)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5756 u107 107),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R Z2162 u46 46) u58 58),(R (R Z6704 u47 47) u116 116),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3439,(R (R Z7840 u47 47) u116 116),Z3439,Z3439⟩,(R (R Z4874 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5044 u14 14),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1222,Z6036,Z1222,Z1222⟩,⟨Z2605,(R Z6969 u116 116),Z2605,Z2605⟩,Z3782⟩,⟨⟨(R u7 Z344 7),(R Z5464 u107 107),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u65 Z1695 65),Z6272,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2875 u117 117) u127 127),(R (R Z7254 u28 28) u47 47),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,Z4326⟩,⟨⟨Z687,(R Z5603 u32 32),Z687,Z687⟩,⟨(R (R Z1945 u46 46) u54 54),Z6512,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R Z3118 u116 116) u128 128),Z7612,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩,(R (R Z4779 u22 22) u76 76)⟩,⟨⟨(R u20 Z971 20),Z5780,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R Z2212 u47 47),(R Z6746 u116 116),(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3517,(R (R Z4922 u14 14) u22 22)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R (R (R Z5231 u22 22) u29 29) u93 93) u117 117),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1358,(R Z6092 u47 47),Z1358,Z1358⟩,⟨Z2651,(R Z7069 u80 80),Z2651,Z2651⟩,Z3840⟩,⟨⟨(R u65 Z430 65),(R Z5503 u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u100 Z1749 100),(R (R Z6332 u80 80) u104 104),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R Z7409 u80 80) u116 116),(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩,(R (R (R Z4391 u29 29) u93 93) u109 109)⟩,⟨⟨(R u71 Z746 71),(R (R Z5634 u32 32) u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u7 Z1990 7),(R (R Z6558 u28 28) u47 47),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3319,(R (R Z7695 u28 28) u116 116),Z3319,Z3319⟩,(R (R (R Z4820 u29 29) u76 76) u93 93)⟩,⟨⟨(R (R Z1047 u22 22) u29 29),(R Z5814 u107 107),(R (R Z1047 u22 22) u29 29),(R (R Z1047 u22 22) u29 29)⟩,⟨(R u100 Z2282 100),Z6793,(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3610,(R Z4960 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4968 u14 14) u29 29) u93 93),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z5828 u109 109) u117 117),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),(R Z6804 u116 116),(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,Z3633⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5241 u22 22) u32 32),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1369,Z6104,Z1369,Z1369⟩,⟨Z2658,Z7082,Z2658,Z2658⟩,Z3861⟩,⟨⟨(R Z462 u14 14),(R (R (R Z5514 u29 29) u32 32) u93 93),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u100 Z1754 100),(R Z6348 u80 80),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u57 Z2946 57),(R (R Z7421 u80 80) u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R (R Z4405 u29 29) u93 93) u117 117)⟩,⟨⟨Z765,(R (R Z5647 u32 32) u117 117),Z765,Z765⟩,⟨(R u71 Z2019 71),Z6572,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3335,(R Z7727 u47 47),Z3335,Z3335⟩,(R (R Z4827 u32 32) u76 76)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z5002 u14 14),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u7 Z1135 7),Z5958,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2454,(R Z6866 u47 47),Z2454,Z2454⟩,Z3692⟩,⟨⟨Z297,(R (R Z5282 u22 22) u107 107),Z297,Z297⟩,⟨Z1427,Z6172,Z1427,Z1427⟩,⟨(R u20 Z2681 20),(R Z7133 u28 28),(R u20 Z2681 20),(R u20 Z2681 20)⟩,(R (R Z3976 u14 14) u76 76)⟩,⟨⟨(R Z540 u76 76),(R (R Z5548 u29 29) u93 93),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u100 Z1846 100),Z6400,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u121 Z2962 121),(R Z7520 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4610 u107 107)⟩,⟨⟨(R u65 Z854 65),Z5738,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u57 Z2095 57),(R Z6656 u104 104),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3385,(R (R Z7764 u28 28) u116 116),Z3385,Z3385⟩,(R Z4862 u76 76)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5024 u14 14) u107 107),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u71 Z1172 71),Z6004,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2542 121),Z6893,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3739⟩,⟨⟨(R u71 Z332 71),(R (R Z5424 u29 29) u93 93),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z6228 u116 116),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2831,(R Z7205 u28 28),Z2831,Z2831⟩,(R (R Z4105 u14 14) u117 117)⟩,⟨⟨Z599,(R (R Z5570 u29 29) u93 93),Z599,Z599⟩,⟨Z1898,Z6460,Z1898,Z1898⟩,⟨(R u57 Z3034 57),(R Z7586 u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R (R Z4744 u14 14) u76 76)⟩,⟨⟨(R u20 Z924 20),(R Z5763 u109 109),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z2177,Z6718,Z2177,Z2177⟩,⟨Z3470,(R (R (R Z7846 u47 47) u104 104) u116 116),Z3470,Z3470⟩,(R Z4883 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5216 u22 22),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1231 u84 84),Z6048,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R Z2612 u116 116),(R Z7031 u47 47),(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3789⟩,⟨⟨Z387,(R Z5476 u107 107),Z387,Z387⟩,⟨(R u65 Z1704 65),(R Z6294 u80 80),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2885,(R Z7287 u47 47),Z2885,Z2885⟩,(R Z4338 u109 109)⟩,⟨⟨(R Z703 u94 94),(R Z5614 u32 32),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1969,(R Z6528 u116 116),Z1969,Z1969⟩,⟨(R u126 Z3197 126),Z7622,(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R (R Z4804 u76 76) u107 107)⟩,⟨⟨(R u20 Z980 20),(R (R Z5793 u107 107) u109 109),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z2245,(R Z6754 u28 28),Z2245,Z2245⟩,Z3547,(R (R (R Z4928 u14 14) u22 22) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z4972 u14 14) u29 29) u93 93),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1108,Z5840,Z1108,Z1108⟩,⟨(R u126 Z2388 126),(R Z6815 u47 47),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3642⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5263 u22 22),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1375,Z6114,Z1375,Z1375⟩,⟨(R Z2662 u116 116),(R Z7090 u104 104),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3868⟩,⟨⟨(R Z488 u76 76),(R (R (R Z5518 u29 29) u32 32) u93 93),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1758,(R Z6362 u28 28),Z1758,Z1758⟩,⟨(R u121 Z2950 121),(R (R (R Z7451 u28 28) u80 80) u116 116),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R (R Z4415 u29 29) u93 93)⟩,⟨⟨(R (R Z782 u14 14) u32 32),Z5711,(R (R Z782 u14 14) u32 32),(R (R Z782 u14 14) u32 32)⟩,⟨(R Z2024 u104 104),Z6588,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3352,(R Z7737 u28 28),Z3352,Z3352⟩,(R (R Z4835 u32 32) u76 76)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5008 u14 14) u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1143 7),(R Z5972 u80 80),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2481,(R Z6879 u116 116),Z2481,Z2481⟩,Z3710⟩,⟨⟨(R u71 Z319 71),(R (R Z5290 u22 22) u109 109),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1445 u76 76) u84 84),Z6184,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7147 u104 104),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R Z4010 u76 76)⟩,⟨⟨(R Z545 u107 107),(R (R (R Z5554 u29 29) u93 93) u107 107),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R (R u100 Z1865 100) u104 104) u116 116),(R Z6410 u28 28),(R (R (R u100 Z1865 100) u104 104) u116 116),(R (R (R u100 Z1865 100) u104 104) u116 116)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7535,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R (R Z4634 u109 109) u117 117)⟩,⟨⟨(R u26 Z873 26),Z5745,(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z2136,(R (R Z6680 u47 47) u104 104),Z2136,Z2136⟩,⟨Z3413,(R Z7821 u116 116),Z3413,Z3413⟩,(R Z4866 u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z5032 u14 14) u109 109) u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1182,Z6016,Z1182,Z1182⟩,⟨Z2560,Z6897,Z2560,Z2560⟩,Z3760⟩,⟨⟨(R u7 Z336 7),(R (R Z5435 u32 32) u109 109),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1659,Z6244,Z1659,Z1659⟩,⟨(R u63 Z2839 63),(R Z7217 u28 28),(R u63 Z2839 63),(R u63 Z2839 63)⟩,(R (R Z4218 u22 22) u107 107)⟩,⟨⟨Z626,(R (R Z5575 u29 29) u93 93),Z626,Z626⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z6484 u47 47),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R (R Z3069 u107 107) u127 127),(R Z7590 u28 28),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩,(R (R Z4748 u14 14) u76 76)⟩,⟨⟨Z958,Z5769,Z958,Z958⟩,⟨Z2186,(R Z6733 u80 80),Z2186,Z2186⟩,Z3498,(R Z4887 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z5224 u22 22) u29 29) u93 93),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u57 (R u26 Z1244 26) 57),Z6068,(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨Z2620,Z7039,Z2620,Z2620⟩,Z3823⟩,⟨⟨(R u65 Z415 65),(R Z5483 u109 109),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1734 u36 36),(R Z6308 u80 80),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z7322 u28 28),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,Z4358⟩,⟨⟨(R u7 Z710 7),(R (R Z5622 u32 32) u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1974 u104 104),(R Z6538 u28 28),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u126 Z3207 126),(R Z7627 u47 47),(R u126 Z3207 126),(R u126 Z3207 126)⟩,(R Z4810 u76 76)⟩,⟨⟨(R u20 Z989 20),(R Z5800 u107 107),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z2252,(R Z6779 u80 80),Z2252,Z2252⟩,Z3568,(R (R Z4934 u14 14) u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4976 u14 14) u29 29) u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1121,Z5854,Z1121,Z1121⟩,⟨(R u126 Z2394 126),(R Z6836 u47 47),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3651⟩,⟨⟨Z287,(R Z5270 u22 22),Z287,Z287⟩,⟨Z1381,Z6128,Z1381,Z1381⟩,⟨Z2667,Z7096,Z2667,Z2667⟩,Z3882⟩,⟨⟨Z493,(R (R Z5537 u29 29) u93 93),Z493,Z493⟩,⟨Z1782,Z6376,Z1782,Z1782⟩,⟨(R u121 Z2954 121),(R (R Z7484 u80 80) u116 116),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4462 u32 32)⟩,⟨⟨(R u1 Z823 1),(R (R Z5717 u107 107) u109 109),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z2052 u36 36),Z6600,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z3372,(R (R Z7746 u28 28) u116 116),Z3372,Z3372⟩,(R Z4852 u76 76)⟩⟩,⟨⟨⟨Z35,(R Z5015 u14 14),Z35,Z35⟩,⟨(R u7 Z1149 7),Z5980,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R (R Z2505 u80 80) u104 104) u128 128),Z6885,(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R (R Z2505 u80 80) u104 104) u128 128)⟩,Z3716⟩,⟨⟨(R u71 Z324 71),(R (R Z5303 u22 22) u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1584,(R Z6196 u28 28),Z1584,Z1584⟩,⟨(R u126 Z2813 126),(R Z7168 u116 116),(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R Z4038 u76 76)⟩,⟨⟨Z551,(R (R (R Z5561 u29 29) u93 93) u109 109),Z551,Z551⟩,⟨(R (R (R u100 Z1870 100) u104 104) u116 116),Z6428,(R (R (R u100 Z1870 100) u104 104) u116 116),(R (R (R u100 Z1870 100) u104 104) u116 116)⟩,⟨(R u57 Z3020 57),(R (R Z7559 u104 104) u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R (R Z4734 u14 14) u22 22) u76 76)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5753 u107 107) u109 109),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z6694 u116 116),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3425,(R (R Z7830 u47 47) u116 116),Z3425,Z3425⟩,(R (R Z4871 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5038 u14 14) u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1210,Z6028,Z1210,Z1210⟩,⟨(R (R Z2585 u54 54) u58 58),Z6960,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3776⟩,⟨⟨(R u7 Z341 7),Z5458,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u65 Z1689 65),Z6260,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2872 u117 117) u127 127),Z7244,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,(R Z4248 u22 22)⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R (R (R Z5582 u29 29) u93 93) u117 117),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨Z1928,(R Z6496 u28 28),Z1928,Z1928⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z7594 u28 28) u47 47),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,(R (R (R Z4775 u22 22) u76 76) u107 107)⟩,⟨⟨(R Z967 u84 84),(R Z5775 u117 117),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2198,(R Z6738 u28 28),Z2198,Z2198⟩,Z3509,(R (R Z4894 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u20 Z155 20),(R (R (R Z5228 u22 22) u29 29) u93 93),(R u20 Z155 20),(R u20 Z155 20)⟩,⟨(R u30 (R u26 Z1305 26) 30),(R Z6082 u104 104),(R u30 (R u26 Z1305 26) 30),(R u30 (R u26 Z1305 26) 30)⟩,⟨Z2634,(R Z7050 u47 47),Z2634,Z2634⟩,Z3833⟩,⟨⟨(R u65 Z424 65),(R Z5490 u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u100 Z1741 100),(R Z6318 u80 80),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R Z7401 u28 28) u80 80),(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩,(R (R Z4384 u29 29) u93 93)⟩,⟨⟨(R u7 Z722 7),(R (R Z5629 u32 32) u109 109),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u7 Z1981 7),(R (R Z6550 u28 28) u104 104),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R Z7632 u116 116),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩,(R (R (R (R Z4817 u29 29) u76 76) u93 93) u107 107)⟩,⟨⟨Z1023,(R (R Z5807 u107 107) u117 117),Z1023,Z1023⟩,⟨Z2261,(R Z6789 u80 80),Z2261,Z2261⟩,Z3574,(R (R Z4957 u14 14) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4985 u14 14) u32 32),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1127 u94 94),Z5866,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R (R (R Z2450 u107 107) u109 109) u127 127),(R (R Z6845 u28 28) u47 47),(R (R (R Z2450 u107 107) u109 109) u127 127),(R (R (R Z2450 u107 107) u109 109) u127 127)⟩,Z3675⟩,⟨⟨Z293,(R (R Z5278 u22 22) u107 107),Z293,Z293⟩,⟨Z1390,(R Z6160 u47 47),Z1390,Z1390⟩,⟨(R u20 Z2673 20),(R Z7105 u116 116),(R u20 Z2673 20),(R u20 Z2673 20)⟩,(R (R Z3918 u29 29) u93 93)⟩,⟨⟨Z514,(R (R (R Z5543 u29 29) u93 93) u109 109),Z514,Z514⟩,⟨(R u100 Z1792 100),Z6386,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R u121 Z2958 121),Z7497,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4555 u107 107)⟩,⟨⟨(R u65 Z847 65),(R Z5727 u109 109),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z2056 u36 36),(R Z6644 u47 47),(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨Z3378,(R (R Z7757 u28 28) u116 116),Z3378,Z3378⟩,(R Z4856 u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5019 u14 14),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z1165 71),(R Z5990 u28 28),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2512 57),Z6889,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3733⟩,⟨⟨(R u71 Z328 71),(R (R (R Z5418 u29 29) u32 32) u93 93),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z6216 u104 104),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2825,(R (R Z7192 u28 28) u80 80),Z2825,Z2825⟩,(R (R (R Z4066 u14 14) u29 29) u93 93)⟩,⟨⟨Z559,(R (R Z5566 u29 29) u93 93),Z559,Z559⟩,⟨Z1888,(R Z6444 u116 116),Z1888,Z1888⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7566 u116 116),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩,(R (R Z4740 u14 14) u76 76)⟩,⟨⟨(R Z915 u90 90),(R (R Z5757 u107 107) u117 117),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z2163,(R Z6708 u47 47),Z2163,Z2163⟩,⟨Z3443,(R Z7842 u116 116),Z3443,Z3443⟩,(R (R Z4876 u76 76) u109 109)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5048 u14 14),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1223,Z6040,Z1223,Z1223⟩,⟨(R Z2607 u116 116),(R Z6990 u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3783⟩,⟨⟨(R u71 Z361 71),(R Z5469 u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u65 Z1698 65),(R Z6276 u104 104),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2876 u127 127),(R (R Z7255 u28 28) u116 116),(R Z2876 u127 127),(R Z2876 u127 127)⟩,Z4328⟩,⟨⟨Z696,(R (R Z5604 u32 32) u117 117),Z696,Z696⟩,⟨Z1957,(R Z6516 u104 104),Z1957,Z1957⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z7615 u47 47),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩,(R (R (R Z4780 u22 22) u76 76) u117 117)⟩,⟨⟨(R u20 Z973 20),(R Z5783 u117 117),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z2213,(R Z6749 u80 80),Z2213,Z2213⟩,Z3519,(R (R (R (R Z4923 u14 14) u22 22) u29 29) u93 93)⟩⟩,⟨⟨⟨Z194,(R (R (R Z5232 u22 22) u29 29) u93 93),Z194,Z194⟩,⟨(R Z1363 u28 28),(R Z6094 u116 116),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2652,(R (R Z7072 u28 28) u80 80),Z2652,Z2652⟩,Z3854⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5510 u29 29) u32 32) u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u100 Z1750 100),(R Z6336 u80 80),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),(R Z7412 u80 80),(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩,(R (R (R Z4392 u29 29) u93 93) u109 109)⟩,⟨⟨(R u71 Z748 71),(R Z5635 u32 32),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u7 Z1993 7),(R (R Z6560 u28 28) u47 47),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3320,(R Z7715 u47 47),Z3320,Z3320⟩,(R (R (R Z4821 u29 29) u76 76) u93 93)⟩,⟨⟨(R Z1049 u29 29),(R Z5817 u109 109),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u100 Z2285 100),Z6795,(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3611,(R Z4961 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4969 u14 14) u29 29) u93 93),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1103,(R Z5829 u109 109),Z1103,Z1103⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),Z6807,(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,Z3635⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5242 u22 22) u32 32),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1372,Z6108,Z1372,Z1372⟩,⟨Z2659,Z7084,Z2659,Z2659⟩,Z3862⟩,⟨⟨Z473,(R (R (R Z5515 u29 29) u32 32) u93 93),Z473,Z473⟩,⟨Z1755,Z6352,Z1755,Z1755⟩,⟨(R u57 Z2947 57),(R (R Z7442 u80 80) u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R (R Z4406 u29 29) u93 93) u117 117)⟩,⟨⟨Z776,(R Z5708 u107 107),Z776,Z776⟩,⟨(R u71 Z2021 71),Z6576,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3337,(R Z7728 u116 116),Z3337,Z3337⟩,(R (R (R Z4830 u32 32) u76 76) u109 109)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z5003 u14 14) u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u7 Z1137 7),Z5960,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2472,Z6870,Z2472,Z2472⟩,Z3696⟩,⟨⟨Z298,(R (R Z5286 u22 22) u109 109),Z298,Z298⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z6176 u80 80),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u20 Z2684 20),(R (R Z7134 u28 28) u47 47),(R u20 Z2684 20),(R u20 Z2684 20)⟩,(R Z3990 u76 76)⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z5549 u29 29) u93 93),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u100 Z1848 100),Z6404,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u121 Z2963 121),(R Z7527 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4614 u107 107)⟩,⟨⟨(R u65 Z856 65),Z5740,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u121 Z2117 121),(R Z6664 u47 47),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3386,(R Z7765 u28 28),Z3386,Z3386⟩,(R Z4863 u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z5025 u14 14) u107 107) u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u71 Z1174 71),Z6008,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2547 121),Z6894,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3756⟩,⟨⟨(R u71 Z333 71),(R (R Z5426 u29 29) u93 93),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),Z6232,(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨(R u63 Z2833 63),Z7211,(R u63 Z2833 63),(R u63 Z2833 63)⟩,(R Z4194 u22 22)⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R (R Z5572 u29 29) u93 93),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨(R Z1919 u109 109),Z6468,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u121 Z3046 121),Z7587,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R (R Z4745 u14 14) u76 76)⟩,⟨⟨(R u20 Z926 20),(R (R Z5764 u109 109) u117 117),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z2180,Z6720,Z2180,Z2180⟩,⟨Z3471,(R (R Z7849 u47 47) u116 116),Z3471,Z3471⟩,(R Z4884 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5218 u22 22) u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1233 u84 84),Z6052,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2613,(R Z7032 u116 116),Z2613,Z2613⟩,Z3803⟩,⟨⟨(R u1 Z389 1),(R (R Z5477 u107 107) u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1706,(R Z6296 u80 80),Z1706,Z1706⟩,⟨Z2888,(R Z7288 u116 116),Z2888,Z2888⟩,Z4343⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R (R (R Z5617 u32 32) u107 107) u109 109),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R Z1971 u104 104),Z6532,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u126 Z3198 126),(R Z7623 u104 104),(R u126 Z3198 126),(R u126 Z3198 126)⟩,(R Z4806 u76 76)⟩,⟨⟨(R u20 Z982 20),(R Z5796 u107 107),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z2246,Z6760,Z2246,Z2246⟩,Z3550,(R (R (R Z4929 u14 14) u22 22) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4973 u14 14) u29 29) u93 93),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1114,(R Z5843 u117 117),Z1114,Z1114⟩,⟨(R u126 Z2390 126),(R Z6816 u116 116),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3644⟩,⟨⟨Z247,(R Z5265 u22 22),Z247,Z247⟩,⟨Z1376,Z6116,Z1376,Z1376⟩,⟨(R Z2663 u116 116),Z7091,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3875⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R (R Z5519 u29 29) u32 32) u93 93),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1763,(R Z6364 u28 28),Z1763,Z1763⟩,⟨(R u121 Z2951 121),(R (R Z7466 u80 80) u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4430 u32 32)⟩,⟨⟨(R Z783 u32 32),Z5712,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z2038,(R Z6592 u47 47),Z2038,Z2038⟩,⟨Z3353,(R (R Z7739 u28 28) u116 116),Z3353,Z3353⟩,(R Z4849 u76 76)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5009 u14 14),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1145 7),Z5974,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2501 u104 104) u128 128),(R (R Z6881 u47 47) u116 116),(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,Z3712⟩,⟨⟨(R u71 Z320 71),(R Z5292 u22 22),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z6188,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7158 u104 104),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R (R Z4014 u76 76) u107 107)⟩,⟨⟨Z547,(R (R (R (R Z5555 u29 29) u93 93) u107 107) u117 117),Z547,Z547⟩,⟨(R (R u100 Z1866 100) u104 104),(R Z6412 u28 28),(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7542,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4667⟩,⟨⟨(R u26 (R u20 Z879 20) 26),(R Z5747 u117 117),(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,⟨Z2145,(R (R Z6682 u104 104) u116 116),Z2145,Z2145⟩,⟨Z3415,Z7822,Z3415,Z3415⟩,(R (R (R Z4868 u76 76) u107 107) u109 109)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5033 u14 14) u109 109),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u20 Z1189 20),(R Z6020 u47 47),(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨Z2576,(R Z6898 u47 47),Z2576,Z2576⟩,Z3762⟩,⟨⟨(R u7 Z338 7),Z5454,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u1 Z1663 1),Z6248,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u63 Z2842 63),Z7223,(R u63 Z2842 63),(R u63 Z2842 63)⟩,(R Z4230 u22 22)⟩,⟨⟨(R Z646 u93 93),(R (R (R Z5577 u29 29) u93 93) u117 117),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z6488 u116 116),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨Z3071,(R Z7591 u28 28),Z3071,Z3071⟩,(R (R Z4749 u14 14) u76 76)⟩,⟨⟨Z961,(R Z5770 u117 117),Z961,Z961⟩,⟨Z2187,Z6734,Z2187,Z2187⟩,Z3501,(R Z4889 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z5225 u22 22) u29 29) u93 93),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u121 Z1276 121),Z6070,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2623,(R Z7043 u28 28),Z2623,Z2623⟩,Z3827⟩,⟨⟨(R u65 Z418 65),(R Z5485 u109 109),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1735 u36 36),(R (R Z6310 u28 28) u80 80),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z7358 u28 28),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,Z4362⟩,⟨⟨(R u7 Z713 7),(R (R Z5625 u32 32) u109 109),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1975,(R Z6542 u28 28),Z1975,Z1975⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),(R Z7628 u116 116),(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩,(R (R (R (R Z4813 u29 29) u32 32) u76 76) u93 93)⟩,⟨⟨(R (R u20 Z992 20) u28 28),(R Z5802 u107 107),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z2254,(R Z6780 u80 80),Z2254,Z2254⟩,Z3569,(R (R Z4935 u14 14) u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4977 u14 14) u29 29) u93 93),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1123 u94 94),Z5855,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2396 u109 109),(R Z6837 u116 116),(R Z2396 u109 109),(R Z2396 u109 109)⟩,Z3661⟩,⟨⟨Z288,(R Z5272 u22 22),Z288,Z288⟩,⟨Z1384,(R Z6130 u28 28),Z1384,Z1384⟩,⟨Z2668,(R Z7097 u28 28),Z2668,Z2668⟩,Z3883⟩,⟨⟨Z497,(R (R (R Z5538 u29 29) u93 93) u117 117),Z497,Z497⟩,⟨(R Z1787 u36 36),Z6380,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u121 Z2955 121),(R (R (R Z7486 u47 47) u80 80) u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4524 u109 109)⟩,⟨⟨(R u65 Z840 65),(R Z5719 u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z2053 u36 36),(R Z6622 u116 116),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z3373,(R (R Z7751 u28 28) u47 47),Z3373,Z3373⟩,(R Z4853 u76 76)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5016 u14 14),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z1158 71),Z5984,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R (R Z2506 u80 80) u104 104) u128 128),(R Z6886 u80 80),(R (R (R Z2506 u80 80) u104 104) u128 128),(R (R (R Z2506 u80 80) u104 104) u128 128)⟩,Z3718⟩,⟨⟨(R u71 Z325 71),(R Z5304 u22 22),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1585,Z6200,Z1585,Z1585⟩,⟨(R u126 Z2815 126),(R (R Z7170 u47 47) u116 116),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4042 u76 76)⟩,⟨⟨Z553,(R (R (R (R Z5562 u29 29) u93 93) u109 109) u117 117),Z553,Z553⟩,⟨Z1871,(R Z6432 u104 104),Z1871,Z1871⟩,⟨(R u57 Z3021 57),(R Z7561 u47 47),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R Z4736 u14 14) u76 76)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5754 u107 107),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z2160 u58 58),Z6700,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3427,(R Z7831 u47 47),Z3427,Z3427⟩,(R (R (R Z4872 u76 76) u107 107) u117 117)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5039 u14 14),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1212,Z6030,Z1212,Z1212⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z6961 u28 28),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3778⟩,⟨⟨(R u7 Z342 7),Z5459,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u65 Z1692 65),Z6264,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z7245 u47 47),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,(R (R Z4316 u29 29) u93 93)⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R (R Z5584 u29 29) u93 93),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨Z1931,Z6500,Z1931,Z1931⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R Z7595 u28 28) u116 116),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,(R (R Z4777 u22 22) u76 76)⟩,⟨⟨(R Z968 u84 84),Z5777,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2204,Z6744,Z2204,Z2204⟩,Z3512,(R Z4895 u76 76)⟩⟩,⟨⟨⟨(R u20 Z158 20),(R (R (R Z5229 u22 22) u29 29) u93 93),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z6084 u104 104),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2635,(R Z7051 u116 116),Z2635,Z2635⟩,Z3835⟩,⟨⟨(R u65 Z427 65),(R Z5499 u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1743,(R Z6324 u80 80),Z1743,Z1743⟩,⟨(R (R Z2926 u116 116) u128 128),(R Z7407 u80 80),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩,(R (R (R Z4386 u29 29) u93 93) u107 107)⟩,⟨⟨(R u71 Z742 71),(R Z5632 u32 32),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u7 Z1984 7),(R (R Z6552 u28 28) u104 104),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3317,(R (R Z7650 u28 28) u116 116),Z3317,Z3317⟩,(R (R (R (R Z4818 u29 29) u76 76) u93 93) u109 109)⟩,⟨⟨(R (R Z1044 u22 22) u29 29),(R Z5808 u107 107),(R (R Z1044 u22 22) u29 29),(R (R Z1044 u22 22) u29 29)⟩,⟨(R u100 Z2279 100),(R (R Z6790 u47 47) u80 80),(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3575,(R (R Z4958 u14 14) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4986 u14 14) u32 32),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1128 u94 94),(R Z5869 u117 117),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R (R Z2451 u109 109) u127 127),(R (R Z6846 u28 28) u116 116),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,Z3689⟩,⟨⟨Z294,(R (R Z5279 u22 22) u107 107),Z294,Z294⟩,⟨Z1391,(R Z6162 u116 116),Z1391,Z1391⟩,⟨(R u20 Z2675 20),Z7124,(R u20 Z2675 20),(R u20 Z2675 20)⟩,(R Z3939 u107 107)⟩,⟨⟨Z515,(R (R Z5544 u29 29) u93 93),Z515,Z515⟩,⟨(R u100 Z1794 100),(R Z6392 u47 47),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u121 Z2959 121),(R Z7498 u47 47),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4595 u107 107)⟩,⟨⟨(R u65 Z849 65),(R (R Z5728 u109 109) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2083,(R Z6646 u116 116),Z2083,Z2083⟩,⟨Z3380,(R (R Z7759 u28 28) u104 104),Z3380,Z3380⟩,(R Z4857 u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z5021 u14 14) u107 107) u109 109),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u71 Z1167 71),(R Z5992 u28 28),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2518 57),Z6890,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3735⟩,⟨⟨(R u71 Z329 71),(R (R Z5420 u29 29) u93 93),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1604 u127 127),Z6220,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2826,(R Z7198 u80 80),Z2826,Z2826⟩,(R (R (R Z4068 u14 14) u29 29) u93 93)⟩,⟨⟨Z561,(R (R Z5567 u29 29) u93 93),Z561,Z561⟩,⟨Z1893,Z6448,Z1893,Z1893⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7568 u28 28),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,(R (R Z4741 u14 14) u76 76)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5758 u107 107),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z2164,(R Z6710 u116 116),Z2164,Z2164⟩,⟨Z3445,(R (R Z7843 u47 47) u104 104),Z3445,Z3445⟩,(R (R Z4877 u76 76) u109 109)⟩⟩,⟨⟨⟨Z87,(R (R Z5051 u14 14) u117 117),Z87,Z87⟩,⟨Z1224,(R Z6042 u80 80),Z1224,Z1224⟩,⟨(R Z2608 u116 116),(R Z6993 u28 28),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3784⟩,⟨⟨(R u71 Z363 71),Z5470,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u65 Z1700 65),(R Z6284 u47 47),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z7270 u116 116),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,Z4330⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z5611 u32 32),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1959,Z6518,Z1959,Z1959⟩,⟨(R Z3120 u128 128),Z7619,(R Z3120 u128 128),(R Z3120 u128 128)⟩,(R (R Z4781 u22 22) u76 76)⟩,⟨⟨(R u20 Z974 20),Z5786,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R Z2214 u47 47),Z6750,(R Z2214 u47 47),(R Z2214 u47 47)⟩,Z3522,(R (R (R Z4924 u14 14) u22 22) u32 32)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z5233 u22 22) u29 29) u93 93),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1364 u28 28),Z6098,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2655,(R Z7078 u80 80),Z2655,Z2655⟩,Z3858⟩,⟨⟨Z436,(R (R (R Z5511 u29 29) u32 32) u93 93),Z436,Z436⟩,⟨(R u100 Z1751 100),(R (R Z6340 u47 47) u80 80),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u57 Z2939 57),(R (R Z7413 u28 28) u80 80),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4394 u29 29) u93 93)⟩,⟨⟨(R u71 Z749 71),(R (R Z5639 u32 32) u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u7 Z1996 7),(R (R Z6562 u28 28) u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3321,Z7719,Z3321,Z3321⟩,(R (R (R (R Z4822 u29 29) u76 76) u93 93) u117 117)⟩,⟨⟨(R Z1072 u117 117),(R Z5818 u109 109),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R (R Z2291 u76 76) u107 107),(R Z6796 u28 28),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,Z3613,(R (R Z4962 u14 14) u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29300 ok29300)
