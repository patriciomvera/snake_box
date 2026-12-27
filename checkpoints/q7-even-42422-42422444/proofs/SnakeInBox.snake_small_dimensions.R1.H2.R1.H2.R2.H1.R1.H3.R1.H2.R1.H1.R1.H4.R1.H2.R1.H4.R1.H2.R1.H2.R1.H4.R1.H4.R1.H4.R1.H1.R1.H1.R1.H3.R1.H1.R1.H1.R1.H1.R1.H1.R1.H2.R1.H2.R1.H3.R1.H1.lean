import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s37475 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 94567328563244) (lf 7305766419586253045782) (lf 57349)) (node (lf 12013838499) (lf 8855392004271011168284) (lf 12013838499) (lf 12013838499)) (node (lf 8412670172896167501956) (lf 8265042167208377647162) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15504007363) (lf 7305649318299359805448) (lf 15504007363) (lf 15504007363))) (node (node (lf 1155211) (lf 136348502523958) (lf 792721502327144480) (lf 1155211)) (node (lf 96218878664867) (lf 918828889097732140) (lf 96218878664867) (lf 96218878664867)) (node (lf 44535388872717) (lf 1144040757645852736) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826438324303) (lf 6051198665889813790732) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 10403094675) (lf 1026940571136852058) (lf 999900283486847014) (lf 10403094675)) (node (lf 3557187619) (lf 900818888634728500) (lf 3557187619) (lf 3557187619)) (node (lf 8855378520966094717072) (lf 8486484175180238897236) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 8121139288) (lf 792710507210866700) (lf 8121139288) (lf 8121139288))) (node (node (lf 1286173) (lf 8043555121041219354652) (lf 122058139484248) (lf 1286173)) (node (lf 69823216705583) (lf 131948912050230) (lf 69823216705583) (lf 69823216705583)) (node (lf 52232909905995) (lf 1144050653250650218) (lf 52232909905995) (lf 52232909905995)) (node (lf 3178801) (lf 855785094202769428) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1597575) (lf 1144008872681259052) (lf 6272613645666841002010) (lf 1597575)) (node (lf 10773132750418740527108) (lf 1026906484061798428) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 40136939708425) (lf 9371954898024021098554) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892455) (lf 7305676339897124077576) (lf 1892455) (lf 1892455))) (node (node (lf 7526974222789667537028) (lf 1116994971498381370) (lf 882793494874718240) (lf 7526974222789667537028)) (node (lf 97318390292645) (lf 9150593961442522431532) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436465223) (lf 9371900862525073948744) (lf 5436465223) (lf 5436465223)) (node (lf 1144045712428351662) (lf 6051207673089068548108) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 117110136283283) (lf 1117015860944044039) (lf 1071947978161979430) (lf 117110136283283)) (node (lf 12148170901) (lf 9150539922645040398388) (lf 12148170901) (lf 12148170901)) (node (lf 1744981) (lf 9150621005030519259220) (lf 1744981) (lf 1744981)) (node (lf 140204243271870) (lf 999876089399148556) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 88521223348365) (lf 8855247889082935050268) (lf 8781541996272953114686) (lf 88521223348365)) (node (lf 1597507) (lf 112157300195382) (lf 1597507) (lf 1597507)) (node (lf 1826911) (lf 8781280757807751200776) (lf 1826911) (lf 1826911)) (node (lf 3195211) (lf 8191291198819703324692) (lf 3195211) (lf 3195211)))) (node (node (node (lf 4630683653) (lf 1035926877187244043) (lf 7010528444612839030810) (lf 4630683653)) (node (lf 56628540137507) (lf 810742498040643628) (lf 56628540137507) (lf 56628540137507)) (node (lf 57730333745161) (lf 1035937872303685696) (lf 57730333745161) (lf 57730333745161)) (node (lf 1071983720075411622) (lf 936849886690279432) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1695879) (lf 136348502523968) (lf 7010528450110397169700) (lf 1695879)) (node (lf 7449468967) (lf 900818886352879668) (lf 7449468967) (lf 7449468967)) (node (lf 16040714439) (lf 9150620998433449492552) (lf 16040714439) (lf 16040714439)) (node (lf 974947) (lf 693631315408535564) (lf 974947) (lf 974947))) (node (node (lf 10604437638) (lf 1144039659006836836) (lf 8781541985277836836906) (lf 10604437638)) (node (lf 1531963) (lf 1026919678201331764) (lf 1531963) (lf 1531963)) (node (lf 6376071239) (lf 9150666044325327929434) (lf 6376071239) (lf 6376071239)) (node (lf 3178765) (lf 6272586620770541846548) (lf 3178765) (lf 3178765))) (node (node (lf 10805829787) (lf 837755296893321244) (lf 909834883848290372) (lf 10805829787)) (node (lf 46734412128323) (lf 1144034160575987766) (lf 46734412128323) (lf 46734412128323)) (node (lf 140202699612367) (lf 828744803935240200) (lf 140202699612367) (lf 140202699612367)) (node (lf 3342703) (lf 7674566193072293806102) (lf 3342703) (lf 3342703)))) (node (node (node (lf 319495) (lf 109955995058187) (lf 84669375381530) (lf 319495)) (node (lf 12416491657) (lf 8264979109117012951084) (lf 12416491657) (lf 12416491657)) (node (lf 58829979639883) (lf 1080983764853276736) (lf 58829979639883) (lf 58829979639883)) (node (lf 61030076801099) (lf 891787498916200456) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 9731940489) (lf 1080976070084001868) (lf 891802893152731172) (lf 9731940489)) (node (lf 62125695672337) (lf 900818886352961588) (lf 62125695672337) (lf 62125695672337)) (node (lf 123709085573325) (lf 1008918473831350348) (lf 123709085573325) (lf 123709085573325)) (node (lf 8121147495) (lf 738667310608580620) (lf 8121147495) (lf 8121147495))) (node (node (lf 85231410240267290920763402) (lf 139647037456490) (lf 936853188446388286) (lf 85231410240267290920763402)) (node (lf 1532061) (lf 918836583665713206) (lf 1532061) (lf 1532061)) (node (lf 8120967257) (lf 9372063005305799114848) (lf 8120967257) (lf 8120967257)) (node (lf 3293467) (lf 8191075026037589147668) (lf 3293467) (lf 3293467))) (node (node (lf 6510092321) (lf 8265042150715703230492) (lf 8781650087062056714310) (lf 6510092321)) (node (lf 125908377182403) (lf 136347495776310) (lf 125908377182403) (lf 125908377182403)) (node (lf 436900846807679008) (lf 7305604282303086018568) (lf 436900846807679008) (lf 436900846807679008)) (node (lf 954848892238331932) (lf 7453250300183650320406) (lf 954848892238331932) (lf 954848892238331932))))) (node (node (node (node (lf 286731) (lf 954857684640038923) (lf 882787997316579350) (lf 286731)) (node (lf 15235080355) (lf 8412697168098940895260) (lf 15235080355) (lf 15235080355)) (node (lf 6912860231) (lf 8412634134196832010298) (lf 6912860231) (lf 6912860231)) (node (lf 57731139264549) (lf 6272640657369000624136) (lf 57731139264549) (lf 57731139264549))) (node (node (lf 1155085) (lf 139647305891894) (lf 909828290536620064) (lf 1155085)) (node (lf 837765199746654346) (lf 8412670155297269645356) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 43985633050636) (lf 1144046255204073536) (lf 43985633050636) (lf 43985633050636)) (node (lf 140203907735783) (lf 828743704692031500) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 12013723795) (lf 1080983766665396314) (lf 7453340380972290916390) (lf 12013723795)) (node (lf 12148170899) (lf 7822338320538517733428) (lf 12148170899) (lf 12148170899)) (node (lf 1728595) (lf 8412724220483030745172) (lf 1728595) (lf 1728595)) (node (lf 16712122552) (lf 7305766414088694906892) (lf 16712122552) (lf 16712122552))) (node (node (lf 18143888187405) (lf 774704904928591900) (lf 1071978769453793374) (lf 18143888187405)) (node (lf 140200551866527) (lf 954873077803057206) (lf 140200551866527) (lf 140200551866527)) (node (lf 51683154083866) (lf 5682227753418909384712) (lf 51683154083866) (lf 51683154083866)) (node (lf 3326257) (lf 855765298966937620) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1335443) (lf 98965375156276) (lf 7305631313796454940698) (lf 1335443)) (node (lf 12148056227) (lf 9150620974244193681436) (lf 12148056227) (lf 12148056227)) (node (lf 57730333745223) (lf 9371972912422530613306) (lf 57730333745223) (lf 57730333745223)) (node (lf 61029808365607) (lf 828759097586614280) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 385041) (lf 116557292929088) (lf 891800694129475616) (lf 385041)) (node (lf 97318390243469) (lf 8855464070661142249516) (lf 97318390243469) (lf 97318390243469)) (node (lf 6375989323) (lf 8412724213885960978504) (lf 6375989323) (lf 6375989323)) (node (lf 62129856716849) (lf 8781325796003048243212) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 810733704834072708) (lf 1144037459715145824) (lf 7305703380186586021930) (lf 810733704834072708)) (node (lf 101716973625493) (lf 8486484157588052852788) (lf 101716973625493) (lf 101716973625493)) (node (lf 48384216547396) (lf 9150666041026793046100) (lf 48384216547396) (lf 48384216547396)) (node (lf 3187075) (lf 6051207677487115059220) (lf 3187075) (lf 3187075))) (node (node (lf 720662262378037388) (lf 85766202376220) (lf 8191291221909447508030) (lf 720662262378037388)) (node (lf 5570650179) (lf 1008922871206674486) (lf 5570650179) (lf 5570650179)) (node (lf 8523620447) (lf 6124985639985762959368) (lf 8523620447) (lf 8523620447)) (node (lf 3178833) (lf 81370840498196) (lf 3178833) (lf 3178833)))) (node (node (node (lf 11074084997) (lf 1080962875676033076) (lf 8191120065332397817882) (lf 11074084997)) (node (lf 11745419427) (lf 94562295398444) (lf 11745419427) (lf 11745419427)) (node (lf 114912455614601) (lf 1144024264971190336) (lf 114912455614601) (lf 114912455614601)) (node (lf 66527500755045) (lf 1071957875511640072) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 7600842271574581133446) (lf 139646432968715) (lf 765702103586127908) (lf 7600842271574581133446)) (node (lf 12819243183) (lf 1008905279020384308) (lf 12819243183) (lf 12819243183)) (node (lf 53331750412361) (lf 1144024264971468872) (lf 53331750412361) (lf 53331750412361)) (node (lf 811059) (lf 828750301761896460) (lf 811059) (lf 811059))) (node (node (lf 2214780937) (lf 1080990361923141643) (lf 7453340386469849055280) (lf 2214780937)) (node (lf 34088820293658) (lf 1035926877456089140) (lf 34088820293658) (lf 34088820293658)) (node (lf 5570617367) (lf 1026943867457142880) (lf 5570617367) (lf 5570617367)) (node (lf 3293453) (lf 7674539170375017906196) (lf 3293453) (lf 3293453))) (node (node (lf 10671579287) (lf 9371783744745506291740) (lf 999906875724726340) (lf 10671579287)) (node (lf 55531042054213) (lf 1117015860944044086) (lf 55531042054213) (lf 55531042054213)) (node (lf 1144037465621479582) (lf 7674521149379438624776) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 126452897726475) (lf 6272631657866327261206) (lf 126452897726475) (lf 126452897726475)))) (node (node (node (lf 1368199) (lf 123154362794038) (lf 738678305724858400) (lf 1368199)) (node (lf 96768164659336) (lf 954857684640202796) (lf 96768164659336) (lf 96768164659336)) (node (lf 120410416455883) (lf 123152416636992) (lf 120410416455883) (lf 120410416455883)) (node (lf 60480320978986) (lf 909801897425715208) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 10805715081) (lf 1008922873824018516) (lf 7453250308979743342630) (lf 10805715081)) (node (lf 11216124835161333678096) (lf 1008905279020466228) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 132506252353743) (lf 1026932872340865100) (lf 132506252353743) (lf 132506252353743)) (node (lf 1040503) (lf 7453232280287582666764) (lf 1040503) (lf 1040503))) (node (node (lf 120407194837147) (lf 1117024658312331376) (lf 1071961177267748926) (lf 120407194837147)) (node (lf 102266662387868) (lf 1026922976333217846) (lf 102266662387868) (lf 102266662387868)) (node (lf 991321) (lf 1080989262411546724) (lf 991321) (lf 991321)) (node (lf 3195173) (lf 6493992585651732906004) (lf 3195173) (lf 3195173))) (node (node (lf 123705863938193) (lf 9150485866255372320796) (lf 1071967769371410506) (lf 123705863938193)) (node (lf 125908377215173) (lf 1144050653250650166) (lf 125908377215173) (lf 125908377215173)) (node (lf 15101313184) (lf 6493974564656153624584) (lf 15101313184) (lf 15101313184)) (node (lf 1035913685262712860) (lf 7453277321781414592534) (lf 1035913685262712860) (lf 1035913685262712860))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035922479140667403) (lf 8781541974282720559126) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 9150566931048665137180) (lf 1351717) (lf 1351717)) (node (lf 8486430125394151096454) (lf 9150539925943575281722) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 55531914428452) (lf 7453232278088559411208) (lf 55531914428452) (lf 55531914428452))) (node (node (lf 81000833945388945089052676) (lf 900822184887795723) (lf 7674701306558673305632) (lf 81000833945388945089052676)) (node (lf 26941055131685) (lf 9371900847131911159852) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912724033677) (lf 8855355999663247949896) (lf 114912724033677) (lf 114912724033677)) (node (lf 140203907735727) (lf 7453151215494289850380) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 7748434236364146507923) (lf 1144034161180262490) (lf 8781505954281794551846) (lf 7748434236364146507923)) (node (lf 1482805) (lf 9150503893848021368884) (lf 1482805) (lf 1482805)) (node (lf 680003) (lf 9150593983432754987092) (lf 680003) (lf 680003)) (node (lf 69826908110942) (lf 855760901994168332) (lf 69826908110942) (lf 69826908110942))) (node (node (lf 15944663597068) (lf 810733699129049116) (lf 882809986475393086) (lf 15944663597068)) (node (lf 1144019321196232862) (lf 1035937872303685686) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 122610245066907) (lf 6272523563778688778248) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227973) (lf 882786897804951572) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1089541) (lf 918833285130780683) (lf 6272640667264605274138) (lf 1089541)) (node (lf 11611185285) (lf 9150666010240467468316) (lf 11611185285) (lf 11611185285)) (node (lf 57729796874309) (lf 1116994970223198266) (lf 57729796874309) (lf 57729796874309)) (node (lf 4353927054535982596134) (lf 7674638242969750470664) (lf 4353927054535982596134) (lf 4353927054535982596134))) (node (node (lf 1302673) (lf 125353386082368) (lf 936836689329520672) (lf 1302673)) (node (lf 3288719403) (lf 9150620983040286703660) (lf 3288719403) (lf 3288719403)) (node (lf 14027448523) (lf 9371954905720602493000) (lf 14027448523) (lf 14027448523)) (node (lf 62129789599792) (lf 6493947545257412608012) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 7822230220957683957892) (lf 1035953267949748324) (lf 101166478983210) (lf 7822230220957683957892)) (node (lf 34638307581975) (lf 9371927873127721943092) (lf 34638307581975) (lf 34638307581975)) (node (lf 117112149942421) (lf 8855446081551400173658) (lf 117112149942421) (lf 117112149942421)) (node (lf 3260675) (lf 7453160227091591118868) (lf 3260675) (lf 3260675))) (node (node (lf 4228128799) (lf 981870486713974812) (lf 104460584681534) (lf 4228128799)) (node (lf 15235326147) (lf 1080980466318344246) (lf 15235326147) (lf 15235326147)) (node (lf 6376087631) (lf 7674512142180183867400) (lf 6376087631) (lf 6376087631)) (node (lf 3318163) (lf 6272586621870053474326) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221601413) (lf 1116991672963498036) (lf 101165405241370) (lf 13221601413)) (node (lf 11879637157) (lf 1008900880973873196) (lf 11879637157) (lf 11879637157)) (node (lf 936859236700815496) (lf 1026937269984591936) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 66527500755017) (lf 855758701897170952) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 3288473613) (lf 1035937874518523976) (lf 7453277329477995986980) (lf 3288473613)) (node (lf 16040452267) (lf 1080962874132054068) (lf 16040452267) (lf 16040452267)) (node (lf 62128917192781) (lf 8412670172889455689804) (lf 62128917192781) (lf 62128917192781)) (node (lf 2023635) (lf 7453205258689818394636) (lf 2023635) (lf 2023635))) (node (node (lf 5972959253) (lf 1117019160754192486) (lf 891809490222497840) (lf 5972959253)) (node (lf 12819325099) (lf 1080962874132480052) (lf 12819325099) (lf 12819325099)) (node (lf 531473140044840982) (lf 1035951066711900256) (lf 531473140044840982) (lf 531473140044840982)) (node (lf 3244303) (lf 6272613642368306118676) (lf 3244303) (lf 3244303))) (node (node (lf 14966579351) (lf 1008892084880932892) (lf 8781560015069509140550) (lf 14966579351)) (node (lf 55530505150469) (lf 1080989262411497526) (lf 55530505150469) (lf 55530505150469)) (node (lf 1843297) (lf 8781325793804024987656) (lf 1843297) (lf 1843297)) (node (lf 774704907143184412) (lf 828753600967917590) (lf 774704907143184412) (lf 774704907143184412)))) (node (node (node (lf 13490004101) (lf 126452897726518) (lf 7674593220167616217120) (lf 13490004101)) (node (lf 1400875) (lf 1144008871808335916) (lf 1400875) (lf 1400875)) (node (lf 927853687049044106) (lf 1035953265466703936) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 62129856929895) (lf 999873890375893000) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 14027071633) (lf 116557293109332) (lf 7010555472807673069606) (lf 14027071633)) (node (lf 11879686289) (lf 1080962874132135988) (lf 11879686289) (lf 11879686289)) (node (lf 123709085556881) (lf 1035940071595622476) (lf 123709085556881) (lf 123709085556881)) (node (lf 974903) (lf 7305676342096147333132) (lf 974903) (lf 974903))) (node (node (lf 120407194820755) (lf 1144050653250650119) (lf 108863999901766) (lf 120407194820755)) (node (lf 35738356244511) (lf 1144016568389681206) (lf 35738356244511) (lf 35738356244511)) (node (lf 66526426865737) (lf 9372026978707803340900) (lf 66526426865737) (lf 66526426865737)) (node (lf 3211559) (lf 8191093040436098662420) (lf 3211559) (lf 3211559))) (node (node (lf 1008894837821505680) (lf 918820093004709916) (lf 130849266532440) (lf 1008894837821505680)) (node (lf 117111747289221) (lf 981886979388473402) (lf 117111747289221) (lf 117111747289221)) (node (lf 6913040483) (lf 7305631303900850290696) (lf 6913040483) (lf 6913040483)) (node (lf 1080949679992307723) (lf 855785094336987158) (lf 1080949679992307723) (lf 1080949679992307723))))) (node (node (node (node (lf 1335429) (lf 1116987273641295879) (lf 82470352125974) (lf 1335429)) (node (lf 29140078338053) (lf 8855446047466539712540) (lf 29140078338053) (lf 29140078338053)) (node (lf 1646665) (lf 8412724206189379584058) (lf 1646665) (lf 1646665)) (node (lf 15369781412) (lf 8781397851398063046664) (lf 15369781412) (lf 15369781412))) (node (node (lf 112711552868493) (lf 1035930178205564986) (lf 7305793446681575456800) (lf 112711552868493)) (node (lf 26391299309604) (lf 8412724198492798189612) (lf 26391299309604) (lf 26391299309604)) (node (lf 112713499443340) (lf 8486457146985404858440) (lf 112713499443340) (lf 112713499443340)) (node (lf 1144046262788341934) (lf 666609717644263436) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 5704491029) (lf 1035951068658057312) (lf 8781541983078813581350) (lf 5704491029)) (node (lf 29140413874196) (lf 8412670159695316156468) (lf 29140413874196) (lf 29140413874196)) (node (lf 14295916691) (lf 8855464092651374805076) (lf 14295916691) (lf 14295916691)) (node (lf 140204310388959) (lf 8191246158425383026700) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 10805813403) (lf 8264952078723155656732) (lf 7674737351848366751806) (lf 10805813403)) (node (lf 4362584112) (lf 1144024264971190326) (lf 4362584112) (lf 4362584112)) (node (lf 122060489244826) (lf 7305541231908302716936) (lf 122060489244826) (lf 122060489244826)) (node (lf 3227975) (lf 891794097059708948) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1409392645) (lf 1008905281637974068) (lf 7305658335394219212826) (lf 1409392645)) (node (lf 15369281669) (lf 7822230229749414133804) (lf 15369281669) (lf 15369281669)) (node (lf 57729259970569) (lf 954873077803057216) (lf 57729259970569) (lf 57729259970569)) (node (lf 135805726941351) (lf 8781442887394336833544) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1433739) (lf 7114063883) (lf 87967910264864) (lf 1433739)) (node (lf 3154468903) (lf 9150666019036560490540) (lf 3154468903) (lf 3154468903)) (node (lf 13893198023) (lf 9150611991234194735176) (lf 13893198023) (lf 13893198023)) (node (lf 16175186096) (lf 7305604284502109274124) (lf 16175186096) (lf 16175186096))) (node (node (lf 450583) (lf 1117018060974129252) (lf 7674701312056231444522) (lf 450583)) (node (lf 531454995955236886) (lf 8855446060660679245876) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 117112082825364) (lf 9371972930014716657754) (lf 117112082825364) (lf 117112082825364)) (node (lf 3178761) (lf 675621314945531924) (lf 3178761) (lf 3178761))) (node (node (lf 6375596059) (lf 85769020948508) (lf 1071961172301643838) (lf 6375596059)) (node (lf 14161633475) (lf 1026940568519524406) (lf 14161633475) (lf 14161633475)) (node (lf 140202833862875) (lf 5903633718300100444168) (lf 140202833862875) (lf 140202833862875)) (node (lf 3162479) (lf 8191048005539336503318) (lf 3162479) (lf 3162479)))) (node (node (node (lf 7231862348606289805445) (lf 4295409675) (lf 855768598575562778) (lf 7231862348606289805445)) (node (lf 11879637129) (lf 1080958476085542956) (lf 11879637129) (lf 11879637129)) (node (lf 1663051) (lf 1117009263874179136) (lf 1663051) (lf 1663051)) (node (lf 66528037642313) (lf 882780299661443080) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 5435957257) (lf 1144024265575612488) (lf 891813892295540772) (lf 5435957257)) (node (lf 1450033) (lf 8264979113515059462196) (lf 1450033) (lf 1450033)) (node (lf 101553310987325458780586000) (lf 9150539935839179931724) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1728691) (lf 720652913172807692) (lf 1728691) (lf 1728691))) (node (node (lf 48379988181000) (lf 131948912394251) (lf 1071953475720118320) (lf 48379988181000)) (node (lf 105015911211163) (lf 9372026952319524274228) (lf 105015911211163) (lf 105015911211163)) (node (lf 5973385289) (lf 1117015860944126048) (lf 5973385289) (lf 5973385289)) (node (lf 3162395) (lf 7305631310497920057364) (lf 3162395) (lf 3162395))) (node (node (lf 6509830173) (lf 1080949679992602652) (lf 999907975236354118) (lf 6509830173)) (node (lf 117111478853827) (lf 1080990361923141686) (lf 117111478853827) (lf 117111478853827)) (node (lf 53332287299617) (lf 6272586614173472079880) (lf 53332287299617) (lf 53332287299617)) (node (lf 85771235541020) (lf 747680008495218710) (lf 85771235541020) (lf 85771235541020)))) (node (node (node (lf 106507) (lf 9329000502) (lf 765699903489130528) (lf 106507)) (node (lf 58827831861283) (lf 9371846803936382615596) (lf 58827831861283) (lf 58827831861283)) (node (lf 1679437) (lf 1144039658134208576) (lf 1679437) (lf 1679437)) (node (lf 62129856897103) (lf 1071931485487693832) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 5570207763) (lf 1117009264881107028) (lf 891813892429758502) (lf 5570207763)) (node (lf 1080961229026328720) (lf 7822320306140008218676) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 132505178546321) (lf 9150666036628746534988) (lf 132505178546321) (lf 132505178546321)) (node (lf 139654621749478) (lf 765688909446594572) (lf 139654621749478) (lf 139654621749478))) (node (node (lf 8043492070650799079562) (lf 774704902110019612) (lf 111063023157322) (lf 8043492070650799079562)) (node (lf 69823350956087) (lf 119852807749686) (lf 69823350956087) (lf 69823350956087)) (node (lf 6510288969) (lf 9150666050922397696102) (lf 6510288969) (lf 6510288969)) (node (lf 3195179) (lf 6494019607249497178132) (lf 3195179) (lf 3195179))) (node (node (lf 2885984291) (lf 8265096193911231774748) (lf 2885984291) (lf 2885984291)) (node (lf 7822338331541218279556) (lf 1080966172667019322) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7181492323) (lf 6125057697579801018376) (lf 7181492323) (lf 7181492323)) (node (lf 1144000075715018763) (lf 999900282413105174) (lf 1144000075715018763) (lf 1144000075715018763)))))) (node (node (node (node (node (lf 155653) (lf 837764098019508268) (lf 855766398478565398) (lf 155653)) (node (lf 15235063971) (lf 9150539909450900865052) (lf 15235063971) (lf 15235063971)) (node (lf 1630279) (lf 8486403096093294919738) (lf 1630279) (lf 1630279)) (node (lf 15504007331) (lf 738665111585325064) (lf 15504007331) (lf 15504007331))) (node (node (lf 1269899) (lf 136348770959414) (lf 8781442900588476366880) (lf 1269899)) (node (lf 102816082649251) (lf 9150503889449974857772) (lf 102816082649251) (lf 102816082649251)) (node (lf 43985633099844) (lf 131948912394304) (lf 43985633099844) (lf 43985633099844)) (node (lf 110620845065368920025317422) (lf 6124985642184786214924) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 12013707411) (lf 1035947767908483083) (lf 101166210678822) (lf 12013707411)) (node (lf 3557187603) (lf 8855337974269622157364) (lf 3557187603) (lf 3557187603)) (node (lf 8855446076609906966672) (lf 8855419056655101018196) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 8121024600) (lf 855785093665898508) (lf 8121024600) (lf 8121024600))) (node (node (lf 18143888236565) (lf 8264916049926136627228) (lf 12348883032) (lf 18143888236565)) (node (lf 69823216705567) (lf 136347495432246) (lf 69823216705567) (lf 69823216705567)) (node (lf 52232909840411) (lf 9372063014101892137072) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211569) (lf 891813891221798932) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1204363) (lf 98959670804491) (lf 828750302701420570) (lf 1204363)) (node (lf 10773348923200854310916) (lf 9150611967044938924060) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 48933703852103) (lf 8486529196882861523002) (lf 48933703852103) (lf 48933703852103)) (node (lf 61029942616135) (lf 7453250292487068925960) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 7527046280383705464964) (lf 1144016568389681163) (lf 7453376406470775062560) (lf 7527046280383705464964)) (node (lf 11879686315) (lf 9371954890327439704108) (lf 11879686315) (lf 11879686315)) (node (lf 6376005711) (lf 8412697192288196706376) (lf 6376005711) (lf 6376005711)) (node (lf 1974385) (lf 6272568601973985820684) (lf 1974385) (lf 1974385))) (node (node (lf 117108525670533) (lf 1117015861950873696) (lf 999890383721447462) (lf 117108525670533)) (node (lf 99517816152213) (lf 9371900851529957670964) (lf 99517816152213) (lf 99517816152213)) (node (lf 48933972369429) (lf 9371981933915436531796) (lf 48933972369429) (lf 48933972369429)) (node (lf 140204243140798) (lf 8781650055176219508748) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 10805813397) (lf 9150395794262824747036) (lf 909831584239665214) (lf 10805813397)) (node (lf 4765294659) (lf 1080976068271767606) (lf 4765294659) (lf 4765294659)) (node (lf 6510338139) (lf 5534689829625983565832) (lf 6510338139) (lf 6510338139)) (node (lf 3244363) (lf 936830093333495828) (lf 3244363) (lf 3244363)))) (node (node (node (lf 4630814725) (lf 1035926879670681652) (lf 7305676349792728727578) (lf 4630814725)) (node (lf 10846928735012479320070) (lf 9150395803058917769260) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 3837319128084159971396) (lf 109958276907072) (lf 3837319128084159971396) (lf 3837319128084159971396)) (node (lf 1108012517094375590) (lf 101164197281800) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1433759) (lf 136347495432203) (lf 7305676355290286866468) (lf 1433759)) (node (lf 7449600047) (lf 918833285130797108) (lf 7449600047) (lf 7449600047)) (node (lf 16040845519) (lf 9371981927318366765128) (lf 16040845519) (lf 16040845519)) (node (lf 974931) (lf 8781343810401557757964) (lf 974931) (lf 974931))) (node (node (lf 2214780949) (lf 126450951569419) (lf 93465468403754) (lf 2214780949)) (node (lf 34638576115739) (lf 8855464075059188760628) (lf 34638576115739) (lf 34638576115739)) (node (lf 6376071191) (lf 9372026973210245202010) (lf 6376071191) (lf 6376071191)) (node (lf 3195149) (lf 828747003763834900) (lf 3195149) (lf 3195149))) (node (node (lf 10805829783) (lf 8043618171436002656284) (lf 936856480538820676) (lf 10805829783)) (node (lf 55530505150531) (lf 1026943867054456886) (lf 55530505150531) (lf 55530505150531)) (node (lf 140202699612319) (lf 7010438362724686807048) (lf 140202699612319) (lf 140202699612319)) (node (lf 3252619) (lf 720658409657204758) (lf 3252619) (lf 3252619)))) (node (node (node (lf 581639) (lf 112159514787894) (lf 8781650062872800903194) (lf 581639)) (node (lf 12416589961) (lf 9150422824656682041388) (lf 12416589961) (lf 12416589961)) (node (lf 58829979607107) (lf 1117012562409111616) (lf 58829979607107) (lf 58829979607107)) (node (lf 61030076604459) (lf 8191246156226359771144) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 10805715085) (lf 1117004865827602439) (lf 828755801064947750) (lf 10805715085)) (node (lf 62126769446929) (lf 918833285130879028) (lf 62126769446929) (lf 62126769446929)) (node (lf 132505178595533) (lf 9150593979034708475980) (lf 132505178595533) (lf 132505178595533)) (node (lf 991351) (lf 738667311682322444) (lf 991351) (lf 991351))) (node (node (lf 85232590831888008332066826) (lf 139646433312779) (lf 104465953390654) (lf 85232590831888008332066826)) (node (lf 1482925) (lf 954865381221548086) (lf 1482925) (lf 1482925)) (node (lf 794713) (lf 8855473108646722584676) (lf 794713) (lf 794713)) (node (lf 3326235) (lf 720657311219318804) (lf 3326235) (lf 3326235))) (node (node (lf 53330676293649) (lf 8412616103305648078876) (lf 1071965570348154950) (lf 53330676293649)) (node (lf 117111747322053) (lf 139646433312822) (lf 117111747322053) (lf 117111747322053)) (node (lf 53332220182560) (lf 693629115311538184) (lf 53332220182560) (lf 53332220182560)) (node (lf 1008892084880637963) (lf 765694405930991638) (lf 1008892084880637963) (lf 1008892084880637963))))) (node (node (node (node (lf 548875) (lf 954857688331354156) (lf 7453376400973216923670) (lf 548875)) (node (lf 12013887651) (lf 8486484144393913319452) (lf 12013887651) (lf 12013887651)) (node (lf 98531217785703672605851654) (lf 9150503897146556252218) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731139018789) (lf 828753600028393480) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 42333143932933) (lf 102258876825611) (lf 101165807894560) (lf 42333143932933)) (node (lf 837764100167843978) (lf 8486457131592242069548) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 114912724082885) (lf 1144050653250650176) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507192058063) (lf 7010429357724455305228) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 14161207443) (lf 1117012562409111559) (lf 855775194571587622) (lf 14161207443)) (node (lf 12550824099) (lf 8412634130898297126964) (lf 12550824099) (lf 12550824099)) (node (lf 696403) (lf 8486511196778003169364) (lf 696403) (lf 696403)) (node (lf 2039992) (lf 7453340366678639755276) (lf 2039992) (lf 2039992))) (node (node (lf 144131132739452940) (lf 8855211860285916020764) (lf 130854232637544) (lf 144131132739452940)) (node (lf 105015844126878) (lf 981894675969933366) (lf 105015844126878) (lf 105015844126878)) (node (lf 50033282596890) (lf 5903588682303826657288) (lf 50033282596890) (lf 50033282596890)) (node (lf 3244351) (lf 8191210134026410508308) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1597587) (lf 900818890580885556) (lf 7453205266386399789082) (lf 1597587)) (node (lf 15369281699) (lf 9371981903129110954012) (lf 15369281699) (lf 15369281699)) (node (lf 48933166964745) (lf 8855473085556978401338) (lf 48933166964745) (lf 48933166964745)) (node (lf 56631493189671) (lf 7010555456314998652936) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 81605370723245044590002182) (lf 119856096297024) (lf 8781541979780278698016) (lf 81605370723245044590002182)) (node (lf 11611185293) (lf 9150611975841031946284) (lf 11611185293) (lf 11611185293)) (node (lf 6375989319) (lf 1008916274808094792) (lf 6375989319) (lf 6375989319)) (node (lf 62129454063665) (lf 5903651734897633214476) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 954848892909928580) (lf 1144037459110920203) (lf 792726998811541546) (lf 954848892909928580)) (node (lf 12148056213) (lf 981883681927544884) (lf 12148056213) (lf 12148056213)) (node (lf 48384216547348) (lf 9372062998708729348180) (lf 48384216547348) (lf 48384216547348)) (node (lf 3195139) (lf 6272568606372032331796) (lf 3195139) (lf 3195139))) (node (node (lf 1302559) (lf 900805692213346332) (lf 936853183077679166) (lf 1302559)) (node (lf 13356277955) (lf 1026937269984591926) (lf 13356277955) (lf 13356277955)) (node (lf 6510338079) (lf 828743704423596040) (lf 6510338079) (lf 6510338079)) (node (lf 3211601) (lf 1071938082557329428) (lf 3211601) (lf 3211601)))) (node (node (node (lf 13221568645) (lf 1080962874132037643) (lf 8781415875692177211418) (lf 13221568645)) (node (lf 15503515811) (lf 900814488306368556) (lf 15503515811) (lf 15503515811)) (node (lf 114912455598217) (lf 954875276826345536) (lf 114912455598217) (lf 114912455598217)) (node (lf 57731273498697) (lf 7305766411889671651336) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1187857) (lf 139647305891904) (lf 828759099465662500) (lf 1187857)) (node (lf 16040468655) (lf 1026919677798301748) (lf 16040468655) (lf 16040468655)) (node (lf 62127843434569) (lf 9150666034429723279432) (lf 62127843434569) (lf 62127843434569)) (node (lf 679987) (lf 7010483400919983849484) (lf 679987) (lf 679987))) (node (node (lf 5972959255) (lf 1080990363735162982) (lf 855780692129726512) (lf 5972959255)) (node (lf 34088820228122) (lf 8855473082258443518004) (lf 34088820228122) (lf 34088820228122)) (node (lf 6375923735) (lf 8855464099248444571744) (lf 6375923735) (lf 6375923735)) (node (lf 3326221) (lf 693635712381304852) (lf 3326221) (lf 3326221))) (node (node (lf 12819095707) (lf 900805692213428252) (lf 107759119564868) (lf 12819095707)) (node (lf 55530236715013) (lf 1144037459110920246) (lf 55530236715013) (lf 55530236715013)) (node (lf 9371954918371161129118) (lf 675614716802023432) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 136348770959367) (lf 6493992586751244533782) (lf 136348770959367) (lf 136348770959367)))) (node (node (node (lf 1630343) (lf 123151745204235) (lf 738678306798600224) (lf 1630343)) (node (lf 101166211170440) (lf 981879282807078956) (lf 101166211170440) (lf 101166211170440)) (node (lf 120410282221763) (lf 1080987063388209216) (lf 120410282221763) (lf 120410282221763)) (node (lf 60480320782378) (lf 909801898499457032) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 11879456905) (lf 1026937269984591879) (lf 8191120071929467584550) (lf 11879456905)) (node (lf 11879702701) (lf 1026919677798383668) (lf 11879702701) (lf 11879702701)) (node (lf 123709085556937) (lf 8855464088253328293964) (lf 123709085556937) (lf 123709085556937)) (node (lf 8523800631) (lf 8191102043237306908684) (lf 8523800631) (lf 8523800631))) (node (node (lf 120407060603027) (lf 1144046255808168048) (lf 107764488273988) (lf 120407060603027)) (node (lf 1564735) (lf 1035930175722176566) (lf 1564735) (lf 1564735)) (node (lf 53332287332425) (lf 1117018059967381604) (lf 53332287332425) (lf 53332287332425)) (node (lf 3227941) (lf 7231862348601457147924) (lf 3227941) (lf 3227941))) (node (node (lf 88521290514576) (lf 9371846795140289593372) (lf 114356189331536) (lf 88521290514576)) (node (lf 117111478853765) (lf 900822184887844922) (lf 117111478853765) (lf 117111478853765)) (node (lf 123709957996704) (lf 828750301493461000) (lf 123709957996704) (lf 123709957996704)) (node (lf 1035913683047514123) (lf 792716003695263766) (lf 1035913683047514123) (lf 1035913683047514123))))) (node (node (node (node (lf 1106053) (lf 1035922481624170540) (lf 909809594007109654) (lf 1106053)) (node (lf 29140078338083) (lf 8412724189696705167388) (lf 29140078338083) (lf 29140078338083)) (node (lf 1035937878814244998) (lf 9371900854828492554298) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 57181383196708) (lf 747672310840082440) (lf 57181383196708) (lf 57181383196708))) (node (node (lf 81000834017446539126980612) (lf 981886982677020730) (lf 855771896036704288) (lf 81000834017446539126980612)) (node (lf 26941055131661) (lf 8486484153190006341676) (lf 26941055131661) (lf 26941055131661)) (node (lf 114362968260804) (lf 9150503904843137646664) (lf 114362968260804) (lf 114362968260804)) (node (lf 140203773452495) (lf 7674512144379207122956) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1220629) (lf 1144034161448697946) (lf 7453376409769309945894) (lf 1220629)) (node (lf 29140413874196) (lf 9371864822732938641460) (lf 29140413874196) (lf 29140413874196)) (node (lf 679955) (lf 9371954912317672259668) (lf 679955) (lf 679955)) (node (lf 69826908110910) (lf 8781505939988143390732) (lf 69826908110910) (lf 69826908110910))) (node (node (lf 17594132365324) (lf 7527082315773431414812) (lf 8191237178713918963774) (lf 17594132365324)) (node (lf 139650795946142) (lf 109958276907062) (lf 139650795946142) (lf 139650795946142)) (node (lf 122610245001371) (lf 6493884492663606050824) (lf 122610245001371) (lf 122610245001371)) (node (lf 3342661) (lf 7674737328758622568468) (lf 3342661) (lf 3342661)))) (node (node (node (lf 872488965) (lf 918833289358835764) (lf 6494001596149522546714) (lf 872488965)) (node (lf 15369347237) (lf 9372062967922403770396) (lf 15369347237) (lf 15369347237)) (node (lf 44535120437257) (lf 9150666026733141884986) (lf 44535120437257) (lf 44535120437257)) (node (lf 4353927053985891008550) (lf 792708307113869320) (lf 4353927053985891008550) (lf 4353927053985891008550))) (node (node (lf 1433745) (lf 126452897726528) (lf 936836690403262496) (lf 1433745)) (node (lf 3288719399) (lf 9371981911925203976236) (lf 3288719399) (lf 3288719399)) (node (lf 14027448519) (lf 8486529204579442917448) (lf 14027448519) (lf 14027448519)) (node (lf 62129386946608) (lf 828747003226963980) (lf 62129386946608) (lf 62129386946608))) (node (node (lf 954862087519248516) (lf 125353654567012) (lf 101166479114282) (lf 954862087519248516)) (node (lf 279253416822489110) (lf 8412724202890844700724) (lf 279253416822489110) (lf 279253416822489110)) (node (lf 14295908548) (lf 9150593986731289870426) (lf 14295908548) (lf 14295908548)) (node (lf 3293443) (lf 7674521155976508391444) (lf 3293443) (lf 3293443))) (node (node (lf 6375612447) (lf 1008892084880850972) (lf 1071961172301512766) (lf 6375612447)) (node (lf 13624729795) (lf 1117009263874179126) (lf 13624729795) (lf 13624729795)) (node (lf 8523604059) (lf 666607517547266056) (lf 8523604059) (lf 8523604059)) (node (lf 3228009) (lf 828747003898052630) (lf 3228009) (lf 3228009)))) (node (node (node (lf 11074183301) (lf 1144013270727770164) (lf 7305766421785276301338) (lf 11074183301)) (node (lf 12416508069) (lf 1026915279751790636) (lf 12416508069) (lf 12416508069)) (node (lf 110514207752328) (lf 1035944469373550656) (lf 110514207752328) (lf 110514207752328)) (node (lf 66528037642341) (lf 8781505937789120135176) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 5435957261) (lf 1035937872303685643) (lf 792723700276658212) (lf 5435957261)) (node (lf 12819226791) (lf 1116991671687888948) (lf 12819226791) (lf 12819226791)) (node (lf 53331750395921) (lf 8486457149184428113996) (lf 53331750395921) (lf 53331750395921)) (node (lf 2023603) (lf 7674566187574735667212) (lf 2023603) (lf 2023603))) (node (node (lf 5972860937) (lf 1144040758250029158) (lf 8781541988576371720240) (lf 5972860937)) (node (lf 12819325083) (lf 1116991671688314932) (lf 12819325083) (lf 12819325083)) (node (lf 531476438982377494) (lf 9150621011627589025888) (lf 531476438982377494) (lf 531476438982377494)) (node (lf 3260687) (lf 828750302298767380) (lf 3260687) (lf 3260687))) (node (node (lf 14966841503) (lf 1026906483658850332) (lf 936857580050448454) (lf 14966841503)) (node (lf 97926090784102505085681668) (lf 1117018059967332406) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 53332690018385) (lf 5903651732698609958920) (lf 53332690018385) (lf 53332690018385)) (node (lf 810733698323546123) (lf 7010510428015306260502) (lf 810733698323546123) (lf 810733698323546123)))) (node (node (node (lf 13490069641) (lf 126450682740747) (lf 747685504979615776) (lf 13490069641)) (node (lf 58827026571307) (lf 7822320301741961707564) (lf 58827026571307) (lf 58827026571307)) (node (lf 981897982156300426) (lf 125351439925312) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 69826572574827) (lf 74773770731528) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 14027202705) (lf 1080980467862077524) (lf 7453277330577507614758) (lf 14027202705)) (node (lf 16174686381) (lf 1116991671687970868) (lf 16174686381) (lf 16174686381)) (node (lf 132505178579089) (lf 9150621000632472748108) (lf 132505178579089) (lf 132505178579089)) (node (lf 17114800375) (lf 7453250294686092181516) (lf 17114800375) (lf 17114800375))) (node (node (lf 120409073901723) (lf 1144050653854679160) (lf 108864000032838) (lf 120409073901723)) (node (lf 69823350956091) (lf 109955995140150) (lf 69823350956091) (lf 69823350956091)) (node (lf 5973385289) (lf 9372063007504822370404) (lf 5973385289) (lf 5973385289)) (node (lf 3227943) (lf 828753600833699860) (lf 3227943) (lf 3227943))) (node (node (lf 123156108132496) (lf 9150503880653881835548) (lf 1071978764487688286) (lf 123156108132496)) (node (lf 125907840311429) (lf 1008908577555349562) (lf 125907840311429) (lf 125907840311429)) (node (lf 7181475939) (lf 7674566185375712411656) (lf 7181475939) (lf 7181475939)) (node (lf 1116978478555529244) (lf 891813891356016662) (lf 1116978478555529244) (lf 1116978478555529244))))) (node (node (node (node (lf 1597573) (lf 1116987274648551468) (lf 1071939182068957206) (lf 1597573)) (node (lf 55528894341157) (lf 9150593952646429409308) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535120453701) (lf 8486511182484352008250) (lf 44535120453701) (lf 44535120453701)) (node (lf 125909249589412) (lf 6494019600652427411464) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 112710479093893) (lf 1080966172666970123) (lf 7674728328156437577760) (lf 112710479093893)) (node (lf 26391299309580) (lf 8486511174787770613804) (lf 26391299309580) (lf 26391299309580)) (node (lf 114362968211596) (lf 954873079279550536) (lf 114362968211596) (lf 114362968211596)) (node (lf 1080995317645164718) (lf 8781316788803793485836) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 5704687637) (lf 1035951066443415563) (lf 909818391173873702) (lf 5704687637)) (node (lf 3557064724) (lf 8486457135990288580660) (lf 3557064724) (lf 3557064724)) (node (lf 14698569923) (lf 9150611997831264501844) (lf 14698569923) (lf 14698569923)) (node (lf 140204310257855) (lf 891789699013197836) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 86322065875085) (lf 8412526031313100505116) (lf 891817185730150462) (lf 86322065875085)) (node (lf 4362584096) (lf 954875276826345526) (lf 4362584096) (lf 4362584096)) (node (lf 122060489179290) (lf 7453115184498247565320) (lf 122060489179290) (lf 122060489179290)) (node (lf 3293511) (lf 7674755343157132083220) (lf 3293511) (lf 3293511)))) (node (node (node (lf 2483134469) (lf 1008905281906409524) (lf 7674593216869081333786) (lf 2483134469)) (node (lf 125905692565637) (lf 8264952087519248678956) (lf 125905692565637) (lf 125905692565637)) (node (lf 57730333810761) (lf 981894675969933376) (lf 57730333810761) (lf 57730333810761)) (node (lf 131407143297191) (lf 855785093397463048) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1695883) (lf 9329000512) (lf 1071944679627227168) (lf 1695883)) (node (lf 4228243499) (lf 9372062976718496792620) (lf 4228243499) (lf 4228243499)) (node (lf 14966972619) (lf 9371972920119112007752) (lf 14966972619) (lf 14966972619)) (node (lf 132507124760752) (lf 7453178237092054122508) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 86871553228934) (lf 1117018061242564708) (lf 855777394668585002) (lf 86871553228934)) (node (lf 531458844581478422) (lf 9150593965840568942644) (lf 531458844581478422) (lf 531458844581478422)) (node (lf 14295793812) (lf 9150621008329054142554) (lf 14295793812) (lf 14295793812)) (node (lf 3211529) (lf 8781325800401094754324) (lf 3211529) (lf 3211529))) (node (node (lf 4228112407) (lf 1080949679992520732) (lf 7674737355146901635140) (lf 4228112407)) (node (lf 15235375299) (lf 1035947767908483126) (lf 15235375299) (lf 15235375299)) (node (lf 123710025195679) (lf 6124994647185017716744) (lf 123710025195679) (lf 123710025195679)) (node (lf 3244399) (lf 828750302432985110) (lf 3244399) (lf 3244399)))) (node (node (node (lf 1105927) (lf 9328656438) (lf 891797394520850458) (lf 1105927)) (node (lf 12416508041) (lf 1116987273641377836) (lf 12416508041) (lf 12416508041)) (node (lf 58829174317131) (lf 1144030862041055296) (lf 58829174317131) (lf 58829174317131)) (node (lf 13282160193960349040712) (lf 882780300735184904) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 3288604689) (lf 1026932874555457612) (lf 855774095059959844) (lf 3288604689)) (node (lf 62126769446959) (lf 837768493851426868) (lf 62126769446959) (lf 62126769446959)) (node (lf 101553901283135817486237712) (lf 9371900864724097204300) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 135255098540210) (lf 7010501415318493364236) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 48380659269640) (lf 131950724382826) (lf 882809992917844030) (lf 48380659269640)) (node (lf 855786745484361882) (lf 9372062981116543303732) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 8120901717) (lf 1144037459111002208) (lf 8120901717) (lf 8120901717)) (node (lf 3195163) (lf 7453205263087864905748) (lf 3195163) (lf 3195163))) (node (node (lf 35736342732817) (lf 1116978477548437532) (lf 108858631192646) (lf 35736342732817)) (node (lf 125907571876035) (lf 1117019159478976566) (lf 125907571876035) (lf 125907571876035)) (node (lf 53332622901328) (lf 6493947543058389352456) (lf 53332622901328) (lf 53332622901328)) (node (lf 837755296490422283) (lf 8781397859094644441110) (lf 837755296490422283) (lf 837755296490422283)))) (node (node (node (lf 221195) (lf 131950455947318) (lf 7305703374689027883040) (lf 221195)) (node (lf 90067113590792198824411146) (lf 8265060173910305767468) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535388921925) (lf 126450951569472) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129856897071) (lf 5534689831825006821388) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1812127763) (lf 1117009265149542484) (lf 909828290939273254) (lf 1812127763)) (node (lf 1466419) (lf 8265042163909842763828) (lf 1466419) (lf 1466419)) (node (lf 132506252353681) (lf 9372062994310682837068) (lf 132506252353681) (lf 132506252353681)) (node (lf 2039929) (lf 7010555458514021908492) (lf 2039929) (lf 2039929))) (node (node (lf 8043618172539944263818) (lf 7379472334386467536924) (lf 111063023288394) (lf 8043618172539944263818)) (node (lf 69823350956079) (lf 123151745286198) (lf 69823350956079) (lf 69823350956079)) (node (lf 8120967257) (lf 9372026979807314968678) (lf 8120967257) (lf 8120967257)) (node (lf 3244331) (lf 765693306419363860) (lf 3244331) (lf 3244331))) (node (node (lf 2886000675) (lf 8412670146501176623132) (lf 2886000675) (lf 2886000675)) (node (lf 8412634141899923931268) (lf 1116994970222854202) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15504023779) (lf 6272631650169745866760) (lf 15504023779) (lf 15504023779)) (node (lf 1144000076588236828) (lf 101165136936982) (lf 1144000076588236828) (lf 1144000076588236828)))))) (node (node (node (node (node (lf 286725) (lf 94567328645164) (lf 8191210135125922136086) (lf 286725)) (node (lf 11476983971) (lf 9371900838335818137628) (lf 11476983971) (lf 11476983971)) (node (lf 5302198343) (lf 9150485882748046737466) (lf 5302198343) (lf 5302198343)) (node (lf 1035953273856082082) (lf 8191093033839028895752) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 1400971) (lf 139647037456438) (lf 855785095008075808) (lf 1400971)) (node (lf 6862972516324592599178) (lf 9371864818334892130348) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 43985633099788) (lf 136347495776320) (lf 43985633099788) (lf 43985633099788)) (node (lf 110621361578709332299202606) (lf 6272559594774731063308) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 14161191059) (lf 1035947770391609434) (lf 1071957877524906022) (lf 14161191059)) (node (lf 3959873587) (lf 9150485879449511854132) (lf 3959873587) (lf 3959873587)) (node (lf 8855446076609906933904) (lf 9150566961834990714964) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 2040054) (lf 101164465717260) (lf 2040054) (lf 2040054))) (node (node (lf 18143888236557) (lf 8412490002516081475612) (lf 130854232637528) (lf 18143888236557)) (node (lf 96114251522628260181950494) (lf 139646432968758) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 50033349713947) (lf 5460866824533992112136) (lf 50033349713947) (lf 50033349713947)) (node (lf 3244337) (lf 101165002588180) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1335435) (lf 837768490630152203) (lf 7010483408616565243930) (lf 1335435)) (node (lf 10773348927598900822020) (lf 9371972895929856196636) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 57729796874311) (lf 8855464078357723643962) (lf 57729796874311) (lf 57729796874311)) (node (lf 61029942616103) (lf 765686709349597192) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 7527046286980976582794) (lf 1144016569262653498) (lf 7674737335355692335136) (lf 7527046286980976582794)) (node (lf 11611234469) (lf 8486529189186280128556) (lf 11611234469) (lf 11611234469)) (node (lf 7449747535) (lf 981894677043822664) (lf 7449747535) (lf 7449747535)) (node (lf 62129856913489) (lf 6493929530858903093260) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 117110136348821) (lf 1117015862219309152) (lf 8781650069469870669862) (lf 117110136348821)) (node (lf 12416622757) (lf 8265123228703135580212) (lf 12416622757) (lf 12416622757)) (node (lf 46734814781461) (lf 1117009263874359380) (lf 46734814781461) (lf 46734814781461)) (node (lf 140203706269886) (lf 5682272796012252938260) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 10805813389) (lf 9371756723147742019612) (lf 909831585313407038) (lf 10805813389)) (node (lf 5033730115) (lf 1117004865827602486) (lf 5033730115) (lf 5033730115)) (node (lf 69825498701915) (lf 5682263782215928414216) (lf 69825498701915) (lf 69825498701915)) (node (lf 3260747) (lf 8781587009179482718228) (lf 3260747) (lf 3260747)))) (node (node (node (lf 9463472261) (lf 98965107064884) (lf 7453250302382673575962) (lf 9463472261)) (node (lf 10847144907794593103878) (lf 9371756731943835041836) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 114912455614661) (lf 1080973869248479296) (lf 114912455614661) (lf 114912455614661)) (node (lf 1108016365720617126) (lf 999900281473581064) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1695903) (lf 136348770959424) (lf 7453250307880231714852) (lf 1695903)) (node (lf 11879702699) (lf 954862082686631988) (lf 11879702699) (lf 11879702699)) (node (lf 1712209) (lf 1080973869248757832) (lf 1712209) (lf 1712209)) (node (lf 974899) (lf 6051252709085342334988) (lf 974899) (lf 974899))) (node (node (lf 1543675913) (lf 126453166194790) (lf 855785096081817648) (lf 1543675913)) (node (lf 34638576050203) (lf 9150611980239078457396) (lf 34638576050203) (lf 34638576050203)) (node (lf 5973270551) (lf 9372063002007264231514) (lf 5973270551) (lf 5973270551)) (node (lf 3244301) (lf 7010456383720266088468) (lf 3244301) (lf 3244301))) (node (node (lf 12819112095) (lf 8264979100320919928860) (lf 8191291225207982391364) (lf 12819112095)) (node (lf 46734412161093) (lf 1035951066443415606) (lf 46734412161093) (lf 46734412161093)) (node (lf 1144037465621479630) (lf 7305586267904576503816) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3187075) (lf 8191075027137100775446) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1122439) (lf 116557292929078) (lf 7305649331493499338784) (lf 1122439)) (node (lf 828759099600830600) (lf 9371783753541599313964) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 99739700883462732043010058) (lf 1026943867054456896) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 58830516477995) (lf 891787499989942280) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 11879456909) (lf 1117004866834595916) (lf 7010528451209908797478) (lf 11879456909)) (node (lf 11215908654132681342992) (lf 954862082686713908) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 123709085573321) (lf 9371954907919625748556) (lf 123709085573321) (lf 123709085573321)) (node (lf 8121147447) (lf 828753600296828940) (lf 8121147447) (lf 8121147447))) (node (node (lf 85232590957989897410068490) (lf 139647305891946) (lf 999903583229689918) (lf 85232590957989897410068490)) (node (lf 1482909) (lf 981886979388424246) (lf 1482909) (lf 1482909)) (node (lf 8120901705) (lf 9150621013826612281444) (lf 8120901705) (lf 8120901705)) (node (lf 3178785) (lf 8781370836397368541204) (lf 3178785) (lf 3178785))) (node (node (lf 87046201075363972919820304) (lf 8486403079600620503068) (lf 111057654448202) (lf 87046201075363972919820304)) (node (lf 125907840344261) (lf 1117024657037197366) (lf 125907840344261) (lf 125907840344261)) (node (lf 123710025113761) (lf 693629116385280008) (lf 123710025113761) (lf 123710025113761)) (node (lf 1026906483658555403) (lf 7010555464011580047382) (lf 1026906483658555403) (lf 1026906483658555403))))) (node (node (node (node (lf 286739) (lf 981879286095626284) (lf 891795195497594902) (lf 286739)) (node (lf 15235113123) (lf 981870487788011548) (lf 15235113123) (lf 15235113123)) (node (lf 127007083520195) (lf 8265096210403906191418) (lf 127007083520195) (lf 127007083520195)) (node (lf 57181383442500) (lf 7010510420318724866056) (lf 57181383442500) (lf 57181383442500))) (node (node (lf 42334217805837) (lf 102263910039610) (lf 999900283084193824) (lf 42334217805837)) (node (lf 837765199679471754) (lf 954857686116761644) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 114912724082829) (lf 8412634141893413404744) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507192058031) (lf 7231790286609372577804) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 12013756563) (lf 1117012563415990362) (lf 8191210143922015158310) (lf 12013756563)) (node (lf 12550824083) (lf 8486421107193269551156) (lf 12550824083) (lf 12550824083)) (node (lf 6107603027) (lf 1008922871877861460) (lf 6107603027) (lf 6107603027)) (node (lf 2089087) (lf 855760900920426508) (lf 2089087) (lf 2089087))) (node (node (lf 17594132414484) (lf 9150359765465805717532) (lf 7305793463174249873470) (lf 17594132414484)) (node (lf 139650796044462) (lf 1008916274136809526) (lf 139650796044462) (lf 139650796044462)) (node (lf 423388398255423514) (lf 6051162634893771505672) (lf 423388398255423514) (lf 423388398255423514)) (node (lf 3350935) (lf 7674728321559367811092) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597603) (lf 900818886352863243) (lf 720660608680460314) (lf 1597603)) (node (lf 125905692565667) (lf 1116978477548781596) (lf 125905692565667) (lf 125905692565667)) (node (lf 57729259986953) (lf 9150620990736868098106) (lf 57729259986953) (lf 57729259986953)) (node (lf 61029808136231) (lf 7305703361494888349704) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1187979) (lf 123154362794048) (lf 909815091565248544) (lf 1187979)) (node (lf 792728653582860428) (lf 9371972904725949218860) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7449731143) (lf 8855446071655795523656) (lf 7449731143) (lf 7449731143)) (node (lf 62129789796432) (lf 6125012663782550487052) (lf 62129789796432) (lf 62129789796432))) (node (node (lf 954862087519248530) (lf 1144037459983581280) (lf 792726999885283370) (lf 954862087519248530)) (node (lf 828761849185206420) (lf 8855419039062914973748) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 46734747664404) (lf 8412724223781565628506) (lf 46734747664404) (lf 46734747664404)) (node (lf 3227907) (lf 828744804740546580) (lf 3227907) (lf 3227907))) (node (node (lf 2214846491) (lf 918820090991263772) (lf 8781587032269226901566) (lf 2214846491)) (node (lf 13624713411) (lf 1035944469373550646) (lf 13624713411) (lf 13624713411)) (node (lf 69825498701903) (lf 7010429355525432049672) (lf 69825498701903) (lf 69825498701903)) (node (lf 3244369) (lf 1071938082557460500) (lf 3244369) (lf 3244369)))) (node (node (node (lf 10000375941) (lf 1080962875944468532) (lf 7010555466210603302938) (lf 10000375941)) (node (lf 15503581351) (lf 954857684640120876) (lf 15503581351) (lf 15503581351)) (node (lf 114362699792580) (lf 1117004865827602496) (lf 114362699792580) (lf 114362699792580)) (node (lf 66528037642343) (lf 7453340364479616499720) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1140957193) (lf 954873081225707592) (lf 7010555471708161441828) (lf 1140957193)) (node (lf 11745452199) (lf 1035926877187260468) (lf 11745452199) (lf 11745452199)) (node (lf 53331750395977) (lf 9372026963314640552008) (lf 53331750395977) (lf 53331750395977)) (node (lf 64877763379250) (lf 7231844329804901122060) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 5972877321) (lf 1117019160485757030) (lf 891809489148756016) (lf 5972877321)) (node (lf 32438948806682) (lf 9150620987438333214772) (lf 32438948806682) (lf 32438948806682)) (node (lf 531476438982475846) (lf 9150612004428334268512) (lf 531476438982475846) (lf 531476438982475846)) (node (lf 3162383) (lf 8781343814799604269076) (lf 3162383) (lf 3162383))) (node (node (lf 14966579355) (lf 954848888547180572) (lf 909835982286176326) (lf 14966579355)) (node (lf 55531042086981) (lf 1035953265466703926) (lf 55531042086981) (lf 55531042086981)) (node (lf 1144037465621381278) (lf 8191029983444245594120) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 136348502523915) (lf 828752501456273430) (lf 136348502523915) (lf 136348502523915)))) (node (node (node (lf 1122313) (lf 125353386082358) (lf 828753601639006240) (lf 1122313)) (node (lf 101166882275464) (lf 1008900880973955116) (lf 101166882275464) (lf 101166882275464)) (node (lf 120410416439491) (lf 1117015860944044096) (lf 120410416439491) (lf 120410416439491)) (node (lf 58830449360938) (lf 936823495189987336) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 14026940553) (lf 1026937269984591883) (lf 8781415882289246978086) (lf 14026940553)) (node (lf 132503030849709) (lf 1035926877187342388) (lf 132503030849709) (lf 132503030849709)) (node (lf 132505178579145) (lf 9150611993433217990732) (lf 132505178579145) (lf 132505178579145)) (node (lf 974951) (lf 7010528436916257636364) (lf 974951) (lf 974951))) (node (node (lf 120409073885339) (lf 1144046255204073483) (lf 107764488405060) (lf 120409073885339)) (node (lf 35738356244535) (lf 1080966172666970166) (lf 35738356244535) (lf 35738356244535)) (node (lf 66526963769429) (lf 1144039658134257764) (lf 66526963769429) (lf 66526963769429)) (node (lf 3309861) (lf 7305649324896429572116) (lf 3309861) (lf 3309861))) (node (node (lf 1008894837821505680) (lf 8412634117704157593628) (lf 1071971067906162768) (lf 1008894837821505680)) (node (lf 125907571875973) (lf 918836583665762362) (lf 125907571875973) (lf 125907571875973)) (node (lf 15101198496) (lf 7010483398720960593928) (lf 15101198496) (lf 15101198496)) (node (lf 1035913685531148316) (lf 8191147084731138834454) (lf 1035913685531148316) (lf 1035913685531148316))))) (node (node (node (node (lf 1138821) (lf 1080958476085461003) (lf 936831192845123606) (lf 1138821)) (node (lf 55528357404707) (lf 8486511165991677591580) (lf 55528357404707) (lf 55528357404707)) (node (lf 1035941177416278150) (lf 8855419042361449857082) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 125909316706469) (lf 8191102041038283653128) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 81000834017453136398098442) (lf 1008908580441292858) (lf 8191210140623480274976) (lf 81000834017453136398098442)) (node (lf 24741897609229) (lf 981879283881033772) (lf 24741897609229) (lf 24741897609229)) (node (lf 936861435992506508) (lf 8265096218100487585864) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 140203773452463) (lf 666609716570521612) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 29139004465171) (lf 1026943869403299936) (lf 891803991590617126) (lf 29139004465171)) (node (lf 3557179428) (lf 8043735278220454035508) (lf 3557179428) (lf 3557179428)) (node (lf 14698586323) (lf 8486529211176512684116) (lf 14698586323) (lf 14698586323)) (node (lf 69826907979838) (lf 7453376395475658784780) (lf 69826907979838) (lf 69826907979838))) (node (node (lf 88521223397525) (lf 7822230220953321111580) (lf 882809987549134910) (lf 88521223397525)) (node (lf 1144019321196232862) (lf 1080973869248479286) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 120410684874907) (lf 828739306377019400) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162439) (lf 891794095985967124) (lf 3162439) (lf 3162439)))) (node (node (node (lf 2483101701) (lf 954862086377865268) (lf 828753601236353050) (lf 2483101701)) (node (lf 12148056197) (lf 810742494550982700) (lf 12148056197) (lf 12148056197)) (node (lf 57730333745221) (lf 9372026955618059157562) (lf 57730333745221) (lf 57730333745221)) (node (lf 131407143526599) (lf 8191147077034557440008) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1695889) (lf 126450682822667) (lf 8781587015776552484896) (lf 1695889)) (node (lf 4228259887) (lf 1116987273641803820) (lf 4228259887) (lf 4228259887)) (node (lf 14966989007) (lf 1026930673317609544) (lf 14966989007) (lf 14966989007)) (node (lf 132507191877809) (lf 7010456379322219577356) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1237015) (lf 1080989263955099748) (lf 7305766430581369323562) (lf 1237015)) (node (lf 531458844581576742) (lf 8486511179185817124916) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 14295908500) (lf 8486529214475047567450) (lf 14295908500) (lf 14295908500)) (node (lf 3318163) (lf 675621313871790100) (lf 3318163) (lf 3318163))) (node (node (lf 2080595991) (lf 1026906483658768412) (lf 999903577860980798) (lf 2080595991)) (node (lf 14161600707) (lf 1144030862041055286) (lf 14161600707) (lf 14161600707)) (node (lf 8523603999) (lf 666607518621007880) (lf 8523603999) (lf 8523603999)) (node (lf 3309929) (lf 7010456384819777716246) (lf 3309929) (lf 3309929)))) (node (node (node (lf 13221666949) (lf 102258474139659) (lf 7453340374375221149722) (lf 13221666949)) (node (lf 11208532105) (lf 1035922479140749356) (lf 11208532105) (lf 11208532105)) (node (lf 114362699792520) (lf 116555346772032) (lf 114362699792520) (lf 114362699792520)) (node (lf 62129454227529) (lf 7305793433487435923464) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 2214731785) (lf 1117002667811340360) (lf 792723701350400036) (lf 2214731785)) (node (lf 16040452263) (lf 1144013269854765108) (lf 16040452263) (lf 16040452263)) (node (lf 62128917192777) (lf 954875278302806092) (lf 62128917192777) (lf 62128917192777)) (node (lf 1859795) (lf 720652912099065868) (lf 1859795) (lf 1859795))) (node (node (lf 5972959241) (lf 1144040757645852683) (lf 936845485422542896) (lf 5972959241)) (node (lf 12550824091) (lf 1144013269855191092) (lf 12550824091) (lf 12550824091)) (node (lf 531476438579724310) (lf 9371981940512506298464) (lf 531476438579724310) (lf 531476438579724310)) (node (lf 3293455) (lf 7010483405318030360596) (lf 3293455) (lf 3293455))) (node (node (lf 1318945) (lf 1035913683047809052) (lf 936857581124190278) (lf 1318945)) (node (lf 97926681079912863791333380) (lf 1144039658134208566) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 53332690018337) (lf 6051225685288554807304) (lf 53332690018337) (lf 53332690018337)) (node (lf 810733704162213916) (lf 7305658333195195957270) (lf 810733704162213916) (lf 810733704162213916)))) (node (node (node (lf 900799099506311300) (lf 126453166161974) (lf 747685506053357600) (lf 900799099506311300)) (node (lf 58827831877675) (lf 8412616112101741101100) (lf 58827831877675) (lf 58827831877675)) (node (lf 981896882577490058) (lf 1080989262411497536) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 62129856929839) (lf 1071931485487562760) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1204243) (lf 1080980466318344203) (lf 855785095410728998) (lf 1204243)) (node (lf 132503030833297) (lf 1144013269854847028) (lf 132503030833297) (lf 132503030833297)) (node (lf 132506252353737) (lf 9371981929517390020684) (lf 132506252353737) (lf 132506252353737)) (node (lf 16712130791) (lf 765688908372852748) (lf 16712130791) (lf 16712130791))) (node (node (lf 120409073868947) (lf 1144050654123114616) (lf 1071965575314260038) (lf 120409073868947)) (node (lf 35738356211759) (lf 112155286831158) (lf 35738356211759) (lf 35738356211759)) (node (lf 8120901717) (lf 1117019159479009382) (lf 8120901717) (lf 8120901717)) (node (lf 3309863) (lf 7674593213570546450452) (lf 3309863) (lf 3309863))) (node (node (lf 123156108116112) (lf 9371864809538799108124) (lf 123156108116112) (lf 123156108116112)) (node (lf 125908377182341) (lf 1026922976333267002) (lf 125908377182341) (lf 125908377182341)) (node (lf 6778806339) (lf 720650713075810312) (lf 6778806339) (lf 6778806339)) (node (lf 1116978477548142603) (lf 909828289865531414) (lf 1116978477548142603) (lf 1116978477548142603))))) (node (node (node (node (lf 1204359) (lf 1116987274916986924) (lf 1071939182069088278) (lf 1204359)) (node (lf 55528357404677) (lf 9371954881531346681884) (lf 55528357404677) (lf 55528357404677)) (node (lf 48933166964805) (lf 8855446063959214129210) (lf 48933166964805) (lf 48933166964805)) (node (lf 125909249589412) (lf 828755799051681800) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 112711552835717) (lf 1116994970222804999) (lf 882793493800976416) (lf 112711552835717)) (node (lf 24741830492172) (lf 1008900881645305900) (lf 24741830492172) (lf 24741830492172)) (node (lf 1695823) (lf 8855392028460266979400) (lf 1695823) (lf 1695823)) (node (lf 1144046262788145326) (lf 5682272791614206427148) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 46732801187861) (lf 1035951068926492768) (lf 8781559997477323096102) (lf 46732801187861)) (node (lf 12416622771) (lf 954862084163272756) (lf 12416622771) (lf 12416622771)) (node (lf 14698569875) (lf 9371972926716181774420) (lf 14698569875) (lf 14698569875)) (node (lf 140203773386943) (lf 8781541968785162420236) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10537361557) (lf 8486313007608072929308) (lf 8191246185913173721150) (lf 10537361557)) (node (lf 35738289045536) (lf 1008918473160097846) (lf 35738289045536) (lf 35738289045536)) (node (lf 120410617757850) (lf 630578720528236552) (lf 120410617757850) (lf 120410617757850)) (node (lf 3342663) (lf 909808494495481876) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4630618117) (lf 1026919677798285323) (lf 8191102050933888303130) (lf 4630618117)) (node (lf 8412526040113556504708) (lf 8412526040109193527340) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933703852041) (lf 1008916274136809536) (lf 48933703852041) (lf 48933703852041)) (node (lf 1108016365720846534) (lf 891813890416492552) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1302663) (lf 131950455947328) (lf 828753601907441700) (lf 1302663)) (node (lf 7449468971) (lf 837768490630168628) (lf 7449468971) (lf 7449468971)) (node (lf 16040714443) (lf 1035937872572366920) (lf 16040714443) (lf 16040714443)) (node (lf 132507124760752) (lf 693631314334793740) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 86871553228934) (lf 1144039658738401380) (lf 8781505956480817807402) (lf 86871553228934)) (node (lf 16711622837) (lf 9371954894725486215220) (lf 16711622837) (lf 16711622837)) (node (lf 5973368903) (lf 9371981937213971415130) (lf 5973368903) (lf 5973368903)) (node (lf 3227913) (lf 5903651739295679725588) (lf 3227913) (lf 3227913))) (node (node (lf 6375596055) (lf 1116978477548355612) (lf 891820484265033796) (lf 6375596055)) (node (lf 8338874188302428700867) (lf 1080983764853276726) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 140202833862863) (lf 6272568599774962565128) (lf 140202833862863) (lf 140202833862863)) (node (lf 3285391) (lf 7010483406417541988374) (lf 3285391) (lf 3285391)))) (node (node (node (lf 73735) (lf 109955995058183) (lf 8191246166121964421146) (lf 73735)) (node (lf 12416589989) (lf 1144008871808253996) (lf 12416589989) (lf 12416589989)) (node (lf 58829040083011) (lf 1026940568519524416) (lf 58829040083011) (lf 58829040083011)) (node (lf 13282196226605860044872) (lf 7453376393276635529224) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 5436088337) (lf 1035940071326973963) (lf 8191210142822503530532) (lf 5436088337)) (node (lf 35737416605713) (lf 9150422829054728552500) (lf 35737416605713) (lf 35737416605713)) (node (lf 101553901350691461298454544) (lf 9150566957436944203852) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2023543) (lf 7305649320498383061004) (lf 2023543) (lf 2023543))) (node (node (lf 1269787) (lf 136348502524010) (lf 891817192172601406) (lf 1269787)) (node (lf 1532085) (lf 102258876825654) (lf 1532085) (lf 1532085)) (node (lf 729173) (lf 9150666047623862812768) (lf 729173) (lf 729173)) (node (lf 3244315) (lf 7674566191972782178324) (lf 3244315) (lf 3244315))) (node (node (lf 53330676293661) (lf 1144000075715313692) (lf 1071965570348023878) (lf 53330676293661)) (node (lf 117111747289283) (lf 1144040757645852726) (lf 117111747289283) (lf 117111747289283)) (node (lf 53332622901280) (lf 828747002958528520) (lf 53332622901280) (lf 53332622901280)) (node (lf 85766202163211) (lf 6494019608349008805910) (lf 85766202163211) (lf 85766202163211)))) (node (node (node (lf 352267) (lf 131950724382774) (lf 7674638256163890004000) (lf 352267)) (node (lf 90068884478223274941366282) (lf 8412634126500250615852) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535388921869) (lf 1080990361923141696) (lf 44535388921869) (lf 44535388921869)) (node (lf 69826572574767) (lf 5682263784414951669772) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 5570224147) (lf 1144030862645379156) (lf 936849888703545382) (lf 5570224147)) (node (lf 3691421747) (lf 8412616116499787612212) (lf 3691421747) (lf 3691421747)) (node (lf 8855446076609906966728) (lf 8265123246295321624660) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 66528373178456) (lf 7305703363693911605260) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 8043618171440365453450) (lf 7527046286976412385308) (lf 114361558040656) (lf 8043618171440365453450)) (node (lf 69823350956063) (lf 125351036977206) (lf 69823350956063) (lf 69823350956063)) (node (lf 8120901705) (lf 9372063008604333998182) (lf 8120901705) (lf 8120901705)) (node (lf 3260715) (lf 7674638249566820237332) (lf 3260715) (lf 3260715))) (node (node (lf 11208532131) (lf 8486457122796149047324) (lf 11208532131) (lf 11208532131)) (node (lf 8412670170696942895236) (lf 7822320309438543102010) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15369789635) (lf 6493992579054663139336) (lf 15369789635) (lf 15369789635)) (node (lf 810742494416699403) (lf 1071957876451164182) (lf 810742494416699403) (lf 810742494416699403)))))) (node (node (node (node (node (lf 548869) (lf 954857688062918700) (lf 855766399552307222) (lf 548869)) (node (lf 12013854883) (lf 8265123215508996046876) (lf 12013854883) (lf 12013854883)) (node (lf 6912811079) (lf 9371846811632964010042) (lf 6912811079) (lf 6912811079)) (node (lf 1876069) (lf 8781388844198808289288) (lf 1876069) (lf 1876069))) (node (node (lf 1663115) (lf 139646432886795) (lf 891813892027105312) (lf 1663115)) (node (lf 783720904639398026) (lf 8265096202707324796972) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 42336164282380) (lf 1117024657037197376) (lf 42336164282380) (lf 42336164282380)) (node (lf 110621361574202983892762670) (lf 6493920523659648335884) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 10403111059) (lf 119856096428122) (lf 7305766428382346068006) (lf 10403111059)) (node (lf 12148170915) (lf 9371846808334429126708) (lf 12148170915) (lf 12148170915)) (node (lf 8855446076609772716176) (lf 9371927890719907987540) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 16712122552) (lf 101164465848332) (lf 16712122552) (lf 16712122552))) (node (node (lf 15944730714125) (lf 8486276978811053899804) (lf 122058139566174) (lf 15944730714125)) (node (lf 140200551866543) (lf 918844280247222326) (lf 140200551866543) (lf 140200551866543)) (node (lf 51683154083914) (lf 5534653800828964536328) (lf 51683154083914) (lf 51683154083914)) (node (lf 3260721) (lf 7674701299961603538964) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1597579) (lf 98960341893131) (lf 7231844337501482516506) (lf 1597579)) (node (lf 11611185315) (lf 1035913683316555804) (lf 11611185315) (lf 11611185315)) (node (lf 44535120453641) (lf 9150611983537613340730) (lf 44535120453641) (lf 44535120453641)) (node (lf 57731273252903) (lf 8191120055436793167880) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 7527046286980775231620) (lf 109960223064128) (lf 891800693055733792) (lf 7527046286980775231620)) (node (lf 11879686309) (lf 1026915280154820652) (lf 11879686309) (lf 11879686309)) (node (lf 5302214727) (lf 9150566955237920948296) (lf 5302214727) (lf 5302214727)) (node (lf 62129856913457) (lf 675616915825278988) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 117110136283269) (lf 1144037459110920199) (lf 7010555475006696325162) (lf 117110136283269)) (node (lf 12416622741) (lf 8412697181293080428596) (lf 12416622741) (lf 12416622741)) (node (lf 48933972254741) (lf 1144030862041235540) (lf 48933972254741) (lf 48933972254741)) (node (lf 1148553160883421374) (lf 5903633724897170210836) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 10537312397) (lf 837755296490635292) (lf 936853182003937342) (lf 10537312397)) (node (lf 5033746499) (lf 981901273039798326) (lf 5033746499) (lf 5033746499)) (node (lf 6510338127) (lf 5903624711100845686792) (lf 6510338127) (lf 6510338127)) (node (lf 3342667) (lf 999880487445659668) (lf 3342667) (lf 3342667)))) (node (node (node (lf 10000343173) (lf 98965375500340) (lf 7674611231267590848538) (lf 10000343173)) (node (lf 10847144912193109417990) (lf 837764092583657516) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 110514274869385) (lf 1117002666804314176) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129454243941) (lf 101164197412872) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1695919) (lf 139647037456448) (lf 765702102512386084) (lf 1695919)) (node (lf 11879702695) (lf 981883680853508148) (lf 11879702695) (lf 11879702695)) (node (lf 53331750412365) (lf 1117002666804592712) (lf 53331750412365) (lf 53331750412365)) (node (lf 811091) (lf 6272613637970259607564) (lf 811091) (lf 811091))) (node (node (lf 5972877333) (lf 1080990363466727526) (lf 101166881636400) (lf 5972877333)) (node (lf 34088820293674) (lf 9371972909123995729972) (lf 34088820293674) (lf 34088820293674)) (node (lf 6376022039) (lf 8486529217773582450784) (lf 6376022039) (lf 6376022039)) (node (lf 3260685) (lf 7305604288900155785236) (lf 3260685) (lf 3260685))) (node (node (lf 14966595743) (lf 9150422815860589019164) (lf 936856481612562500) (lf 14966595743)) (node (lf 55530505183301) (lf 1080987063388209206) (lf 55530505183301) (lf 55530505183301)) (node (lf 1008928926708908190) (lf 7453160220494521352200) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3219847) (lf 720658410730946582) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1237127) (lf 119856096297014) (lf 7674584212968361459744) (lf 1237127)) (node (lf 101166882275492) (lf 900814488306450476) (lf 101166882275492) (lf 101166882275492)) (node (lf 113813212455107) (lf 1035951066443415616) (lf 113813212455107) (lf 113813212455107)) (node (lf 60480320979018) (lf 8781541966586139164680) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 14026940557) (lf 1117004867103031372) (lf 7305676356389798494246) (lf 14026940557)) (node (lf 11216124826914795126800) (lf 981883680853590068) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 132505178595529) (lf 8486529206778466173004) (lf 132505178595529) (lf 132505178595529)) (node (lf 8523800679) (lf 7010510422517748121612) (lf 8523800679) (lf 8523800679))) (node (node (lf 87421711769747) (lf 1117024658043895920) (lf 104465953521726) (lf 87421711769747)) (node (lf 1417373) (lf 1008908577555300406) (lf 1417373) (lf 1417373)) (node (lf 729161) (lf 9371981942711529554020) (lf 729161) (lf 729161)) (node (lf 3277089) (lf 6272631656766815633428) (lf 3277089) (lf 3277089))) (node (node (lf 123705863954589) (lf 900805694495195164) (lf 8781650089261079969866) (lf 123705863954589)) (node (lf 112713432342661) (lf 1144046255204073526) (lf 112713432342661) (lf 112713432342661)) (node (lf 15101313232) (lf 6272613635771236352008) (lf 15101313232) (lf 15101313232)) (node (lf 1026906486276390940) (lf 7305703369191469744150) (lf 1026906486276390940) (lf 1026906486276390940))))) (node (node (node (node (lf 548899) (lf 1035922481355735084) (lf 891795196571336726) (lf 548899)) (node (lf 8338730055520019054755) (lf 8855419025868775440412) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 927851487757353094) (lf 8412670162993851039802) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 57181383442468) (lf 7305658325498614562824) (lf 57181383442468) (lf 57181383442468))) (node (node (lf 80999653353768227677749252) (lf 900822189115768890) (lf 101165808025632) (lf 80999653353768227677749252)) (node (lf 1417261) (lf 9150539918246993887276) (lf 1417261) (lf 1417261)) (node (lf 112713566560397) (lf 8486421118188385828936) (lf 112713566560397) (lf 112713566560397)) (node (lf 140203907735759) (lf 7305577262904345001996) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 14161240211) (lf 1117012563684425818) (lf 855775195645329446) (lf 14161240211)) (node (lf 837768498751226002) (lf 918833287144243252) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 745555) (lf 8855446078252865290324) (lf 745555) (lf 745555)) (node (lf 69826438225983) (lf 8191210129628363997196) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 17594132414476) (lf 810733698457960476) (lf 7674728344649111994430) (lf 17594132414476)) (node (lf 139650796044446) (lf 1026930672914726966) (lf 139650796044446) (lf 139650796044446)) (node (lf 122610245066955) (lf 6124949611188743929864) (lf 122610245066955) (lf 122610245066955)) (node (lf 3195205) (lf 882786896731209748) (lf 3195205) (lf 3195205)))) (node (node (node (lf 7158066364012550996100) (lf 900818890849321012) (lf 720660609754202138) (lf 7158066364012550996100)) (node (lf 12148121765) (lf 1144000075715657756) (lf 12148121765) (lf 12148121765)) (node (lf 48933703852101) (lf 9371981919621785370682) (lf 48933703852101) (lf 48933703852101)) (node (lf 4353927054535982596166) (lf 7453277314084833198088) (lf 4353927054535982596166) (lf 4353927054535982596166))) (node (node (lf 1187975) (lf 123151745286155) (lf 909815092638990368) (lf 1187975)) (node (lf 1433647) (lf 8855473077860397006892) (lf 1433647) (lf 1433647)) (node (lf 7449862223) (lf 9150593976835685220424) (lf 7449862223) (lf 7449862223)) (node (lf 62129789796400) (lf 6272586616372495335436) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 954862087049461892) (lf 1035953265466703883) (lf 855785095679164458) (lf 954862087049461892)) (node (lf 30239992635415) (lf 9150566944242804670516) (lf 30239992635415) (lf 30239992635415)) (node (lf 48384216432660) (lf 8486511200076538052698) (lf 48384216432660) (lf 48384216432660)) (node (lf 3252619) (lf 7010438369321756573716) (lf 3252619) (lf 3252619))) (node (node (lf 2214846487) (lf 954848888547098652) (lf 999903577189843006) (lf 2214846487)) (node (lf 14161584323) (lf 116555346772022) (lf 14161584323) (lf 14161584323)) (node (lf 69825498701855) (lf 7305577260705321746440) (lf 69825498701855) (lf 69825498701855)) (node (lf 3342673) (lf 5903651740395191353366) (lf 3342673) (lf 3342673)))) (node (node (node (lf 11074117765) (lf 1116991671687872523) (lf 909828290133966874) (lf 11074117765)) (node (lf 1035923583015338118) (lf 981879282806997036) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 936859236700815496) (lf 1008922871206674496) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 62129454243913) (lf 7674701293364533772296) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 2214731789) (lf 1008916276754251848) (lf 7305703376888051138596) (lf 2214731789)) (node (lf 12819226795) (lf 98963160481844) (lf 12819226795) (lf 12819226795)) (node (lf 62127843418185) (lf 9372062992111659581512) (lf 62127843418185) (lf 62127843418185)) (node (lf 2023651) (lf 7305631306099873546252) (lf 2023651) (lf 2023651))) (node (node (lf 2214764553) (lf 1117019159478976523) (lf 8191246178216592326704) (lf 2214764553)) (node (lf 12819325107) (lf 9371981916323250487348) (lf 12819325107) (lf 12819325107)) (node (lf 531476438982475798) (lf 9371972933313251541088) (lf 531476438982475798) (lf 531476438982475798)) (node (lf 3211535) (lf 6125039689778361270292) (lf 3211535) (lf 3211535))) (node (node (lf 12819095703) (lf 981870486714056732) (lf 909835983359918150) (lf 12819095703)) (node (lf 46734412128261) (lf 125351439925302) (lf 46734412128261) (lf 46734412128261)) (node (lf 1144036915530023070) (lf 675614717875765256) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 774704900767711243) (lf 738672808166719510) (lf 774704900767711243) (lf 774704900767711243)))) (node (node (node (lf 9740205138888510980100) (lf 125353654517814) (lf 7305658338692754096160) (lf 9740205138888510980100)) (node (lf 101166882259080) (lf 1116987273641459756) (lf 101166882259080) (lf 101166882259080)) (node (lf 8043708269824413548682) (lf 1144037459110920256) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1957999) (lf 936823496263729160) (lf 1957999) (lf 1957999))) (node (node (lf 11879587985) (lf 1035944469373550603) (lf 828759099599880230) (lf 11879587985)) (node (lf 16174686383) (lf 98963160563764) (lf 16174686383) (lf 16174686383)) (node (lf 132506252353741) (lf 9371972922318135263308) (lf 132506252353741) (lf 132506252353741)) (node (lf 7986798647) (lf 7231889365801174908940) (lf 7986798647) (lf 7986798647))) (node (node (lf 102815008776339) (lf 1144046256076603504) (lf 936857586492899398) (lf 102815008776339)) (node (lf 35738356244527) (lf 1116994970222805046) (lf 35738356244527) (lf 35738356244527)) (node (lf 6510288981) (lf 9150666049822886068324) (lf 6510288981) (lf 6510288981)) (node (lf 3162407) (lf 7674584206371291693076) (lf 3162407) (lf 3162407))) (node (node (lf 123156108132508) (lf 8486421093999130017820) (lf 122052770775128) (lf 123156108132508)) (node (lf 125908377247941) (lf 954865381221597242) (lf 125908377247941) (lf 125908377247941)) (node (lf 1859683) (lf 7231844327605877866504) (lf 1859683) (lf 1859683)) (node (lf 85770967531548) (lf 8781442895090918227990) (lf 85770967531548) (lf 85770967531548))))) (node (node (node (node (lf 1204357) (lf 1080958477897957420) (lf 999881586957287446) (lf 1204357)) (node (lf 55528894275619) (lf 1008892085552283676) (lf 55528894275619) (lf 55528894275619)) (node (lf 1035941177349128326) (lf 9150566947541339553850) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15369781444) (lf 747672311913824264) (lf 15369781444) (lf 15369781444))) (node (node (lf 112710479126669) (lf 1035930175722176523) (lf 855771897110446112) (lf 112710479126669)) (node (lf 26941055082509) (lf 9150566939844758159404) (lf 26941055082509) (lf 26941055082509)) (node (lf 114362968260748) (lf 8412670170690432434248) (lf 114362968260748) (lf 114362968260748)) (node (lf 1144046262788341966) (lf 8191020978444014092300) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 3557007381) (lf 1026943869671735392) (lf 8191246172719034187814) (lf 3557007381)) (node (lf 3557179412) (lf 8265096207105371308084) (lf 3557179412) (lf 3557179412)) (node (lf 14295916739) (lf 1026937270387376212) (lf 14295916739) (lf 14295916739)) (node (lf 69826371108926) (lf 891789697939456012) (lf 69826371108926) (lf 69826371108926))) (node (node (lf 88521223397517) (lf 8043591149838238384156) (lf 8781532989073698357310) (lf 88521223397517)) (node (lf 35738356162593) (lf 1117002666804314166) (lf 35738356162593) (lf 35738356162593)) (node (lf 122060489244874) (lf 7010393326728413020168) (lf 122060489244874) (lf 122060489244874)) (node (lf 3211591) (lf 8191246162823429537812) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4630585349) (lf 981883684142137396) (lf 7010510430214329516058) (lf 4630585349)) (node (lf 15369412773) (lf 7379508371979579588652) (lf 15369412773) (lf 15369412773)) (node (lf 48933166948361) (lf 9372062984415078187066) (lf 48933166948361) (lf 48933166948361)) (node (lf 135805726941383) (lf 792708308187611144) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1302667) (lf 126453166161984) (lf 999887084515426336) (lf 1302667)) (node (lf 7449485359) (lf 1144008871808679980) (lf 7449485359) (lf 7449485359)) (node (lf 16040730831) (lf 8855464086054305038408) (lf 16040730831) (lf 16040730831)) (node (lf 16175186128) (lf 7231817308207136849932) (lf 16175186128) (lf 16175186128))) (node (node (lf 3691175955) (lf 1080989264223535204) (lf 7453340383171314171946) (lf 3691175955)) (node (lf 531458844581576726) (lf 1008905279691817012) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 117112082825364) (lf 9150612001129799385178) (lf 117112082825364) (lf 117112082825364)) (node (lf 3350935) (lf 8191029990041315360788) (lf 3350935) (lf 3350935))) (node (node (lf 4228112411) (lf 1035913683047727132) (lf 8781650082664010203198) (lf 4228112411)) (node (lf 15235342531) (lf 1008926169741606966) (lf 15235342531) (lf 15235342531)) (node (lf 123710025195727) (lf 5682272789415183171592) (lf 123710025195727) (lf 123710025195727)) (node (lf 3342697) (lf 693636811892932630) (lf 3342697) (lf 3342697)))) (node (node (node (lf 13221798021) (lf 102263909990454) (lf 8191210137324945391642) (lf 13221798021)) (node (lf 12416589991) (lf 94565113970732) (lf 12416589991) (lf 12416589991)) (node (lf 114362699776136) (lf 1080980466318344256) (lf 114362699776136) (lf 114362699776136)) (node (lf 66527500738633) (lf 7674728314962298044424) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 3288473609) (lf 1117002668079775816) (lf 855785095276511268) (lf 3288473609)) (node (lf 16040583343) (lf 837768491032854580) (lf 16040583343) (lf 16040583343)) (node (lf 53331750363153) (lf 8855392030659290234956) (lf 53331750363153) (lf 53331750363153)) (node (lf 1859763) (lf 8191075021639542636556) (lf 1859763) (lf 1859763))) (node (node (lf 48380659286036) (lf 1144040758518464614) (lf 96764003287088) (lf 48380659286036)) (node (lf 12550758555) (lf 9150666023434607001652) (lf 12550758555) (lf 12550758555)) (node (lf 6510288981) (lf 1080987063388291168) (lf 6510288981) (lf 6510288981)) (node (lf 3326223) (lf 7231844334202947633172) (lf 3326223) (lf 3326223))) (node (node (lf 4362346525) (lf 85769021030428) (lf 8781587036667273412678) (lf 4362346525)) (node (lf 97926681115943860034904068) (lf 126450951569462) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 53332689952801) (lf 6125012661583527231496) (lf 53332689952801) (lf 53332689952801)) (node (lf 85765531074571) (lf 747680007421476886) (lf 85765531074571) (lf 85765531074571)))) (node (node (node (lf 1138699) (lf 9060565046) (lf 7305676353091263610912) (lf 1138699)) (node (lf 58827831894059) (lf 9150485875051465343020) (lf 58827831894059) (lf 58827831894059)) (node (lf 981897982089117834) (lf 1117018059967332416) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 69826572574823) (lf 999873891047030792) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1812111379) (lf 1117009263874179079) (lf 882806693175001126) (lf 1812111379)) (node (lf 16174686353) (lf 7527172400960118521908) (lf 16174686353) (lf 16174686353)) (node (lf 123709085524113) (lf 1117004865827848268) (lf 123709085524113) (lf 123709085524113)) (node (lf 17114783975) (lf 8191120057635816423436) (lf 17114783975) (lf 17114783975))) (node (node (lf 6862900449933387776138) (lf 6641602571436743295004) (lf 936859785516154954) (lf 6862900449933387776138)) (node (lf 35738356211743) (lf 116553870213174) (lf 35738356211743) (lf 35738356211743)) (node (lf 66526963769417) (lf 1144040757645885542) (lf 66526963769417) (lf 66526963769417)) (node (lf 3326247) (lf 747678907909849108) (lf 3326247) (lf 3326247))) (node (node (lf 2617548835) (lf 8043735265026314502172) (lf 2617548835) (lf 2617548835)) (node (lf 8412670172896167502018) (lf 1035930175722225722) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6778806307) (lf 720650714149552136) (lf 6778806307) (lf 6778806307)) (node (lf 1116978478823964700) (lf 101165136805910) (lf 1116978478823964700) (lf 1116978478823964700))))) (node (node (node (node (lf 1335431) (lf 1144008871808172043) (lf 6125039693076896153626) (lf 1335431)) (node (lf 55528894275589) (lf 8486529180390187106332) (lf 55528894275589) (lf 55528894275589)) (node (lf 57729259987013) (lf 9150593969139103825978) (lf 57729259987013) (lf 57729259987013)) (node (lf 15369535652) (lf 7010528434717234380808) (lf 15369535652) (lf 15369535652))) (node (node (lf 6346382602072256233604) (lf 1116994970222805003) (lf 8191237162221244547104) (lf 6346382602072256233604)) (node (lf 26391299260428) (lf 8855446056262632734764) (lf 26391299260428) (lf 26391299260428)) (node (lf 5436465227) (lf 9150539933640156676168) (lf 5436465227) (lf 5436465227)) (node (lf 9372026984762097385646) (lf 5903633720499123699724) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 117108525670547) (lf 1080987065200279648) (lf 91266445148198) (lf 117108525670547)) (node (lf 12148170917) (lf 8855392017465150701620) (lf 12148170917) (lf 12148170917)) (node (lf 981901281160872082) (lf 1035944469642133588) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 140204243271902) (lf 909804097522712588) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 10537361549) (lf 810733701947621404) (lf 891817186803892286) (lf 10537361549)) (node (lf 4362469408) (lf 1026932871938015286) (lf 4362469408) (lf 4362469408)) (node (lf 999919527894007962) (lf 8190984947447971807240) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3162443) (lf 936830092259754004) (lf 3162443) (lf 3162443)))) (node (node (node (lf 2483200005) (lf 1035926879402246196) (lf 6494019610548032061466) (lf 2483200005)) (node (lf 1368103) (lf 8486313016404165951532) (lf 1368103) (lf 1368103)) (node (lf 57729796874249) (lf 1026930672914726976) (lf 57729796874249) (lf 57729796874249)) (node (lf 1108016365720846502) (lf 909828288926007304) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1433735) (lf 136347495432199) (lf 7010510435711887654948) (lf 1433735)) (node (lf 4228243495) (lf 98960341909556) (lf 4228243495) (lf 4228243495)) (node (lf 14966972615) (lf 8855473093253559795784) (lf 14966972615) (lf 14966972615)) (node (lf 16174940336) (lf 8191048000041778364428) (lf 16174940336) (lf 16174940336))) (node (node (lf 10134634630) (lf 1144039658134208523) (lf 891806191687614506) (lf 10134634630)) (node (lf 16644513972) (lf 8486529193584326639668) (lf 16644513972) (lf 16644513972)) (node (lf 5973368855) (lf 1117012562409242714) (lf 5973368855) (lf 5973368855)) (node (lf 3326217) (lf 6125012668180596998164) (lf 3326217) (lf 3326217))) (node (node (lf 6375858207) (lf 1144000075715231772) (lf 891820485338775620) (lf 6375858207)) (node (lf 1613893) (lf 1117012562409111606) (lf 1613893) (lf 1613893)) (node (lf 140202833862815) (lf 6493929528659879837704) (lf 140202833862815) (lf 140202833862815)) (node (lf 3309935) (lf 7305631311597431685142) (lf 3309935) (lf 3309935)))) (node (node (node (lf 188423) (lf 109960223064118) (lf 891797395594592282) (lf 188423)) (node (lf 11879620745) (lf 837764092986343468) (lf 11879620745) (lf 11879620745)) (node (lf 58829979623499) (lf 1035947767908483136) (lf 58829979623499) (lf 58829979623499)) (node (lf 13282196226605860028488) (lf 7674737322161552801800) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 5436219409) (lf 1035940073810214988) (lf 855774096133701668) (lf 5436219409)) (node (lf 62126769446957) (lf 9371783757939645825076) (lf 62126769446957) (lf 62126769446957)) (node (lf 101553901350691461164236816) (lf 8412724216084984234060) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 8523817079) (lf 7453223273088327909388) (lf 8523817079) (lf 8523817079))) (node (node (lf 50031738724379) (lf 136348770959466) (lf 909831590682116158) (lf 50031738724379)) (node (lf 1532077) (lf 900822184887795766) (lf 1532077) (lf 1532077)) (node (lf 6510288969) (lf 9372026976508780085344) (lf 6510288969) (lf 6510288969)) (node (lf 3277083) (lf 720657310145576980) (lf 3277083) (lf 3277083))) (node (node (lf 4362346513) (lf 7822320292945868685340) (lf 999907975907491910) (lf 4362346513)) (node (lf 125907840311491) (lf 131948912394294) (lf 125907840311491) (lf 125907840311491)) (node (lf 53332622835744) (lf 7010456377123196321800) (lf 53332622835744) (lf 53332622835744)) (node (lf 85771235622940) (lf 7305676347593705472022) (lf 85771235622940) (lf 85771235622940)))) (node (node (node (lf 614411) (lf 136347495350279) (lf 792721501253402656) (lf 614411)) (node (lf 90068884532267569981440010) (lf 8486421102795223040044) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 42336231399437) (lf 1117019159478976576) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826438324327) (lf 5903624713299868942348) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 10134659219) (lf 1144030862041055243) (lf 101166210547750) (lf 10134659219)) (node (lf 3959857203) (lf 8486403092794760036404) (lf 3959857203) (lf 3959857203)) (node (lf 8265082710607389065360) (lf 8412697198885266473044) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 8121139304) (lf 792710506137124876) (lf 8121139304) (lf 8121139304))) (node (node (lf 8043618172539877081226) (lf 7822194192156302082076) (lf 114361558171728) (lf 8043618172539877081226)) (node (lf 69823216705591) (lf 126450682822710) (lf 69823216705591) (lf 69823216705591)) (node (lf 1794139) (lf 1117024657037197418) (lf 1794139) (lf 1794139)) (node (lf 3309867) (lf 792714905257377812) (lf 3309867) (lf 3309867))) (node (node (lf 11476967587) (lf 954848890023739420) (lf 11476967587) (lf 11476967587)) (node (lf 8412670172895966150788) (lf 8043681238323460374586) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15369789603) (lf 7010501413119470108680) (lf 15369789603) (lf 15369789603)) (node (lf 810742500255236140) (lf 7231979443291280621590) (lf 810742500255236140) (lf 810742500255236140)))))))
set_option maxRecDepth 524288 in
private def p37475 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ccc00847318e620042396c72d00211cae3958010a60301849805261810a498292dc08524b54976042925ca49f014c927522d81e248b2237c08708dd029e04080a6814702040514471810e11c223ac08708e9093e034824e851b02141464285810a0a12143c085050d0a260428288a433021490c428b810a0a2a208c06b082101d6032807481430204050409f8102027a052c081014904f6033813ca41b020c9064179810605e20bbc08302ed05f6041817c882701ac209441580d61052992c6f50e0948fe1d9923ea3ff01a48ff52ed8dde1b3294fc1c31eb7019c94f477981fe04fe033813e8277019c09d424580c21dec12287789da33b440c281831d213b4676881871eb5050603381c302811d7e03e81b7068a1d7c0b04f978bca3e5a94ac1532025105e03584168f1716cc976475f8ebe09fa3bec1c70b991d7e3be875e8ee703c42804385857e06dc1a29295070a1dcc3e1878aa64743ec1988ff48f4f1e343d3532189da124a3acc7c50eb14c7e03c80d1052e00ec04742458f861f1c3b587730f06088c122864705cd4c7601583fea637020c0e69308a63300ac00b844b07f94c5e080802ea62b0bfc366413b838604ea989c1c301914afe95f827ea437021490d52238096488a988c6eb0d994c3e16886a0a61b1ba4389530b883213722c2c5850d991d4e030824481571d4c055424780c20cc4123530981e64c1e25a80c89383269c1bc89c0a60b0bbc06453038d52136a3cac7950e71091e12380aaa6030ae494a47a18f8e1e82239c08708e50bd617a80c8a5ff03bc0f64477810e11da97ec069058e032297dc4b50b9d4be637886cca5ef039424d52f58066024a397c0d70956189c39752f38f52136a978c0e50d7d1d5e3ab80aaa5df175c914472f885a0174397474d8e9a02aa52fca5f14e20dfc5245299a5320912976c5a3179548ee029923a8f3b0e5c17442478f3a091a950c01101564a84395477f8f621dfa975c0ff25cd4ba616586a0a5cf019c0e8813c8f231f0c3c852c781fe4b1a3a7c74f01554a8e1a280ab25460582914c0ab09ba48a43a652e585961ada13dc34504f54b8e28785a30b114b8603e827aa5bf0dcc1cc477d8f7a1df296ec7af0f1a1d2a3a4c77f0f621d22957c08101ca0aa495752dba5b22c7408c899ea5b3045c08d89fea5af15d429552d58dbe1bfa3aac75501554b4e17f8316a5a3039c35f52cf89de1aea966c6e90b521c52965c30506fe0d22948c0e325214b2625b80c88edf03843b752c780ce073c09d52c585fe0c5213ec27d257f02ac9508778a5631f0c3b9473d8f861cf2920c04724811d0e3e38742a5274a4c17352af809e027a4c3c7c70ef11e7695887728f33018495f4741835a061405580910e9a1f143a0477581a20a5c173476f8102011404f4737930e267410d8a1e8e6b1e7405587370ead1ca63b787750e521cd439c879b255d1d463a880aa8e5f02ac3a687510e521cbc39c8799255f4abc03752c38f861e62960c7750f621e6a95fc1fb04894af60e792bb80ce050295cc1a103d54ade064802302794ad63a187c70f054ace04384b101914ac63e18750a55f001c20552ad8cfe28fa948c08103424a42955c7bd0ebd4aa63e2876e8eb71f1c3ad52a78976173a3cac7c50f294a9605592a38eb64a863e3874e8f4b1d7c3de87a482f7020c0bd529f81fe04ea94bc085252d48f6043923ca53b1cd43ba529b8be6199a94cc77501561cd43aa5297859e0a220bfc08302fd4a560fd824282ff041c0bf42e585ca4a4e05587810f8a1d32948c04d013d4a3e3738712a51b1314249528b810605fa944c4bf0b9d0e3e25f85e6871b0e3c061838ca50f1a24390528587c614ca941c20704121b6a940d0111faa1894807527f89aa176a189c11304220c4a93ec1d90bb949ee1df849aa4f31b8432886fca4ef057c0c652758dbe1c52939c2d9073149c6100802ea4df1bac38a526d83c20e6a935c50f0b1149a60ee839aa4cf131435b526582720cda931c6f30e41498610682d1050d497e37885630272153a92ec2cf0509496e1668286a4b30fbc24945078d9e1c1227ec4fd016a141a92bc6eb06f20cd292ac55924a7142c2945251802e00ac1fc524f8646040c094524d810e12e41d98476a49703fc0945249a49239b42128e60a493490c73784291cbd491e173876f0f8a1e02922c0b1016a171a921c43b08463992207c06b081d490603280e900e9080e05d80c1005d080610082030db548fe03584b9081d48f625d8476a4770ca4094523980d61c1437a8416a46f1adc35f82cb246b130c0645233820a147a7cbc4b524653cde7d38f370a8a3e5a919c1c70b8d48c62d285de83eb03fc09541ef83ea02c40f7522f8de61c22916c5e5096a1412915c0ef05f148a63e287a8a44f08dc30f5221810e0eb491045c9896601ac22283ab082117162e480c50b89489603284b308921042911c06501da112c03a5221891612c4237521f8af61c0290ec45f0b0d486e1688288a4330814142521788be19aa90ac45f0b15484e27284f701914846371920f8ad21c02906c10f02f1482e2b0855b1a1d48263728700a40f145c28c802ea40b1c043628314a4070b7c3595201860a0db41a351b7a36e4674316910ca3ff0814166824ea3fb168c8fdc50f0b0d47e62b08565187947de636855f188d47d626784d519c5) (ReplayFast.packedGroup 6 0xafc0df8750a393034406d8d8aa13f47242e985d9213d47268e485d721394ffe07793fd838a03229fdc0ef27f3071c06453f7898210529fac1c505920e2a9f9c04900e94fc632b8653197d4fbe32686510c9232da9f6c651223f47c488f862d23b54fae2f986109f5747fc1344f3b85be0e62798c5f10bf22f3a795cf311e5605140a9901b0cc63f8a795cfab029a3cac3318f3a9f573dec3318faa86773a540a68e7a86670ccc362833aa7d30a4497053e78b0611923a4c2930e914f96029812e8e93023c3a492e0a7c718ec12753a180764e829f0c085059e03229efc72b0e7537466e886631b8d4f7614982e6a7b7015c01753d783f20a5497053a5895a188c20553a188fa0a5c04992b505cd0ba635482e8929f0724497c1070279163625c858c92370394051490384ea19cc89e48738be2183a3f5c50b0aae14aa099c10102ed04b60998017025910063398712869b21cc3f5807b00fe01e40c781d508020d3448d85ed098a13ac9d248ef87ca185a469c6d50c2d210628a928490231454299458d87661042200c4011206044c469858d0da214cc477850b0ab214aa2c6c58d0e0a253a200c40127422042200c8d3077e1004420925511dd21061f7892f27ae21042c6894f27b30cf438553d780f201f446ec21b0539100646e83bf00fe01e424343f787ee006c20053d581ce028a9e9c051091e4f461d683f8a79f1c149d3c6cf0c314e1e17e83149207234c48188ef0a161564295887302321faa2c6d3a70b1a23bc481c9030a69255628a85348b1b16344aa86df270d4f36364860ca797145429c53c986e60d2a9e3c07900fa25229e2c3e90a754f0e27a85eca7830bf41bc8336a77f1b5430c861700ae0ebc1fc53bd845600ba9ddc3ef0c394e9e089807b00f206443f58873a74e16344aa807b259621ca9dcc5ff005d240e03d807f0a12145448153b78dbe1c029dac3e509354ece29586c30e014ec62ff85fd005d4ea628a8596a74301ec03e835f06c64e8217ac2ed05e94e260ea85e89207162c48149438d22032244bc1e903ce03222c6c87312860d3448d858d112e4e2439293a90bd61aec0e293af81de07aa9d4c07f00f2131427793a5890a237245ac1d50bd5225e1b093a5116a0db444b494985be0a6a2c6c07b00fe16842dc89030a1e16324a1d3a912062524477834d123616e44a153ad823a06424a1c07f00fa250c9d6866f0cd54eb638f86dd0de6253c9c3c55b0e0125264a48515270e1b74379894f0dfe196432988d3125e4eae1f48532a70f0d3448d85b90a2a165c391871f05ae4e1a9d4c07b00fe143c2c5539186d60e6a1a6c94300f601fc03e866d0d920d3444b939111694e9e1b08896a74b01ec03e83610696225a9d1d26709094e8644b8841273f0bfc1a6539d85a24e6e0ff8286a73301fc03e938aa72f1b74380539589a212129c9c07b00f24e3a9c8c07b00f20d843f5938f83ba063a9c6c4b509f603229c4c07f00fa19bc9c4538b8be619b29c4c66b12854e1e25e869a801301843cd92c3253a1d440048752a70b020407180c8a70701440504fb988e611dc1d6849a9f6b3ed40da93829f6b3ee47da81bd20ad3ee60dd81b7037e3ee29aec0f126b94e0e0dc81b720094e061d3842d0f2b102c3ca806ea60f071c0789306a6ff10e4037537d85961ad425b869aa41b164490646838d4a188c341537b8db6080401785fd04794de608081c1032a05da980c1c503e518de25a85cc8c6b00ac0818105082e18d431b86daa52b143c2a84ff5a53e3fd213fc1fb05720d1413f877b25624c027cec6050db53cc6798814525293cc6798814d1f394c061989300a6ef0b2417c43b7876e0ed436d52a380fa0aec95152bf80fa0aec1a292bea6471db4008515fa646457a9bac3b107f14dce2598410a6e30d841c5536fa46e179a9b6c68f0e3d4dae3678706a6d3128c3a65367838a0e2a9b2c5e503e54c4e0339312a6c7030c0f553618be218429afc0c709fd4d762f281f0a6b7074c1c55359868a06dc0b05357838a07aa9aac2c903a64c2291ac1d324694d4e2ec84d8a6a31d4c007840aa69f12fc20b523585ae48d29a6c4bf08294d2e17f8346a69312cc99f5347890202429a2c0b301620e2a78acf150c4e3c7a9a1c4b3081d4d0625984fea67f0eac207533d805a0fea923c2b30c4a1a9c9238752a5e71d34979533b85ae1a7a99cc71d07254cde0c08128a65b4cb41c553358756105a999c20104794cc639e806ea65f13041d58410a65b0b5c38f532b8966105a994c4f50d7d4c9e27686bea5eb1ea426c42ab809e038c1559299834a027a921c71d05ae0e4a8fbc0e70922028a1d8c3b1075e1b6a3e3c1b90e991f16110876b0ef51f0e03092988e83033c3a0472f85661cba394c0630e511d7e15d875e870b01841c2427b80fa09ea3cec2b50f391f068fc91f68f7f01e497a47bd887a490a037c05d00dd058603d816084870184121409380f2024a0b1c07b02c5059603d81648817018c205408f80f2023a232c07f08c9024603c8090812b01e404a47b989a2120a13fc07d04fd1cb63e1872c8f671f0c3d9476b8f861daa3a6c7c50e991ede3e287b88f3f1f143cf478d8f1a1f023dac78d0f6d1ebe3c687ae8f271e343c947b18f621efa3c7c7b10f691db63d8876c8ecf1ef43b3472b8f8e1caa3b4c7c70f1d1cce3e387688023)) (q (ReplayFast.packedGroup 6 0x19163e48fc5124601aca758645122a13147e2892300d60194474857129d919163e48fc5124653c4474857108323f14491806b23b619143288918a9e31f247e2892329d601ac48ac3ef122a195c8ed94ef8f923f142b28922a9d7106406080af00d6019427f94ef29d6535472f54ef8832030405784ff00d60194a76d4d51cc153ae03580650f795356a6a843d087e476aa6ad1d3088247527cad4d500ca01ac7ca8daea9ab5354a6dc42d08563ea2a6ac06500ce368c2a28db28f9301942e894d50abe36cc2af85d129aa01ac0328e610abe536ca6a87c929d6106406080af00ca0074009801f1cda380c73984ff06524f9420f81291cb250761b3941ca9d753540328e428f93536c3e4855f0bc11f2610894d508320304057806900ca53b428287c90d6a09a29f6c5fb0c311f267e2806900d61904033806529d615dc9f68e751b96384c3e488b3095a0b040d781f703c61f0aa76d4db00ca157c736474180f61d02a75c40712995356a6d841929aa53aca74855f0c8953a620c80c1015e10ac8f591ef29d21412a75c419088210b4322c0c1017a02bc03591d923a6191428254d580d653aca6a844129da52c485354ed888201ac0338149201953560358067201e52c4a6a54eb88563f1421684070e062532a74c0c1017a1912a73c06b1f2b3e642208f948c8b52942e646418c8a1b3c32054e1a9c211042159172a9c345c42169182a053538481481871d9d53860c481831d71536ea70843f087a536c03591daa9cb1b2c362854ca9c71b7c38854e18abe01aca6d80651cc1537e28a85c6a9bb07dca4e54db80ca109421384231ce5529637b94a4a9b30e9c23254d786de0d1a6d2cdd31b4e36140c28da49ba7535c6c581871ba5535e0c481831b111e5610d8612800b003c0028794a9ab052485454d385fa5132a68c6e90e29533e09c9016a99b046c29754cb8292429aa64c1391f8552fe03580651cea18b47304fc59f8a52fc38254c780d2019c0328e131fae052483948cf8ac6159c46754bf818202f4a5f4fc59f8a019c80b8dcd017a02bca62c1f32987052485b4fc5a986373403380bd015e07cc0aa8fc4a98705346e6c06b00ce01947388dcd0a8a398aa60c6e70cee1c42a5fc6f30b9952f6721814b1b8152ee0a18dc0a973007400991f2a96f52dc0a4814f1e5952de7a981451f7552d66e481431b6152ce0a4908ca96302f405781f2a3e704ac1b2812ea247478489191170c4644928f0d1f323be18948f051f38c4e18b48f954af86f249baa56c2d904d152ae46781e1114d52a60a4814f1e65529e203900ea94b01ac03486890c89528e0358069294317ec321549f82361faaa4ec2b30f851ca63948752a9371b5436c820ea9331584509549783ee0b043a9533189b24cc43d65495808a038403a549380360084013802d2923481c29b47a3893e11ec23283d30f221e8a3b0c20308211d2626084108e8f031405a81f2811f0eb4237400d8b224a2a001c3450526023c0b08003001a1d22047c76125561dfc3a3827b000a023a0b2c58302c91d261588748a91f0eec36d548d815e02b41d68055005d522e02a845507f55226085813ca90f0fd4029861ca90b12f41dd8470a9073ee424b548188b2199aa3fd47f022e046c4fd547f9336046458c52b780ce4adaa3ec15f0b1151ee0468192a8f31bcc38254778d121bdc38f54758dc21bf2995c4532656115aa39c3c928e317cc306546f878e195c306546d8a2a17942cc937912a951aea2e86c70ccd51a636f86fca8cf1b1c2928610a8cb17ec30b54638c9651862f8860ca7a3186430b805727a1517e0468488a79b4f3418b545d8b4a161aa2dc67107db17e433343db87b60fb4017531d802e4c72a2cc3790735515e02880a6a8ab193437f54538aee1c02a28c5a10bbd3ec613a81391f61513e08c90e8a89b1bbc2fc86cca50f1bdc943544b86d61c82a24c30506fe501aa23c5f10d99511604380830b35510e37a8706a88313442ed543f8a6a1b5430c543d89d617b2a1dc37f120550e610d92c4a5c7057c97154378ada50d63718700a86708dc30c4f439ea63d0c0c28e88a86315b4380542f82360c5aa16c6af0cde1c827d7cf4128220d147d7542b84660ab286fc2fd21bd50a617e8316a1bf045c18b4f119e220a5486f4faf8102020c7d79410a19b1b9437088749df70a541488efa9db73b6c14990cca767021c04084ef092d407e2f9860e9ea3021c04185b90b353d060428f41203e06140c38f50a03f3d0404080851d0a060c7634f898ada4eca7bbc45f0ccd20d60438083203d1f863f08119022e20d23f0c7d502361f826d6cdad029a0cc47bb4f259e4a39ec0c28f269b5b36b40a68f88a84f1bc493250e98a1615742954fe184ea117c89b8fe1066243a280fc5150b393ebe80f83311e4a3ebc0c48e9ca03f0204041901f1e7e06247564f41810202140418eaf204206247a05425a84a22241b9885aa84b0db4a11c37f119550860199381894e4e02a08c08101063d167a28ecba8223d540c38eca9e8b3d14812541f85fe0d22a0ec3ef0479506e2828496a83316942c4541786da0e6aa0ac023016e04f2a09c56d24113d167a281891d6950460c181851d15503e0c38ed4a81b1694449540b80a2028aa04c67f251d501e13a8346a80b082c10686da8eab01f41588754a8074f541b380a0a803) (q (ReplayFast.packedGroup 6 0x55ee11d861caaf313b41f28450aaef1b2418b55759462047469455738cee4a3aab8c1c1019155be108831aaadb19bc35c556b823a0c6a415c05b105555a6119861eaacf15ac2b68cc6919b016c466556583ba13542f1556383ba0632ab0c50b119d0b3616886b8840b0814166828caabf02cc058828d005205daaaec6f30e45556e0808130aab307746435557880e429aaaac3bf24a5554e9d38722aa6307640c651c585e61afa84fc2d10d39426e84d85d30bb2427c2938f60a13754c48e285d5213555462b5856d160954c62938fa10baa3d72a89c1dd0bc54cc606c933080070ad400152a3836e4a8a95fc1b7257d3bee32495088f470e943d14edb9df63b6aa7ec3c728c50ba606f82e8a8030184a004683895a1a0a31ac4c10c6953d636b9530a8d700eca7a491580c253f2322c645122906e6339946a82cb06e40b253f18c924fc29a3c0d3268d4ffe16493fe84f70aec13d479d81b61e72a87c49f2a2553de0e6950e807300e4a7b51c981ae4722a01c64710e54f8e16a93e2a487074c921535d81ce500a90cc1c726b91efe06687be801b0734006520d839a4832476c2cd24312026476807900fa0a7440448ed9012086c476554f850e0b4416286bcaa9b11cc2388515075a14e2aa5c2630d7955263168004aa8f05b42cd5543aa86028c05380b52a7211caaa2c07b00fa4e7aaa1c01b009a4f2c23a554189860b44064553f805a093aa9ec3cd090d54ee37186fcaa7305b4a8d5537823643a2a9ac6e90e2154ce3688704aa630d6c1af9260a533038c94c552f8dae190aa96c0d7000954ae07380a48e5312f4168869a800b0014394552986da07747aa552780a604c2611c6530c9a308aa07c3cd27d540b690289a4901f203ca07902caa4b195432786591ac953aea6a8cc30ce23322a6ac6770ce632f2924d4d524911ef6a6a8e6f0f7a39caa6ad4eb29a9548e69083cd19e5330632386550ca633029f7ccb927de32ca006c10f001954860fb82bf048507d602381f4aa3f25f44c283cd12fd547654c83cd150d546e28a8598aa33073409955178db60ec4a8ac603005d544e1d2847b08c9496e102925aa573070c07192b8aa23010c218860b07a9543e25d85930b951a660fe824e8d2f1a5c0638698a4530ad406f86ab24515436028809eaa1715742b185691a21542637086fe919f0bf4366405b80ce233c02d9509085610b480c550980ce01946e584291b9d541e3a2876b044554162868528a963166423b54ad8ee21d4a75ec59302f11d56970877f0ea9203e0c481831d79016e407814500b5203e4078545119d203e467805b00ca050c6fa880f00ca52c42f2854b1ce1233e02d88cf028a01ac03394acaa070b7c1cf550184ba1862a7bc18929ed53f603e81fb0e5553de0678090919f019403588cf1cbe1ef473048cf919e019403580671b8a016ca7e94f6a9ff1b4429a54fd80ca01ac0338dc50bca398c2a18e60a9f71b5429c54f987de234c29c48cf80ca01ac20c88cf1cc153de0a18df0a9eb0a5c04954ef82924022a73c19903d5538613a9200a9bf19dc1bc928ea9b702f400e928b06c205e2a56d00d0882403a3e4c429086a395202dc06b00ca016c3e48daf1b6610a46da47c980b6536ca73405b80b601aca6f94e100ce1f24a56842d0856532e2a59018a95b01ac03394ad0882532aa6fc06b00ce0194a6f8e610a863712a6fc06700ca15042a58dca9f2b10f48b7480f80d60194a75880e922b24548de8441237d245621b94de8c8b1084216842b2395016e02d89150856109c7ca864529de45f43e485eca9df3e54322805b122a10aca77842d00ce42e4a79c149203153c615c93d6a9df17943e49180a9d710ac216842723d5245602d806b29aa191402d891500d6019c2f294eb2997532c80654ed8c4a525a3ccc2b90f3153ae02d84410c8a24542f294ad80d642a4033806b0292403aa0ec8a905be23ca701c96705be230248ac06b23b211048ef405b80d6019402d92491cca01ac032880fa49239cc03580652492108c73747c9803a004c19381a30251016e035806700ca016c71e8dc10a8a390a02dc6451f2a1f242f2806b00ce019448a805b101e10a46e2814b1be123a60ce8128901f016c0358065101e39923c1c7330f05203e03380650a8a373a109c297252506be732841d1cb5016e03280af08320304280941d1b3a39cc193801d002652b403480651c2601ac73086270bca37d4067807900ce372c0d7805b11d21ad43208e7504ba203c41f82c1095a380c10987c280b701a40328e1300d63984067807900ce372c0d780bf003e0acc02d8293050e389202dc6a300b61014949541d815e004ca01491580d6019448a941d29d3398472c841f1ce5507648a806b00ca507472a84351cc952e61c58e4aa83b019420e84291cb524567ca8327122a0074009801f2972507409449159f2a191419384ef017e02bc00e8013122a23a417c94ad86ce04a2474c06b00ca23a248ac06900ca52b2474ce371c5a10a471947c980d601947388e63085239da322c6450f9223a4213842d080e53a448c48e98f923f14491806511d2246432894ef1ce523a67e289230832030405e80af00d601946e685650b9a39cca528505249119163e48fc5124601ac0328645122a23a42b88e61237a537e21c91da922b191406080bd00d653bc8ec94df0a65) (ReplayFast.packedGroup 6 0x86c94d866f191a02342429589053d3236b0e8cd3191a33625cdd61d1a363454628963d08e20eecad589ef175529eeb0e845915122a3c545929b0dea19bc35b8a7b0c7928e651c8b0916322616046929b0cde4e8a4bbc97726221b7ca9e8b9b011a121c24284c5192e086c94d829f0cde261264bc3bf0e021bfc21a844d192d2e6e668821b062a0bf45cd553dace22a24545929b0cde1904534823f149a547e17e9256a623336c5488d1d011a086c94d8485053e19bcac4498585b21af24bbca3916122c8c58c808d0be64a6c337867f1636121c242946f077e131457c86bd0c82096422847c586c20d7c3e28977130a27c44c493112ce62882988c21b079a4c44516948f8c2217c49928a26a6231844363855b0a512616b398984a5af28ac50e89ed8dc250c24c2c35f06c21f144bb8aa713da26124fac2fd262127b6b0e845913da2a1451289d3144659c4b1e8a1f08e21bd41dd863d136a27be33795dc93db587422c89f313da27d4b1e929b2ce211c433789ef077656aa4c2c45912fa2614a8f9668954f0d845534ba193da26b64d68aad84364e1a553c55b2c8d25deb0e8459134a25dc4cf8aa72b8611c425884bd14ea59c44ce4aa788b2267c4c9899b150b0f349c58487052a503a3e2d67306be1f145428a81823a587422c8a81154e0234a9e8487090a0efc1e284c5089a32d2553cba119d12a961dc948e95032a04b158aa6950b1164b3996608f8b59cc3e24a75a7da190412886bc8f8b1f141af8a7494ff14240ae859894eb29d453f811d150a02349d6815d2cc52a1622c964d2ce25474676932519cd29fe22c8a7f2cde2ab45559671264a2a9253fd61d08b229f45428a83253659c43378a7f191b56ac35b8a7b877658d253ac45914ea047422c96750dbe29ec04693ad02ba166428492d694f7047453d8701063615c410d85e709ea3232b3ac11d2c9a0234243848503260f3426281d50bd63e246a7564d99de547610d831a94f704747c4831b0436337a53ad6750dbe047453d951d0e020c5c2b886cb0bce14b427a83cd14e9547653e92d506360c5c305964c94f754747c48a7aaa3b04747c483172a3a5932b3acaad2cde2a123e2c7c52ce7570cb1f56718bf219fc333566f879a59a694d866f2cd159b65759269166559a69338482ac871bd4320870704ae1ae215ec2bd27151f161af87c4916b13d435b47c588b259a41a088b52c860af61e6929b057a121ca07808d011607e43e293d6ac8722d422c961d010e2c4cb21929b0cde1adc32086b9096203cc23892fd077205cc2cc48b588b22bac5858a3d011a121426288b502ba16641dc963b08e122d69c7818f116a2ccab35c15d271d59a69c5866b161628f4337808d05361214ac4c2d92b11599e16c963097432a045d0821b2bc5599625e80c8859b0b3414355f5896257d214ec08d0539598e2cc83b92c7d59865208b41161e0f34b2fc08d090d59765208b0f011a063ab2dc66f2cb30b6435c565783ba5162b2acacb159a51d63249474a5a34b4405056538422187ab28c67f15d9593e18b964d8d9614b2b25c2d9073959263379266ac8f1c0436186df0e064814294860b144959169048ad4ac872c2c58696418cfe4a6ab1fc4712c7b12c4b1dc4bd0d6d58e6acb84709ecb570c2384f4d9e9a3d940c28e9aab2f12c4acb56378a3a05d42cc5635896211c2b19c6490dfd58c626286beac5f15942b08c9b1a1a58b627a85e6ac570f34b14c50b0a59589e285852aac4b195ca3456238a1658861e68528ab9357245aa561f8b521772b0ec3b3097211c2b0dcb4527162d4ab0cc4bd0d41272e4e983c91395585e337929aac2b122c25885330a2e145423b56138962179ab08c07504d1583e04392070a6614d41d6811f005d58360ee95c4ac171ba4b04c5b30e29581e23b84b1093558160ec85e2abdb021caf6802eac0707644e95601818a0e4a98bc0870a6614d41d69316abff3bec6a855fd8ca6195466355fb803657b61d695ecabf3006c1d685392bef040409455f583d617aaaf9d3790bd157be1f195ef020214e2af8c05b11a9229e02d88a6abdf0f8caf6c1290a7135ee6668d7b0c9635c2af5c02900560a340638476aba3030c06295d0abd30b3caf3c1cb072157960898316abc70bf418c55d980425762af0c2d9073d577e27785e6abbb1bacaedc3790e2557660608476abaf0eec23b55d589de1adaae9c11d25a5570e1dd95c2859b0b1416655d1851a00b423b55cf8ada15c46554cad8ada15c465655cd87ca5192ae5c3bf0c2d57261bc8aceab8f084430e55c58b461772ae1c3ad0c2d570625e869cab7f1434ada55bda826263aaddc5f1119d56e61f29568ab6f17ecad555b58b66161aad9c1dd032556c62f886470c1956be28695ad8be24bb617e92ec994b517465255ab8dea18f2ad4cc830cee31eaad3cae106f22b0265fc6730cfe32faad2c6730cfe2d2aa2ec50d28b9568e08e9428a4931bcc9b647bda4921ef2ad0cd451afa333c20385a323b1567e6ac85a51a7d56760ee85dcab07142cac1559b89de3ee2accc4e32b2f12f435d5595818607caac9c56128695646203862eab1f0dcc613558d86e64b32ac5c3c924a95356a6a8cc4ab13131435d5587817e00baac2c4eb0bcd560e08e92d69f1304747c4558189de1afa93dc5e3098a49ec294557f89d6126aabec3e70935)))) (q (q (ReplayFast.packedGroup 6 0x27c2404c21b25e51f163e2880904364e1c98884c52a262ea2404cd0903ba178c26295bc8f8b2a24543929b03ba19bc3e24681963a2c6494d867f264a2c6a2d6c4c50bc509ce22c835f057a272c69382730b5a29a44048c5908b21a04b1752f3a70e2eba340d2e50436407c32b831505fa1a045c452e58ac23422404d3b718b11a062768c5104364a6c9f5866f077e59ec35e45ad88b20d7c15e89cb1a4e2b94139d2e504e616b4b178d248b5b09cc3408181101216b468d821b203e4fac1df84352862327a2d6c6df0dfe16b42b088eb9a12195c64a45ad8dbe1bfcb3886a3083213b40eb839b073e0dec1be82d905ba1af4337929b29c623ac684865b0b5a1ecc3a84681951e1584543427388f21a8c13993b71a4909ceabc8809276e346c47b8d1104364e2c94d81dd0bba407c9f582730d02178c2d7870f08624bcc16e839caaf34edc54752e5963a2c6458b8b2103ba4a6c2b0866f0bc61774262870f2c961af2693cb231a4e2a4468e8d130436407c94d866f27d628f49888ca118b6131421a951293970af4aef89ca94ff4b9435f49cb857a272c2348a7f277b4c9438286cf0c2e4e8e24592e98d6e4ba435f502d83c2178a53fc35f057a272c1b080872c6e2a9c53f902d27464edc2b8856d13c14e8e22c8a2d13d259c49de8a28a5af4e8c30b502d943a27ac519856b25ae4fb4108902c954f0d845534a7f857a577c53f52adaa021c1a93dc0ef0d7d29fe22c92ad24f6047453f95792cda31a46369671264a319ab36d27b023a1faaabcc7eb18dd29fe93d811d06be0af40439637139606045538a7f2af250a4b138559171955e62ab81dd2c3d29fe08e8a7f28522f2a53fc55703ba04740c68a7f0a5549ee1af82bd010e58dc4e58181154e116493d8ae115ea2bbcb388aed277b51949d1c3bf24a949ee1af82bd255a021cb1b89cb03022a9c2348459274649ec59d8b372ce24c9459a527b8aae077493d95c9259949ee0c0846908b249ea9d1c181167a2d5458381dd0ad649ee2f184c50d6e1afc33782cb0cce1a8436393ed255e49ea956d583010e0d7c15e963713960604553846b27464ab441c8afb0ae251a43288b3527da08e49de4aa787ca13b424d86170ede1b5cabc806b154d523e1f993bca86313b424d876f08ad4ab636f9430954f0f9424d86170c3e1b54367804f26f5272e15e95df154e4ab415e835f2cda59f4a4783612cfa11644c8897904364a6c3378a3d13964faab3ec36113a559b655392ad057a0d7cb369679291f0d844cf8989145a086ca4783bf0792279c27693272cf7126c16c8089053d59e61b08a20acdb4ab415e835f2cda0d8422c967512f725ecb3bc21b299b046c18d497b93064a6c337897b079215aca66567593324a6c33786b905b259be0f0839eacdb0d845098a25136a504e1bc92cc92f728f44bd4aa7a8264ab455355bd873e0b6435f5413a55a0af4aef83612b7a26629d1cad528262cf2988c5f32622199a956c2bd06be4ab49d19667823a598cb339669843655aab33d42914ad598ea148bceacb302240c953a386be0af4956811d08b24e8cb2c929b0cde5474b30c11d2c9a50a452e9671264a2952b2cc11d08b250a45e98bd52ce24c945e6565189de17aab26ca3d14ee0f24297856b0d6e13bc550466d823a0c6c18b86c90cda09c414a8291275a0e64b23c15d06d60d6a9d1c2bd2b064ab69568b5516822b3c57795dd0cde28f4ac58b00a55b116495693a308b24a6c3378a3d2a7b562c57053a388b22bac956d2ad253619bcaea8c96a6c31b641ad4c978cde1ae416c839f0732077464b530595f6499c56452ad968e2b2c1bc95dd0cde5754b3652678ae24822668c2f72609325e564837916793236b288af49743195ca394a7b960a2cec0ee856b0bc528f627686b693374ab4522497f8ada07743e2d2670bc50af61af83612ce60af43e2897f135e27ec5568994930b1bcc38f47c586be1f14b3982bd133626144f8ca8d175e2ab468b498588b227c46288a69130a312a4f8d61d08b227c451e929b0cde1c7c3798bb3155a2a3a51ed47708b2345453d8d1a93e351dc4f8929b0cde1c941b59659073127c66688a891a2a2eac04686ef090e12142628c9693371f14b3982bd28ee116458e8b1916362b144be8a3d164125f63779632857b0d7c3e2836128ee0af44cd897d13e226245138a21079a26b610d936092fb11641b09477174251dc646966f135a25f2646ca1f14f6288a5d0cc8d2cde2e844be4c8d943e26d42fc86ef05fa233c3808a818a460c5a4cdc36108b2264c4cf966f13350af63e2835f057a2a041af87c5057a1164ac18c8ca62319bc35b4c8d823a3234b37929b0cde1c7c37994291749323608e942928f22f4a5cdd42914a50af622c82bd2cc129d6a3c8b52857b51dcb0e834108b20af4a3b8a752cde2c3659f8b4514f717e4379871f0cde199a53acb11161628f637996170e3d0af64bb8a3d057a02342438485077e0f14262844d15f928f65868efb161525de51e8efb147d1f161b087c512ee28144ca89ff2c3a1164b3889fd14f627ecae18471096212f453a4a7b88b227fcb3889fd2c3a4a6c3378641047e2734a8f89ae92ef59cc1af87c512ee2a3466a808d163a116468b821b053e599c2424977ace61f141af89769473013c053497788b258744bb8a3926221164b388a7b1736) (q (ReplayFast.packedGroup 6 0x11524bfccfd24e6341a4becefb1a4649cc685497790ca347468d92731a11219613988f110ca09cc4bb86f32aba492423b83b907760d3e1a786da92ef09cc5d0835f12fe21944bb947712fa321463489ed18f525f6139886528ee25dc4be89ff145e35d45f095af1a7d28be139886512ee2e841af86e3145e13b4ae78700945f283423b83ad06c2006c24d92f1013d283625e959719321c924ffcd6b1a923e24b3c497d96822d4c5a4897d159d25de1398a9512ee09cc478497790ca51dc22c89770de60d8438f866f13fe4a6c5cd811d0cce50a42fc8bcc93ff1bcc38f866f0df651dc22c8b0c92ef25dc139886517423294a3b8459139619bc1b0929b277a2e6a4e5c477075a57640438725070e0e2406484f325ee1aea4bbc273141a1164517961704e611dc1d6801b005621945d0835f28ee576404384590e4a0e1c1c480c906c213cc4bb813113fe266484d89ca945f32945d04a0d88b225ee59991fd164d21961398a9504e625ec4328459145e0d8450b945d141928be1b08a2e952b0d7c54a4f6b823614aa69ac7112c92176a4bdc86504e60d7c4788a9512f53296271963a92f711649338361194a25ecb3a8990994b284c512945d14112a4e2588a92954f11dc5538fb8991b015c1fe4b2b8cfe1b9c3884ab7a70e2efa432c27311e2219254ad63d16562a4e277847290cb0604432845904e60d7c549811d156e58f423b8473005a00ac00d83ad047a04c464684ef09da598c54a821b1ed60f246528caa991b047492684591656598c54a821b1eda3dc418c86cb0a8214aa54aca9523fa2a72595d63d1a6a11ca55bcd6d2a3a2ada549c459165656fc5aa486584e623c46468ba106be219413993b912fe2a4a69ac5eb2c7a11dc553959a9527047422c8d35253619bc33f951d249a1164b26963d08ee0eecad58a9b28ba2a4a69ad24d08b2523cb1e8477077659c469a866f2aee199a69ad5ab1a6a51746a3548f9a9a517469b53b9991a2e841af886504e6523c9dc897fac7a25faa47c11d08b24a6c33786b709da598410d93eb06320f2417e8b98a8eb086c80f53b988b24e4669c91fd1a9d325e071809e991b560c4324ba184e6499a4bfc4ef08ee566c55385ea90cb09cc4bf886524cd29ee53f961890cb493422c88f110ca4a6c33786b7098a12c427784ed08ee0eec5d095ab14f654f25d0cc9719192a9e00d929892ff09cc22c8aa724ce4a6c3378ba112fe28f4570497f92fe28f4aea8afaa5af1b4c36b863ca4cf58f42394aa784e6116443288f1ab8658f423b4865964e56fc5a347ef89ea1af2336c11d2c510af62d4871084e7021c1af82bd08d611a4b1b827328621a4433687ef13ca23c45538865010e23346938a2184224e1a4f3c5650e0121960438865277123c615e827313ca19b4a18869108d2021c4f388f12771279ea18866f28ee11644db49e582e60e242cc89b98da21c8a4dbd29b07da34523f7c66d04e650c4337947708b22c741f68b1a8cdb09cc15e94310d220d84b1b846908d60d7c043866d154e26dc51092d70fde26e44f3926713ca28b296bd479023a560c93cd42917c12886a3b8b01108a2d242ac8a2113cb55749178d270712032427989e4944349e45a949b7944250c4337836128ee116496b89b72aba48bc1a985990daa186430b848b13cb097435f49b7936e27941f68a2893cb1b9433385f9272227924dbc9bd136e26ac37093918ae21c0296bd4310cde51dc22c9479023a50a433386c70bf214ac2ad8bda944351dca18866f08b2199c2f785f925ae2bfa336c27306c20d7c3369391133e26264c48a21155a26e29c8d4310cde0d8422c947725362e6a96cc1d527212e6e1f68a1e8cdb09cc15e835f25b21164b3394310cde51dca3a955d069e0d4c2cc85090cda4a6c63894d316f919b608e929b0cda2e6aa3ad29b277950c6392871f0da20d4c2cc53bd823a560c9bdd42917a54b66a3b8469010e4b645a0884516924decaae838707124ee606484f326094dee77d8b52a5b351dc22c92d90df61bcc38f93118cde2c32982c2f70d7d2c3694d8b0ca5b351dc22c95df12ed27fe39293ff0d75272e4e593111689272e904965492ef25dc5798ae915d62bb42b6947492ef25dc4e589ff25b22c14979cb450c962d3296cd3050ada1c0490486e1159927fe27693270d6e0b64337839f2536077459949cb93962cec5a28b4d2c3607744398291073d272e37f87030dc215b459a497792ee290a139c2bd2c6e0d7c04389cb04e627fc553836113be281496c8a030d02577c4fc52d988d24ef24ffc27313960af422c92d909de0d844ff931113f54b6613989cb057a116496c8361140a27fc4fd931109da11642f9923f2ce2199c4fe866f2c854b664e5827306c227e45028a0324e71b7c90f427384e6272c043835f057a58dc55388cd08d6349c939848b0c2e1b5436b86cf04724dea939c8cd1a4e060435f92af291e126a693c61f0c320fcc9dc4c9986d649ca340c6df28a509ce4e582bd08b209cc27781810d0227c498892d928522eba4f8c11728522eaa340cb1d26222c62139c9cb057a0d7c22c8d2704e61a045728c5518a229a4627821b203e4a6c337931127d628f435c84c518720b6421a829f0bc6062418d46818d021f1499289f115172a2cb388d1504364c4480f93eb09da10d464c4a8b9512590454547c58f8a) (ReplayFast.packedGroup 6 0x44cab751f98c8618fc84dc4c1081d3e26af285389ee3190c25e82d50d393db628795b49adb19cc9864ce187de519265ac6730cce1b043894cab8daa18fa58ec2df13f52a762fd861a941b1bdca8b49fb83ba0e7a4f6c1170635278e2d4927c933f0a5c18d4989875a11d215ec6e70cee0af24bfc97f0ca6196465a497f9ad2195c66243538b4a1c52139c27313da09cc1a985150b3205ccb1b953913c628321a9c27306be14541a9859902ba54e434084592ce625fc577899f166e0774b2e497f8a2a16640ae89fb153a26221a9c97f04e614542cc83532aba11a4992961525d12a7608b953092ff0d7c13986812a7214542cc815d12fe11644fd921119ee28b46428a8d156927ee6708a1713f62a72517c4b11ec925fe13985150b3254e43408a2f12fe51dc58e835f0dba32ac6b68b5313ce2c026b6cd6d243e3dc26b6cd592bfe3522655c6cf154f0fbc30b497f954e1a0413985152a72166451784691eda32ac1af8d6d16aa2d045a9897f160135b66b68f890ac2157c6634f89a76e3dc66b58ab5155a2f826b6cd811ada332432b85770e0532ae28a8a2f1ab635646a48cab0cae4b527b6c51507de0d7ca3285390936013404f80b301ca328e35086bc954f585413946818d0227b4139431984360c624f6d5d906c258f423b802d0056006c1dc95ec8d031a0413985150b3227b43798b1c93db09cc28a859913da54e4afc963e952b04e474f49ed84e614542cc868106aa4a142348173010e11644f686f50db648fc2f786670cde190435b86b909e64bf24f6c2730a2a11a49d1853291e31a3432082c70d711a064f68a9513da499c34088f1167627b4597845923f925ee30186da91e309cc34089ed11e2116494d866f154e145c4bd8476954f116494d866f154e122c35b4aa788b214e40898aa723fa50a45e44aa7a8522efa50fc04d01ca027a478c68113da11644788d3723fa3532340c9ed0d02499a4ffc5ff0c2d25ee27186b68e6f01d413746818d0227b454a845911e21cdc4bd49b5818e5802340c9ed154e1a0422c8737a53619bc4ff82728d0309cc4f68a950d02328ca3b836106be23c450f89b50bf21b844678509250a1cda651c9ed0d020d844788a2529324eda340c9ed0d022a9e23a83ad077214cc139468184e61a0422c929b0cde27feb0a86b68d0327b43408475005606041dc801b005a5764af682728d030d7c34049f1887610d421491ba8d0309cc0c0924d08b227c434088f1030227fc1f184ed1527126c3b7845093ff51dc4ff8a930cde199c36085f928a632ca549c7250e3e0dac36e926923f21c024ffcd4719521b8432886fe8d0309cc0c089f1249a116447893910d020f8c276844c8d031b7c4ff868123fa328a4ffc9e7195127c654985eb154e03144ff4319863227c43084cfd875a01541fd4b0d8bfe08ac30c49ed93da09cc5868515194b0fbc2994b1d86a61c8a586d67313d92a2e2ff822d0c3127b6139953906be1454b1b859902e648445868b1d13da28bc545898d1933086c9c389bc95171164a9c85150b3205cc4f18a8b18da29bc623821b253651d433793eb286210d42188c8b173716a42ed4a8baa7214542cc817313c605745cd8aa10436145454549ed963a09cca9c835f0a2a58dc2cc817324222c344f6898d043631ee9f58ba1877e14ca4f6c2730a2a54e4b1b859902e6283458e835f24222c3422c89ed189a31b4537808d0436121c1df95430a7207bc09481d9174127b613985152a7258dc2cc8173141a2c741af9211161a11644f68aa119c6086c0468487077e550c29c81ef0252075c5d0c8091d8927b628a859902ba27b258ec2732a720d7c28a96370b3205cc9088b0d02ba288c5558b1d174213bc2f581d5022e06325d0cc772a72288c28a859902ba35345cdc8652ac52c7663b8a2302ba28346768a8d1a992c360ae845914862c3458e89e389de278c2f54b1d93462d145798b3b2c3607740c6818f02260a5429c83bf27d52c364d18af302ba28345888b3b151b02349c74a8ba7d627c418d49e3a4f607aa39bc9e30e6e15dcb0a85e714251cde9db8701240a289437094770e6d27ee04689fa945f0f8caf784ed0a72013424d4a0d93fe57ec23849ff816a57d24fdc487032227c61df81130a7127b608b95629397036ca6e4865822614d2404c515069f015c029853884e709cc4788865069e2c7468b835f10122a32475c2d90f8b0de41cc434f84e623c44f6835f174223ac1b0886504e6493422c963d08ee0eec1a795ab0cde4a6c4f889fa869f58f423b83b9077611643e2866f13961bcc1a7955c93974a6c68e8c511a2a2eac1bc94088f8b58f41b089cb147a11644ff86b709de2a2cb388c530f8a27f24ffcd1d1522348c650821b0c96407a4f6c86511d609cc58c924d08b258f423b83bb13da585cad549ed90ca23ac5d082732c7a2c6437d8459163627b498889ca93db1164b208b22936f1b4c321497f8aee5892475c86504e623ac4bf8c5911e221945bb947718a61b94b198c5092ff09cc47888eb10ca09cca3b897f08b227b433789b693db58f44e5497f941a11ca475c27311e223aa4bec5611a1525deae1847491d709cc4758a930bcd23ae432827312ee499c22c88eb1a0a47f468848eb88b225fc4be84ed23fa344c47592d492fb1164926897d253619bc8fe8d1325aa23ac35e864104b2))) (q (ReplayFast.packedGroup 6 0x44ae1f09492a1a30a449a550c5add65c2cb8a974306e65bda76fcedf21a20a4c86250d3ae2e1af2863cedb224e3bb414b90c097fb021c5fe4effa77e165cacb8f649deb570c23a959908ed3b86770912b1dfe0a548694ee19dc20a4414b8ef49dc33b8414990c6aeb30de41b98a46aeaf0db456a56e982d65ba2baac2c505115d4e2e6859aae9f0b141425709ae125d3ab31c0b12cc55d46b8797170d715c2eb858c10ae9f34aca828d44a68f00f49a3574d83fe0a2aba5c1cb25152ff61d6802e8adb15b46008571181915b62b68bfcae9311d42fe83ad0c3957b669595ed1ac136ceba38f5f1b66052479a5709ae1233eaba3d73d1b96053c7e1573d828605146fa55ed999e33ecaf68d44adef5cf42d296f70e2a1b1437394071ae95cf65418a972e7a2a3aba2d71f14855d0e59d92c5183d5d0618a92c505fa2dbab9fc5b30b5234cab8acb2f258a305aad7d5af0aee5c52b9ed5ed14ed5b2e36c86d72d955ae605896b8ae17142cb858528ae7713bc9ea573985ae1a82a79d0b929e639cab8ed71d15754f0637593c0ae6f30dc1b68be8ae6b0dcc1cd5733a2c646043879184ae6314740b5972d2e5f58042ce572d8b2e1664238816b04055cae287850b1a095ca60b48598ab431714ad0571597122e342b68b96ae1f1afcb8a86b8adf75becb875727a4122e62b92c37316bd30f62d48c1e97ff30f41b98bfeae470bfca034bfd8aee2ff2b90cc5906e63042b8fcadd04ea2d4ab8ecd8104ea30dab8dc425087e38f2b8cc307061200ba8fbc05123ed5c5e05980b50d4129ce5399578ae2b12dc27f5713896a13fa61ec5a91879450e8a191b1068a4182b88c5c50b3a05a42e684c3096a1af2b87cbfb06fe2e0ab33d1610bb24212abcd5792cce3442b86c3730e29244649485a312215b8e2b496e2ae0b481c017811f0a695c0e5888b3b16422cbcaf68b04add75bac6364ca1ae0a5c0c65055a1ab423582b85cc1118160f146025709999e0f146955707986e4e7c5ad4bff8b662ffaaded5bd176556d6ada8c4718b215ac63655b5ab6a15c42b68c3cae0b333c695856b1ac15c0e2b8856d19615be6aee96f90e255c068b19147072e422ab7fc6f90db55bf65f7837f16ed5bee1bc96f986e62dbab7bcc11182e302c60f95ed18095bd61b98346ade7318c2d28c6c8207040c08286daade307141c856ef85fe0bf45b356ed83e606a2b75cc4d18c63164af68c46add314742cc56e7957e0dfc56b56e58aba159c61c56e38aba3162b70c51b08e15b7e25f8454adbb15746944467892e3ee4233923cadb715945804a738ab6159453956d98aba159c64f56d78aba2a3ab6ac6490ca62d2ab69c6d10a655b467fb96cfa302152c8b856cd816602c41c956cb877a43cab64c3ab08255b1e13693f304cd5b163258d78ad8713d422a56c182723fdab5fc2c907255ad61e696b4ad7b143c36655918ce25642b5dcab904362d5a357c6730d5d5ae605a85cead6f16842f556b58792324ab59c3870d221c82b58d5371a095abe32386710d5d57e627884e10191545636a851723f118063009514a6430f8c99046038c0657e2b56c3dd0a715aa608996a8ad57086cb44c31b062a044c36496890a715aa61df853aad4f078409c8fbaad4b08a411a802ead4713b424d56a18286052c295569fa70e2ecab4ed2dd09b15a6e34494770d724d5435b46afa03e1abc14896848eab0ac43aa569981be1aa415b9292ad2f0bdc27c86bcad2b04e480c4c91879a0f2464852f985fa4be2b49c5a10e295a462ab9622ad1f117c542568d8ac65a2e26885e2ad130efc30856878b121b2c18a52fd89aa4bf2b42c5f30cd15a0e25d85c6ad0312f45528476acff086c18a567b8c9621cab3cc45f090559d619e922eace71afc12f8450acdf0edc20b566d85a20a1aa9cd5390b39599e2bc8c9eacc7031427f5661880e476ab2ec57315f5595616f966eac9b042c09f564b8dee1c82b24c0f103e6590e0628502a51b11649465641897611cab1fc4b108e558f6339963b85be1ac2b19c1e10bb934d637485a91a69497e28785a324bd58be33995dcaac317e43779560ac530b7c357542f85fa50bab12c5090b39586e05a85ccac33116424256178ce61c42b03d5c32c0312ec23855ffa4122b3aafdc68f09ce1ada540ca81289957e61258642abeb168439155ef88fa1ac2af6c50d0ad60f1429455e5803200b41fc55d9809609a2a0cc50d2831573e11c861eab7f534c6ac55798ade55e2650cd130aee3282adecbc90ad62e5aadad5b5189d5546aa88b05167615ac5905551ab7a55442bb8af8ab7b2bec2b88b16ab6b15dc61c55af975215c45c655ab896a11a4249541b8102021c05680bb2835566e2078640ab073fdc72181451f0955e62ac8caeaa8712ec25e8984aa7b17e43388668aa7312ec2e655318cb2193c5a655178b52168c59851e788be3db28d4c5a50cfe117c8f3509583aa0e6a848d0912352176484a50918baa174c8485499a126469c2eb91aea1e70c2c186802e9fd33fa419890f29c0717fc107481b9c06206aa47c45f23f95176b038498a8a70b14143543189861c829dec0c70b8d4ee61d68470a7470c2c2ff86da8373117c0dc539184a61c1a988c55f0bb94bf62bc902ca5ef16a42af85daa5e307842ef527b8b5254d27c4c5090d963e224f3c6e313cd499e2d99534a43f) (q (ReplayFast.packedGroup 6 0x267c1cf53598de61c7c16b955ca63716fc2f452a384664fb28c2c04700e9460637b8704a2fb51e49088be0a2d71b8c37f509b8dee1a543904ef5880e45c2650d69b250d2ffe30b8b0d07b527fe2df85ea928703c496448cd86c207aa447c2df07391d7634789428e6f1434380c1190a551b7e16593fa8d1716e42f541618bf650ca087c0c3018a1a72083c36506ce0584083836109de1adc337810f114e57c402d88d9111e1b7c0ddc3730e25043e0b0810709de4ecc35f82f70bce17b40f39236820f05849028b0d020e0fbc3b0861f0c2e084436a8539023e0434ade802e821b02040438498820f05849028107003a019403380af017a04bc0f988cd2be2156c6d9410782c20d849028b0d020e519430b86d50bfa0a2c08681bb2a1618e401796e902d656ac2e680c303a21a8419f838d22d6460c898917122c6107c8288345021e300c603867f230918e604180870b3906ee0b0810728ca185c2fe810d06c25174a4a950b037515b632294e88377171419f838d22d6460c8b18e43230210e45ff931a821b16349b98492820f05849028b0d020e17ec30a833f021a02cc1778736821b0cfc12789ff05ee099a083cb0d06c2041c1458161161a48141ef93750a3a05ac2ce848b27a65ba42d080f5030248fc19f838d021a56d465094af2b5d04368be905122623c148b89163094201ec0db93590576034c03192a4821347bc8ec842d1ce1041e30c821106c204341b08b0d0516041c30c8161240a0f7c9ba80f50302042431085c5067e0e3482891312302458c9ac875d25621e6487f825104aa3bd48a38e4322f2017406b92a282132c340b0920507be4dd4084816107be104c2e281ba84ff0b5c35c41bb867e5b420b3c4a90b065362084c10b02125bfa087c33f071a093c828913122c63fdc13f90fe820f18641088361020e0436aa89579258a15b2083c361161a058490283df26ea043c086810702ce008c0ae81bb0e021b7436d41bb8b8a2c3414596ff0c420cfc1c6913122c63fdc8c0973300fa0aec0dd86db21361a3431c868b22e243fc06484ab03f6032c3e15375805e5bdc0418081015a02dcb76536f85de1a3435e52a389524a8a98dd7272b411c06380936ea40b0fccae7416186ce0582417c0e101451d862fe83e10c2d000e068800287f3187c30c85fd07f10586586836102c21d84862931b28ca4fb41f0821127a21ae435f866f0d1613ec7b293750226068c2f485a1105e5c1403496c6905f5084902831b0afa20baa10c851258a2282902d4e3240a214a9bacb0d218a51941f086bf0d721a2c34684fb2e7601d42fd93ed0c4214d49a186d10a32190ca51802f04a6020c0d493751c86460c782917922e20334a1053d1a6364fb4108816128ca0f848628761161a4f44ade9704a7a302b4b87531b82c243143b08b0d26361ae435f84e927a2185c36a85fd0a721a8408f80b92b0d4f4698d87610d7e13a435c8161218a2c341f086a1017202fcb82531b8ec25d42862c3f52b9d1d860b0836105ee1d84a3293ed0bf60f841fa940b042208ac12f825104ba43148fc86d10a6a047c0d182030bda1ad4acd50c5aeaa47e436885352b7a047cb82960f040613fc20787bd27a215a446b476182c21d8430b8eff8daa14ca3b0ceff02c20d8411586150ec2047c29897428ec31d840b083e11dfe431417b8239014608ac177853512aa1464101931b26eb15a4af888970ace235a98dc1a929b64c6a3b0ceff02c20f8412f825d218a0bdc11c80a304a208ac1b0975526ea047c10187611eca4f429bac0a32e06079c95d9582a18b3bfc115823905de0bdc0b093750c2e1b542fe8539023e080c86253759dfe0844ade822b04720bbc17b816107c25c1405d90c58d424dd277fc2ef05ee058430f861907ea17fc12789ff867e01d4135416186c24efc77f89ff2b9e519430f86170bfa058410890c50d721afcb8b84e90d420b54b63c33f2d8d05860b089778ad25b620b0ceff0c2e0d849df89ff2b9e519430f82110bfa431417b80a304ba094412f828b02c204bc0d1973112ee17b49b993d082c30e340c09703033245ac721918322623c148b18f8520a20334019843900de0d1407b81b702c21d6c39d57038352253ca4950c5ae2a56f486297312e5a080c01795ed816e1732862d5ed2e6e1b8c862536fae3a5c1a77fceff26de1afc27486b906c249449df9223067e09b413781fd05aa185418786a10c721b6ab22c5a10bd14dbe17b940b05de3bfc928970b04720fe401380212dee4c6c44b81e709d24dba98dc5ed0bd24c6c0d455edae124814b22439183a60e429e8d18322e244c47828e4322f243fc253842d0c4e033415c8004a6eb13fc35b4effa4a24efc1b0974126ea084430a822b27a20c3c36d86dd2a165c4477f97032bd95d0e18796fea6eb186436b86cf26ea012c19f826eae8349441b082f728165c2c10882390c2a08ac12f825104ba5c541fc93d1061e0eac1d886f90c42190435a8f05230645e48b88e4322fa034ca105737abda1c04862570b85de4fb430c86d70d9e17fc9ba824f00965c2ab81d3b72e825c0ab8ad551270e56baaf6c7012bd95c2e19f826aab7b20ac02d938710bd56bead795bcab2b02ccaca56f780aa04bab75d737191556662668b9aab2f09d49cf54bb84ea0a62a5bc5631541524ea5b8deb297636aa9a5c2910731) (ReplayFast.packedGroup 6 0xd144504987810a38840438e5d1cce198c4af486f810e02047a8890f08be239c275849684f71bd4383833d10de18840418de1010a388405c80b7002a009470781fb0f321dc44c38dc51c0208f4147835f04f652e26e2c0851c4207ec0418de10102366405c80b7052a53c413d8341297121be05b8023027a37140428e210102095c1298e2d055a380414881391001218e05b80ad004e008c00a97b510c621bc09e8dc52f7237c40f993b32d860feabdcc14b1cc121be05b802310de02dc0118647027a5ee443e4863810236640438e5d1caa11fc24c886290df04f4bdc886e90c702dc011813d10c65ee609c8dc49cc7166c731890eaf6f399c3128e0eaf6b02dc011813d1b8a04e443a57b3817602e4a3c93250d415ec60428e21010e3974733866312be56dc4a257af89da0f9424d861f255e4c9abd6c58d26e6125a187c02d00560c3abd5c50f25f153ee1f794fb277525ee37b897aaf5300ac28d971d8b3a5c742cb57a788d216dc2cb557b87ea55ea116c5ff045a4eeabd2c303022a0c5abd0d7a116415e8e07493f2adab5b5459f864d16855e861e68b10af3f1b2418a579d85e64c9abcdc1f72f330acc3a954b388a61154a59849189224e0abcbc027082d5e5623e9330af271b9437f5791823a286abc7ca030236268abc6cd1b1a4334a43238d20af171a4435c57899452191c51857878dbe1adabc2c4f90d7d5e0e34686b8a967039c070845480830104a5957818c72171abbfc6eb06fe1c4abbec6b7105e1ae2bbdd1031ff60cc48b357798be6233a865c36d0731163e16f90ca87730ee42c78476aa331674a8c8596a89719bca25533d80324cf2bbbc04d014d5dd611986188dbf130c36f5773867e099aac8c64f2b215dbe02e976eaee30c0418b576f80be018c6e2482f930a4d549314045808a20babb4c0550a65408e287921c8f0f130c3c34eb3aed2408c75945f5852e003c00387710e861ccc9ba82230bea0f0c306576d820204142cc576b89de124abb4c1891d655d9e8ae862721e94b06960879897ef32045fb837f16fd55262569548a3d303340374757836203743ab51d185a20a3288ec4b30829446e1e3860ca2270cdc3658550a04f179c07885e89eb33d3c88d91cf0c5a47a27a7cf4f2226188c88e4f4f8c4e18948e84eb79d6e061c0c18ecc9d6f3adc0c490269e8f3d1c7474f3f9e7e3a0a7a5ce951e9606147af4f479eb206147a34f3f9e7e06147a74eb39d92060c7595023830e408a817c189030e40babb2c93b103a086c428550780760a5ca8393748f0f0b5c34e476783ca1d9c3c354bdaeca52f26dfcdbf02aa05247f54dbf9b7e052c719576582aa05247fb5763805204a2bb0c02707f55cb6245972caebf03ec0b1575d8b063912731ce630b063972badc029027d5d4625d808eae87052c6d1574183a214d428c813cae7715fc0bc573782923ce27dbc3fb005604a2002c6270009378e22293489b6f378c0aa814b1b6d378e6f181491f6d5cce05880c50a015cb625893b8ae4f05dcb83c0172e0d0d261828348ae3b07340bb571583a24aeab88c07d00f63abab85c2b912295c2609c8ba4ae0f00ac1fd5703805a00ac18783b0a933488c2f649d5942a07844ea5091a1225262b7fc047025d5bb607481f2adb34aec09f80b1002e01d225cc4b90766105ab6bc625292e1ddc3da865a80130024205800b001e1f0ab68d6d118de07644ee56d183c2075c50e535388464d4aa56c3ad2c01245648a94acad8f144439656a78b721662b09c5b72c26165ab07c2d50d3157d6344863cab7b127c26d536b867a08dc9b5861887771b542cc859d07765802adac4bb08dd56ae547856f154156862bd8575150d564e2b496d6ab0f03a40f65579a40e14caa96c55b13f153a69088a1a8433086496254db84e20a5476f54d98c5a18948b954c9856654b23d3c1c102ed065e0cb81c102ee00749c2474f874e129c031807f036a1d5c3a787a7130e1d0c23292e102be0252981c0df26051cc61d280430e61530e23d9510a9670e8c20e852707a551ae26885dea66f0dacafa5011ab26230279bc1f303c201ac0338fc30a96429a6e6c79107a925ce108826a922316a47e247f380d6019c2d48dcd202e051479b4013802620e405e80af00ce01942b181f31b65004e4428013296650d4382897280270074009812f0fe6244499b80c1017a17347e2883900ce158c8089016a66f49cc41c47f3818202f42e6946b1b9a3f1428a85991072019ca6493370fe652cc0ca94c3202d53266e685610a2a16640339017003a004c094819529854cde00e8013266d221644294b38ac620e2442d4b329b222147e28881107202f4057806729912216a5994d9107202f40578067110a2204a64c1f3067e5a9a442d4b329b220e42d486f3110a02f4057806703e60784a6454d9907223047e286f30b52231aa59d5931071528e1088268a8d716a441c54339ff252cc72253df8c4e4062488c8390b522442808c139110124a61f486169247047418b4919828a050c6fb48ad8cee404241cc8392422248a434d3df00dd20e6035806900ce3f1441c88691faa15047eb4869827221a241cc869027222b441c833d00d6019c7fd8ff30c4e510c48c48ada8f222b443493c112514f4e03580690c814f461f4946485d30adc174537581a251aa122c2b3048936b60a28dac933f))))) (q (q (q (ReplayFast.packedGroup 6 0x167c13a8837108641042fc858490f3020404290c690170204042887904ea3bb489382972182098489747ff917624043ff81b910011ffe4108373282a4dac0dc87ff122a20d4a9b880a922b52e44068909827216cc8024821911224240dc8820921353844b249019176240442b80b9004a237c9178707114a1bd41bc824f2ece226245dc90111762232480c08501060d6c36986d70e0e236e13086189177216c0dc88bb100a09d446d88df84c24f3a46dc8bb017602e4042922f0e0e232c37a837f126222da2c7c0b9004a163c12787e184aa4fb22c7c1b9103a23144af88830b1e25442fd87d50c86228437b830504ea5bd44ba458f918a0214041858f0fc20db4450835b0fcf1b5c30c458f842208dc13dd38710a106e60408085285504de05c8015004a09ec0dc8883026e2544127858f122e23143f0836d121222823f0c081010a5d9c13088da8b1f06e449d813712a2191c4b480b9004a093c05b8023027a220c12f82f304c623142c7976707160d74bb290d90c4e42f22c7c36d11420d74bb28fcd066242f209bc0b7004604f40dc8883010e020404280830c42237c2c7825f04b2098c3f0915f06b62314450836d240245747f88f0321ea435c1d381371229163e0dc88df0fce25a404080850b1e0d7c15688a1042208bc96288508b1f220c0408085103a163c45088c506da0b7c893914504c23b6a2c7c81d002a00941ae833f047a163a46fc0b9016e0e4c05b8015015a01d405c88df12020e2c1af82f8920302b400a807511be25a44808917817202dc00a8025071624261ae835f047a5dca480c081010a096c12a82ad103a23841ae858faeca163c46248e1817202dc1c548df8dee02ec05b94770d1218f432086d504b21af427a97808fcf02144418081250e23144ba83790fce096412a88db855a431c40e47e793de19023f0c6d32a5d1f56320808501060d6ca7a89b683734f643858015015a01d40dc802304c61f543f096ff0e0a1b443f385328fc300540568075016e020404181a926525bb23eac08504c6020413082ad04b606e400a80ad00ea106435180b7004607ac09487d50fc21c1436885370fcf5ecc225954a8fab00540118129016e04f446d87d90fce1f543e8821b02723ca246dc08101063d0479f8f470c4e1e6432e887d8f6a1dda0dcd479037121361488e86902f3a043058e8c8b3f021c04186d10b3906e604380830e0a1b440dc859d297106e601180b70e0a04f405c80250dea093c34b8083010a1b4c1c9835b0da202b40438081002a167c385826304c20cf415680750372561440b8f5911b6213422f89010c8e2422426c9330c8e256a40bc0b9004a093c0438085120a226443a88df128a3f8440941b9802a02b403a80870da2020c2cf8085017202dc369839306b61bd434b8081004606e4b7692852dfe06a43f08817113221d448e88b72a521fb240bc8171282191c4b7481791c224dc43e884d155a205a470c081010606a432386771e9a1f9a0dcc6971b4206e446dc8db0c8e23820dcc087037225bc48f895b235224220dcc6471282245c49981b9120136864a5891d128a255c48281b911bd24c6350867f22791e5e17982ac84f71e5c498827a9b3f02e405d86a10172009412780871c2202146d04931817200941278087010a24c46cf8e111b43368470c86231289367e05b80230c4e21d409e8087010a251409c8dd11b7924c66cf86271262189c43a80b9004a093c05b80870046021409e8dc5027236f46e384a7074e4b042054dc5883e109432a894b128a04e46e493eb0d6a528a6cfc023016e02e4012824f1b3e04f46dd4d9f8172009412785451c25261ea0a80b9004a093c05d80850d42261c6cf8da10c4e21d44ab837f1131368670486631c31367e70f86631ca5261e05c8025049e021c7268dc71c223d3c19888748f2f1e5c4c38d9b817202dc1c94987a64a261a6c4c0bb2bd9261e3cb8975110623141bc8883282a04e46e1486392ea220c46283791c751e5e310827b10c64a1c4c394791276257c4b4865512760c444628d8906be22840318087010201dc0428083110650541b68d971c9a377c6e18e1f094e0e9c07d827908161e5c395803d00764faa6c4c8c512d202e40568015004a0be440e823d2eca0b7c6fe4915857207ec01d8914930f4a1c992893b12be21444b486550c422314041835d1142018c043808100ee0214441941506da365c7268ddf1b86387c25383a701f609d413c840b103a1e5c117872b007637fa431c863245e257c04380851c3a38fc4c386631c91261e43180871c7e020c6ee922f0e3a5114bae890e90c751e413d893b12be17cc431866f0d1225a432a866712be218c38e9445121e188404084a7074e102c3cb879b0e864a744c3879908be36242c18d9f1c2a094c12b8e0526ea38d26c4c0810106375c6c4825304ae37549ba8dda930f021c04280831bb2389c2c18e5c90c70204042864104a6095c156881d10c6261c3318d919b2237ec14b8e1a930f368471c82971c0d218e0438081010a366ca6d8e2284f7218c13d80831bc2021471080b9015a398c6e289870e3a1a247258969068a22841af88c505f2207416f8e2c9b8b398c6e28639297302ec05b85cea6730d147254dc5817202dc36c89872672020c6f080851c42392c1ad8dc49cc7020c6f080871cc539762cd890e9b8b) (q (ReplayFast.packedGroup 6 0x1f4440e82f905be3f94893904d229243c419786650b091f461af88a110420d8c42841b9918a220c05c80b706d60e2c1ae885110f20e64bbc82d9037224ea3a7c13701765e5a2cfc97511065774462458f810202140418eab068a3b1a09bc8430fa20d7405c80b7004a093c1c581371142223444c833d245e22944009766826f1f44421813700da167c462858f116d167e42180b9004a093c3e8835d282a04dc03680b701060e2c409858f11060c141b687d90b3e1d3c3f08627027240023a7c7d1026e01b405b80ad0102020c11b83291276191c325896911ae5b0c0f981a91d961fda2cfc8830dde02e405b87d106ba0e2c4218025049e505409b806d010e020c135915f046e24ec2f88585121e5894366458f817202dc1ae838b004a093c05d8087010a020c19e922f04d6214c11787d90e0e167c2e786a11eb2163c8db85830e9e2032409c0b9016e1f441ae838b10860094127813700da254443a833d06da09ac41b822f102609d44a248438fa2210c42bc33d2885214e429942310b5214e400836d111120de0408085106d210e31087d106ba04dc04080851142220c1b1881d11c223141b6895f04ea20de7768033019a021c0429137270244d2414c0330cbe47a43da873e904302040428399258a0b6410882ac8fbf1bac38947d1826e1f4403687df002a008c09480b7027a02b419f81eb29251f7e09b87d1110602dc011813d0172231419f87df06c222841c5836d101742140a48ff08fbf0cfc4628883016e008c09e87df06c2068c450836d1fe220160a28f80900704e47f8480186e60de442b47d9a0a6189c81b47d1817202dc0408023002a020c3ec87d103520d84089812f071620d4a3c94b91002200c42992d31149200e40180b7004604f442b889306f22422401c0b7004604f41b9880310ce5cd42d981492009200e1b992d3121220da400c82925a622323fdc6eb06fe49923e8c0bb017202dc011802503aa04f43ef947906c21c1437a859f049e1a842e787d110061fec45588cb100222da401c0b70176173c44988a5113220062d991e08ff75cd4444885312ca244c4ab87ed8bf2143c97647df817202dc9b847d9816e02b40f580bb017202dc05687d9256e01b40a997468fb300540118129017202dca3c88010ff61f7c09e87d907260de43f64801816e020401180831e96053409e8f248fdb3d540a48f2e8fc30174043808100ee021404190e5206e3b9c8848fd3220e42fc0fc80cd006603ec21683a710d11f4605d80b9010a020c37a86a10fa2445c875910d224a40f41a2862311311f4605c80bb0d421f444ab85b312091f4604380850b1e3d3c3e891190a963f6a3e8c0830c46198c81c8583120d1d3e4498275120d163e2c786250c46439a2c7d1410c4e43b213dc6271ccd04de09b827b0b1e1d3c12f93ec8e9f17ecbba874f27da0944480474f817202b417c93ed250e097441088628b1f09ec09b80b901020214012824f0b1e1d3c3e888e10fda202c12e88430fc222ec46f82951002200c48a880491bf38043138df8917738843138e0890872384042889910ea22dc4a2881304ea0db470f47ed8fa2238409b827b0b1e02ec05c86a1108622ecbd847d1826e09ec2c7808501061f4448b835b0da61b5c95647d1826e02b405c874f04f60d841ae858f004a093c05b80810046005404183931016097409481eb0fa222dc3f68dd303ae369a3e8c081010a020c3f088df0c4e388470087d11b5d237e0408085010638246fc8da90fa30a546e987d0901704dc13d858f01720094127922f12a2382c3138e3c8e9f04dc13d858f017602e405b977505e61b3c34d835f07161c8442188df116d163e12f826305b2186436b86cf0b1e1c1c05c80b7071600941278883118a22844a8836d2ecd163e05c80b7010a020c1ad836b072648bc1cc88c484f704dc2c7874f04f623841ae80b9016e0e4c40580b9004a093c441885114425dca3ead0291e8d09ee2c7874f11c20d7405c8025049e09a410887d504f6220a3ead4790fa91f866cc86271b1d1f566cd858e8e9f163c09b80b9016e1d3c48081b90fc20e4c4628805245e094c3ea4901817202dca5086f707251d3e09b85fb0b1e0dac05c80b707261bdc31e86430d1206e43a7825b245e25a443ccf3b10391d3e09b858f017202dc1c985fb0dee18f434481b907160d74410874e8fab020404287cb9b221f2c6c682911b251f2e14982951bf91d3e0408085110621444b4881d05be386c6c98295270d163e09b8087010201dc04280830b1e24043e5888312be231448b87d5282a228443c836d1bbe387c6cb8e4d1c56370c13b827504f2034425383a7036a03ec3a780ab2542117c955808b02c51f56040808506be1f5440e93ed04a638746ca82931c51245e09b88c5110602e4042802501062544127891511420d741ad88510dae288430c491590f20db43138e0c920304dc2c78901104222dca3c8842920351e409b858f017602e441086a110861ae446f4843817202ec3508025049e210cbdb48df817202ec350894b12ae21d44a2867306f2394a45dc9871086251243cc0850106388499c8de09087189c6cf48218bf61bd4321939127d91ffe13493ed049d163e2c787ff1017237c91747ff91762404a0a8087010a020c41083730ffe202c18286eb26d621e4130825514421c1c8af88470dea) (ReplayFast.packedGroup 6 0x1ec62a28e948013002474387b70f623612004ce990f6e36140038e7f05d23a0c0d582b301b6205c20c84491d2a3a3c313800909563a5c0e885451cf536561989520902f02c41748e8305663a643db8d850186488c03a93f3102e006400d80311d0207dc6ca87530ee21ccc111828f05220a1c7424d958c42189c9128e8e9b271ad42824d91805604fa6c7c4b91d210cee19d8d8485d31edc1744d8d8916598a4e5ce7f000e361245bce950f6e36140d580c50186001c73f814b1cf63a240e4825b04c6098473e8e831d0e3a0403d8061057e07dc06d87890f861e04310879d0d461a6a426c1c31cfe3a240aa8d85039239f403d81d11d2e06ac2578e9904b6098c1308e831d0e3a0431289ca8f6f3a5419d8155038639fa174c2e91b091e6626084168f0703bc9894007800e0ba612d8e88800f001c74a42558d5622da003ce990f063a3c3db80071d2604dc074806505d2030c2a282548f07001c74984490f310ba625b930726261e0a003cd8f0f6e3a6409b80e900ca001c74784c11b1a3a1417480c92626071c3c1ce7b0a863a5a174c7b71d063a641658e8701be1aac17481fb05723a34740881700860a44173878304451e6674187b71b1a3a140fd8e991b1e03a49f980751d02205c00d80310e9218843cc87710e663a24111826310991ede3db8d8f9d2a012c74c80e900ea488c2238e93000e3a3a3dbce991d063a6c74687b71d2a10d41748d8e8f6f3a6435387b69b1f3a0440b96d69b1b13040748065010a0b440649313038e359673d8e970a863a523ddc4a325dd1e6e03280eb01911e260d882b50e991a0e03e82bb0ea1102e1d893da801703640374007826e03a434180650942018c205800b001e0e9c7488007097a1e243138e8305aa03240d581c7038a3a5c74585d324521eda3c4c0e900ca12842a285411cf63a5c0e1894f256e1b7c91a8e7d05aa3a1c74581b71d06037ca4e440b8816001e74d80070f6d102e074868309421e2420586270a8a15047418e7b1d2e0b540e184c3256d1e2609b80e90d060194250879b25864a743d687bb0f623a1c3c4878e8f774b0c3d686830942130c74b85d30f1e1ede74387b184c63a223c7c0df0d5613723c4c5d31d2e071c06482af05a20b547428e8303f61a1631387528d07108c74a465b85a212f4238802d0b5f0a341af828685cf0a4417343b989760ee21d0c59324990ba61308e8884ab4aec73d400787420ba43118425056e1aa406f84a100c6001c205879b25861e3c3d887ad0cb61974341868509ba4e643a8837d0b5e49d2003c00b0d520adc06f8623084a128403180070f5a1eec3a884dd0d0a16ac374837d0e29001e00780070d520adc06f83a105ce0a3c31184250e7a4ac403787531b0a3a0c12a8e810522496c74243a18c46109415b86a901be12843c287810f124b0c3db87af274a1a1498184dd07420e9c2d484791d22580474b4767872e06c43b34bf785ee1afc076826e97eb2fd472c842723852fd620d84211cd92fce038845694cb15d49724a5f860a501a4feceb31e85277eac78c7692df25bc4c389b71df65baa4dbcbf7185e0db45ee498797aa31e41b68c2892df5bec4ab8efb12cb256c5be837f17e9256e1bc837316d1255e5fb837906e62daa4a5ca5f128b5d6452e836d14c9250634c826e9277422c6f5814d1f7524deb7d96ea92672dec1bf8bf2926305340a981551e4d247e48f829505223a9248fcea105263f2a48ed5a12b55245e00c80a10559245631d84c105aa54fc20b491392263e6c23f8e929227120423d8e90921315a46ac856f1a49241e01682090c320ffa482c3a327492406a918d6491bf12842ec842309b9232e2de936c9177015409848b788f656f2455c3ad07f922664fe811b1339224e08d81191349223675b8f569113075c84b487986e60de45b3487581da4612437c5670aba277a434c3792e49219e5da8c1306da316a431c0eb10b7012c03a48538862474a421c0bd015e539a41bc5f91eed20860ee92768b3f17ec34486f70b3e18f2409c08d04ea2522406c6d50da257d2400c3e915391f864078f4a8b1f08443cb41b987de043209bd211037204dc2c7890f0fb3249441a88fb0ade02dc0568023002a23140f981e123e6020404181a91ebe04643fb458f826e1f643fb8365026e06e43ec87e111421fdc49280810106214440081a906ce044c40e88c503c249b44cf858e900302dc05681b903e51f861b087f68fb304dc4af8137037224940ec80b7015a06040f6808501061f6481087e106ba228413a836310391f860c08023002a020c4288129022e3cf23ecc92503b202dc056818103da1f642bf80bb004600542c1815f11420d744288129022e171c7b047d98302021c0408023002a020c815815f1da222841ae81288fa3168c2ed474f817602dc04380832ea504de09b80bb004e48e22c2c29505263da20dcc1370176009c91c81370176009c0dc858503721d3c344866f2766239c4af89750dd21f448f3890e8fa3021c041859b0b421c42332c2f30d71167e05d80270d12161635b84f5081d06e63a78137017602dc0138023081e04f40dc432f82be413a0dcc95f12d206e44ba86730b3d06e646288830de225a405c80ad010e1bdc7a8890f0a1e06e4390863b065e0db4450835f103a0be416f886f1fd10cbe4b488c5017202b404380850106))) (q (ReplayFast.packedGroup 6 0x3b4625e909e9bf706846fd41c980f25c420bfc1c902fd124607384909d971294b4c4ec78dea18fa6d6c06d1b593ade06893a09d67005cb984eaba94a5a6a752c1472e7927962e189e486770eac19d4ea3a47e4d2424b4941928209b26dec5931b793a8602992709cbf04a409680551021395615986849b53014c01793e5047a0f84abc47b789621eda109c0d104252fd66d48bf50856108c20e8e569b5336a472a8437085e397a72ad1bb087a39526d4cda923792d4e27583e50925275e0ec81e113ad1b0637e86c128dd15962b28b5296ab0e348b34b3786da2d22577d53325092b3e08c8f5e8acb1c145778565166e1bcc5aa9413159d2d4e9088b529d3717049b64e9989f23a5e22b933508a93a4e1bf92cc9d2307842b785dc96a304647c74565a4222d4c2b285a116a21bcc5678b55295e2bba5a8d2110e0a2d4a5a4c305284d2d0607f8a41821614d2422d4891eb614d2326c3732c1517ee37a85fb27da4e448fc456595de21145aa856516a24e24748864d16a61c1437a8acf29be2d22326cb510c9a194c5a092a32a062902748c84516aa3a4496a8b529d234c945878845169215945a88b551d1f19dc3564e8d90225cb49d44b0f898a179a580c50b0e01211657785e7098a159453a884495b712dc6c24a75a5b217a2423c5692d8121165a8955d0e4a381c5a9866f0c9a1ab22b2c84714ea2114423947716923a3c58086510bce44742b29660908f2114423836106be3a445a98adb1682409c2f48705279e38440f586d3273607040e2835a95b73a4c5878e8f1d1a2c02423cadb15de2d541b988471d1e2c042b38b4916aa1b9c7478b01080e2b3c74ac1392225211e7478b01264a2d4c2be88469d272114aef405180a24a62748c8472db63a3e27a88450bcd211e9db8b54908b211474895ff16a5211642284f516023a442b28b52908b211c4228e8e9d233a44a3c8b54813302642334e91a64a1c3474a8b01269a3a445a093cf0e163a4c2748e9704ba1ae274bd3251692101cb9c8aef0ace57248cd4e9589ea3a4e35b84c325d13a4642288471d1a2c3c2778e8f9d0617b2746d32529fa2d223b3c0db0ecd3a2e08c947a9b5336a48e94e89a04e14042f34d939b2635e433f8d7e9b2719cc33b8d74901735f46c186711b0117d64058e3a844312dc6c9406183ee018414b803b00f21dc42fa87430e661cac98f97a504413a1e046829e9d0b0ab41af91d09d075e1c35f4c958ac615742b38c949c3f068c0f7427d80fa09f248fce1f123e3a8a740d66722c539fe07781f29cfb04e419c4e7b827237aa731c139200539768368fd10292382a726c2d3049d07ee0fd970a9c93075c93b4e398da20c9c3844e3582be0d22715c4d10d65335e1b58726993b5e7c30744ad80c612b23b3c7670f3932466488c9d078e335a714c71d09865ce26cec14902963672713c117023627323e8c55f0fa1388e37b85bd0d261c7a710c3e50c3d05de0bb817d039a165a70fc089123e3f2414b8fdc9c3b0edc2074e1b803200a40954e1585a64d6a708c0b326c53836014802d2bca349c1fe4e0995fa2bde57b83cd15f1226644c8119022e2c6a703c6f70e45381699687229c030db41bf8c48895312a49f34dff815a02dc0f84dfd84ea54f20bcc10102f137ee071804d014137e6184813e9bd7045c0ab4de1876e104a6efc6572a75358e2d285dc909b5cfc6b04735909a549439a86570ca2358a39ad5250e6a35ba6edc4cf0d6524162dd97288e6b181ca9296c4895b241425687349bb30bbcbc54bff97fe2c349d883db2b9d375e1f885389bab075c1cd4dd385e209a26e8c02b003604a2500ca010232046c4d04a019402045c58f49f79ba227dc08b8b149ba3046408d89969b932ae455084d11505371e043806905aa59924bec57512f9371604384bb27f135966b28f011dc60a4477c4d439462045c5ab4d2f8b5234ba698cd310b52350a6e0c1c12b0d36f60e696829b57560c6d58f2d02a637026d5c14d028e36aa6d4cbf5086639826d0c6470d5919365a4864d16a124eea5e893a9b3f047429743138d9217bc1f793bb062614e26cdc3e30a7536660e985cc9b2f12646c7c0e7013d361616b93fc9acb3594896829521a9359614b82932191330616586b505f1272e24693d5003658d245bc0dd26d121369f793f11982332a40bc48f28151eee01b843300150b9e15882e68f6f122c28047b18566128421286270f1e1eb496192b126a10cee1da853881b303cc06c42c78976164c23b4009858e093a003c0091cf60cec003884d1cfd090e19882428573059425492a48013002495d42a186be496c1ad424783661eea06cc2cb259100263db8d85001210643d882471d1d002674a80091d2603642518e9703a239ec0e3814b1cfd036606c8e8b039e074c6b24247818a02c440b40d980123a4c06c82a1048e0ae473d4817881e0ba600d80748573205c74a424785d23a0c0048e9301b20ae40d582bf048d21360a58e94857301ec73e81c9039a359206cc0d901ba272a150c6210f623a3c0048e930f6e36140038e7f116e111c74c8e8d1d2a176442687b11d1e12e40048e9305d23a0c03081ab01863a4448983a509b21eb43d487910e9a530c15c82b31d023a1474381ff05420a1a45bc7b11d1e031420a484d80fe363a3d8c7b11cf6074474b85411d29205e45b884d1d35) (q (ReplayFast.packedGroup 6 0x9a4117833e90930b641798967157a1aca421c9390be20194009806910865784134484392720194035805b11aa114c1df82110c2120ae6dc81471b4d00768a9806b00ca20ac22983e9003a23e41df88078aba494a00fc06b00d2019c7eb93df201900768a9882b00d6019422983e914422124032806b08a61c14367947907d25dd400e80af017e0be431088fd100e229a00ec55d00ca02bc05f806b08aa114c1f280c10a061c14367977507d20074460833d2dee1b4431094790d3e004c05e8067003e384c6d981d503d6210c2f283610b320a140478f2b10ee51644b048499182259c479833d109250bc43d4a21905601ac032845307d2454c46088c7110a02f405781f31072004c035806911f207842b7911e910b1c1419e88849057454c460805b2be20cf4415885f14424f3a888d1b92222189c8d051538dc2483a88fd073214e189c85c501186da4d2c9004e1380d20194a5f8e12a00b4d740d44ff78ce215927f7d19d20092af632986471299201ea0e8806918f01ac03296c2914f030405f806b00ce1c3433b869f114d2306908870b110202bc03380651276230403581391fe63fdc2a08ff91dda1152460c70b117b57c402d885f116715a490448a79fde454c2a291588fe701ac034911e80271fcc41c8013118e51e480847f3914e1fcc55e88bc91630fa491348a98ce21ab23f9c013118e1fcca3c88c08fe748a44598013118e1bdc8b5806b00d2194ca5088b080271fcc00988a9276e2302890c0c1017e1a749e94fc58a96406a488d0190a96476a456d19d200522a6351870d018202fc0358069264a22cc34f867723ba448431391f08fe7004c351870d018202fc03580671152230499287f311661a7c2a08543115922a600988a700d601942ad88a925aa194c22983e911611fce0099325298222ca009c8bd26923f1448888c110721c3406080bd00261734a1b88a9024a15843f94911922220e27e2c8bd26723f129a4c8a7157b13d455e5339914e02f405781eb27853f1641c85a91f8a404255ec06515794cde40591b8a65b0c1417f8ac8a63f5c5495e955ca607075c7b152ef8e0a1b3c30d4ea18da24eaa081c1030a623a828c3d18722e6152c7fd52e58d4a1aac8ac52dd82be4e7a704cc330caa30124bfc97f1ad657f46bf4b19810655c2585ce0916320f1458551e9830a000a592d51723d22c92656cd5d195a343a96cc08d000d4b2622396c887570eac22380b5081d214e20f8852a587472c8ed841b23d54b0606f92c09d7701e403f8ebaa583037483d52b7893e11f426c92dd0125453e2a28543229d46768ce854b0a86466a8ced19d0a8a46ba95ac40d25ad4ab636d92a58a3a146c017529d97ca321c1b68c329f9b1b547e652758e42173a26ec4a50d521372938c5ed038e179a919c5312465499627a844ca4a31c8c2f482bf0bcd48a63709454a41730cc6438f571b0547ce27d86ba9c6f482c6ae85571a51367e6948d9f16ad38c67188e370d5239ba718c6a50d4e38c2402c8051c7547b625e84709f931474088425581be10c412a4ce7810a55023e3c07b0f8d334e6478cd30792339a066c0cd2a91272605880c50a0927064e08fc9139147a62d98b3ca3c316cc6a751d388f6199a8ddc273275146de2ae8569176546a628a851d025516162c28006a2ab47b43539154a2bf34ac2b78d60a293151487c51418e421b7c391513d80fa0ac43a8513781e614126c9c5690ac632ba405cd9310152a2e27783db8d7e125c0729126847708ec54583daa25f15042a19000a25b1b4c36b863ea24f125ca868492a24b0bfca235119a1ce4fb288bc5eb222702d406281eaa21b0d9c1b189a306be271c17f89db137a0db4a13510985e656027c4c3bf1f1143c6299853b21db146409450eb994a1b549dd4fcb9f96276a873c21125893a161798e850d7143961e48528a1b315bc39b4af995f2597458b50d782be0d2257cc5790ade2be2742c36704663a14ab450d5a6ea4ad43ba50c990d2301a863c08909311b0632b86c0a1830054bb050bf83c249b499b85dca16b057c965509f84660bcc30f86b91d0b2a2c35f84911d09420e3538398a09f0714702438f89660e3a502d4110fed08ee11d86169127224c502811716454136011812884774ec411d861e957b01ac22a88a6934f2af44d3811d16c527067e489c0a057089c118802e9f933f2481589dca073494445d502b86fe26a2814c41900dd3fa681381eb0bd13f9607181ea9fc35e3c08c811716413f761bc837315793f6ebab8ade9f9b04443004fcb83c2286a1a4c36d06913f261b9836d137d3eee1e284cd0ad614bc2f1818909113e3e08b87010d960c5a7b4cf6312323f1a7b0cf6120fa1a9c85a4f618d561a948414f5783ae5cd27aac3c91b3d3d3e629867f18a93d360ee97349e97354c6ac8b2b1ac13d1e0ee94169e87072c7024f419f0242140a18ff09e7f0a341564c69ae0e14e250bd55f0559275e4eb8c6903ae285a79ec05b29553cbe6ae955914613cb6b7783169e53559c6ac4f27a90a165a4c3c1832e6925964b289869e4b0dcca0f4f018a1e16cc2a64efb8dd21bc45f44adbae7e351215fc0f115b5090e15f824291bf037446f4ef988d65ea2776c1c726c93b8e25293029d6700a47594eab9d564a1a001c1b7000508860798220998303cc66047878e3a1e1a76dc03323d1) (ReplayFast.packedGroup 6 0x202270ec4b31c394ce60e980c8a62f04040be530988be59c2983c121005d380628785b328f91a5670083988d271a5434980c8901320249994dd380e6374a7b5c50b1ed54b5616f92dea567040409552ad91020302952c1d728b122ce45992a5195e1f0c6678c051d262e5a952c8b30f86333c6238c05172e0dfc375925187360754928527389de17b2459c8b322a54946b4985e8a1930c143fd4e018d4e1c4a5f5d0c916e643247008beaa19343241b68869173148de8018e510292424a91ad405051537ae0eb8dea85e351dc17892868f8751e43e152138b8e3812907c5152d55482622f850f02be162a8a0d2c5180902662de80988f871f0c8a09211188e075c1ae8b05022e0d7c53b9207933e064a8a0d211188e301459b8b969fa709d4b424cb9955a2c123e1d1532412450465c87c306ce3f4c2b48aad14ed1f0e1b38361240e1f0a904c3652281481e9039439286a2c12903d43514ed39ee0ec85631cf5467648f814d0f9545ae1df95b0a2b3437c5cb5153a4222e5a8a0d21113d144b644085349b0b361438f512186d6381a88fc51512aa5a9c2dc95f2a1e75db472f50ad8222375c01742f183a64ef41c542eb85d60bc4064507f81660b54b08502ba6ce1c927e7d1130d3500360068fcf0e45404e2df8e06a0175d2c94585bf0e453f3e9d4974a997332e47e794349ff7168c2ef4fd98b4651027e9c56916093f3e2b48cb89f9b48446654dbf9b7e41fa7e1c6f31b0a261279ec24b29353cde1358f3704cd218e135886304cd3cde07580749e57145c2994f0d861e3872741d08f1c8e05247fd4e13818a1a6a706c0e50149040e0468ed48027004c0814dc580265242673c01319cd2c660098b189b77004c9564dad80264a926d4c0131f99361600992509a4f004c8a04cd7802640aa11dc01304750afe00982be99a3004c7414ca1802636a25ffc01319a12ff60098dc4957b004c70646018026180253ac0132565102e009840a81b3004c06c4a2180263612506c013276120be009882e92d7004cbbe4967802655e24a1c01312851d76009875c8dbf004c36f496180262ffa4aec0132d95254e0098bfc929b004cb82494780265c6249ec0132bf124e600996a4926b004c879491180262832486c0131a4d23f6009931691f3004c9fd48f380264f82472c01327fd23660099384912f004c44b48d580264e32468c013260d231e00992349183004c9aa48bd80264c22453c013246d032600980c8910b004c909402f802600ba440c013240d21ee0eb819290ef2ab45b9487182723f1a436c1d7073d217e0ee968a909325dc29448438b725a9cb70859a907f045c969483984ea19a240dc66f19ad1fce22c929a8fd31bdc16042f58026328447092868133004c9d984ef0b7e0bd435d80990eb91f0e3e18c048f9b13bcaef85ed08ce038c94c9127003648f23e1d20916bd1e1e2ba87008cfb086c64e4643a80e331a2bdd12d0c8212fc70e44d388be516a237c91123dd0dde9df859686eb327cb5a8cb88583004c2dc8f5124a208be2dc871e83bf16e42f441a18dee381c38f836b0cde0d1c3648668819b07040ca81ea81830f7429940bf9bf60684094812d020a4a1205ec35902f502be2fc959081470b04066406b87460f4a034c4d32541019e3e58ee1029a247a032d4ff0e09016e2bf846e80431b6429c401f814606a200ec1e10bc1004e908806b00ce01a4010801d003e448437b86430daa51e432088c100b6004c057806511aa1f344ae845308aa5cb405f822f017a3bb43c38db3298e0cfc440832902723f3c8019013201a3f0c0fb837706ea129c0ef87c2817b02f4057806700ca405c06094c51ce108be00980bd015e16840608f37107103060098a750e4502fe03580670ac620e427588e5017e165c486902308be15042a1900a817f16842dc90231219008600e802112a608bc05f93b7129902fe00e801f128e01ac03288c100b600841178953017e030434f8013017a01a4033833d107e0e4c43890df06f21fa48d9910b2006466c728867d029236b4066909303423c32117c953002602fc05e806b00ce0e4c4388379225e49ba010d4792422253200fc01d00b6004c0358065003e5294a3c88d1129a115446384c5107207842bd85e2803f0074460805b00d6019400f802111b2254c2298455118e4f4c35a972d0fe5008601088c71179008600e805b017a02bc035806900ce20e40f980212be23cf4468857b0c823f0c853866f0a96538a010c839003a0304035806900ca008422a84ed045e190423886b50fe702f405781f31072007402d801303c2158c0358065298e37d485390ad20fe129ca64422fa4e6253200fc05b264a1fcc468401d9182016c1179479003a007c46c87f3918e221200fc0bf017a08bca3c801d0726230402d801300d601a40338885118e217c1bc81391fa640043139006803b08bca3c801d0026007c49e893529be21b200fc01f045e51e405f862101821a7c40d806900ce1fcc42185451fb218b480e484380d601a403380651cca0534940481b8026191c4b5945910f5007e1179479017e1884060869f00d601a403380651036007c94081551b9e189c6dd481b82960524709422f803a454c02d8013017e02bc033806511aa24e4117884303c220e446382f9103636fa117c06500d6230402d88d508aa131431080691092)))) (q (q (ReplayFast.packedGroup 6 0x15b432287c9035d39be8048dce9cb715cc2be8a029b4736e46d181891b0d10de2198e5b086e10bc7374e5b9cb610f48e34e6da14253bc72d4e599d4e367476a44339cb239b421884331ce539b6736843923d540566658c9309a232ba239c4732c824db248cc9191b9d402680a84332011472e37c840a9c3336045168c31216a34fa6c9c5671b2532fe65f93ae9c1f43fc0a68fd084f709ec70786231c3139668e591c3087e3962afec05507f909ee312827aab5734941e28cf6a3e300ac00d812aa2df02cc06181ec997f53ac65f41af8c8a06ba89fc4b50bd138c67188e788cc7478c8e78663227d3e568b795aa9c833e5472084231c793e562158f94a2af0fbc27e406183ee0184bcc5155a2aa47c48ab86a923d545d62a59174ab57391c8bf842722e534c6ad58d30abf31b5c1de55f582722ecaaf9d2bd2e2a1c8aaf8cc0f04ea2a22af6c9e9289e327aaecca0329aa3442ae7cd6103b228ca65fccbf1999572613a8a8eab7b133467c4d319abe16cc69855ab8b4634c2ad0cb011a49462e8ba91050c4e462aacfd59f1b011b1e1e4860d0d8e14a2a6ac4d52c094ebea6a8cc8a5132ffc35f525989ea4f0c93893ae9dff0fa477f40e781ce53ea895c4ef013217aa006c5190019039e0dc83ef225651740278dc5045a027c05a80e708ee49627f2d27309de565c9388fe4a4cb13d4b16926524e24a22acbc4ef08ce577aac3c5152b0e0eb42ce54d78f862c1a13bc27729ad261e792898725a505a67b288430b2e1b440b45291a522027c27885ec87870b543904069878601a21efc309060e18741ef83f3005d56465068618ab1f0fbc9e54e99816a3a62953c593039a4a9aac3c5152e5e546aa9fc3e32a7d560e108811329f555e60ec8a6caae3075c4ec4d1fa47a09ca66ac123023e283264dcd1f19aa53f464d48a989aa22a2ab3d27103d54ff69fe8b3caabf08dc7105559a6d21afaaa4c5af06b5550680c92bb0ef25b640e18fa91ce6053c85c401fa576253c3bc80b10386007a9edd52b27b554fe275853309260ee42f3552d83ae54b29ffc407227d28669dd81b927fe53ea4ecc9d903c228624e9c9d303ae580c6324f0188260ed429940998b72026226ec0df09b93bee3718efa957b1ba47804907804a2af20fec1fd120d284e06e8a12a82314c4a0840bd839602f2919c4ef09350ebe1d79232aa770b24915459f8b3e3aaa776c0f11dd93ace0158eb299771f0c65d54558bfa515275dc07b1d754d4e28b96ac81fb03f4b63424583ee0912002c42d00092af600c8abc8f13036c3c448b7836622da483c019120d284e25093528e6301fc39840af8dda02ba4e9c9d303c2284aa96c1e1133115862b0952caa5f006c04e805528b94e96125820ea7334e4423880c502664e929c4d1d10c814d5606293989baf1bdc6eb49118a622442972c4ef27664d5249cc6d90a32145c49c832c9aaf219cb7e837910f256345b1421380f2084a656c6fb1959307654f8d57178e357ca248c1c9baf18049c44329845208d4194912c8dfb1b64b5686fc8f0f14542dc96a71e861c8a37ec307260e375c4a346e5a8d21bf436186e5176a1e1c4df504fa09e1c8a22bc4eb07c621042268457249a1dbc24a4c258c0230928aad2e522a93096125826704d6083c162807305f1192661586491849529617e94a4aa530be44a0491b82724f02154c2a912352d065a0813eaa4b204442085152c2652741ec8470aa4700ac238455b8ac2156c58b55218202397aa86d2850a2e4caaa7ac3e92ad1180e09b86d10c062202a78c2fd16d9539e7f8814d1c75538e1f4861ea9b70f8c24d54c98c92255aa63c1d1039e1c8aa62ce3b210a053c7c049b782e616724abc957136d530e19f8940a643170c9d4416f861a0e240b7835a9a5f16cc6974a6589da0f8c549932092fb25f43248a64a97f0fac1ec8946a97b16ec5ff4cab8c8258742cb86d1195552e6029802ea9571684a57541d89da0f8c990884128394f4ea9593d2a017023480554a58a1a5132669c3c519a53c9e3678f26a9433764127549da72225528b7d71b1c8210b48b74d398b4634e2a21c1372885402e08c800682d3402c0b485b91c09526e0ae959699d70f146755491a8923092a44c0731d2d3c9e36a85b91e4e08baa40c0b505f1510ea2180c8a8df1e649a7871ea8ab0f7c30b544397fe50de27d86be9dff14cc77f85170a32508aa15cdad0b2d508e11c822b005d5076926844ca8230414b7b4eff9dfe186a9ffc5fd0bfe4c1a281c0b3018e140a656c57719594ff656c837315d14fee63393f983ae27529f8d60104e54fbe09b861f0c324f9e1fa8a0ca7cb390c7c2814f2115234e1f788d319494f8609b890d8c3e0f7c48653df89e6138c06453b7abaa4edc54553dba8ae011405280a708a25a5c00d8798a7a7515c0228456a77b57542778a7b15152a4e25c8a92a76f19bca4053b1896a1ada8f0c3d9129934b68f08d2ca74b546c25d9390a743006401481290a694e669e597272a354e4628a9518a71b5bdcb7f8456a713220436d53858162586a9c0c5150db548560af9214a6d3139c27c80c8a6cf146c28e84710f4e166a47ed36311f9230646086b6a60f049c98353658b9a07342ce4f53822e075c7a95363aed214d29aec13726b713bc9aad5df19a249ca9a8c0572bb14d2e1799328a69311649d448098a2a) (q (ReplayFast.packedGroup 6 0x24dc32b8873108e08dc1b283df247e15c2439d23f0835211e32b832b06ba0d8c42b87090f9324e429a4709a42202e405d89688dcb5cb491f89771129195e9f688570cad1966920918c8caf0d74720402180420cb22bec9390a7115c627889770afa4fcc69e43df916615c41fb83df11650be617c826e87bf0e341ef857d92ee46421efccbf07be33ac2be86590dc90f7e1e386570afa5e4c1ef470399da35bc5558c7705be376a1efc70317490dfe1ef837f06f22fb21efcb6106e62dd21eec70b06c60f7411b835d2422084445983df1812324432a86c1203e43621efc3dd04520f7ca0d8235065644b2360c61312fe11b69f58c9a87bf0f7411a823704520cac108835d071a0d8c1b284fd14720a2c1ef869710e611b41fb8a270f9232cc54c8a8909aa29f41e2918e88db0d741b2836307ba084411b832b045208d451c83df10e61b0486083fb2e0e2204236838d19891b0634b92110a723714368870712050f7e1b1835d051648441c6836510ae22cc49b8cad140a22046e28cdf07f65c1c0bb846d1e1d0f76360941b07ba0cb436b83df07ba0cb417d86c128361bf442386970da60d74908838d0e121c1c67847098e1224da423c35d24220d8c42b93ed1166302464889370caa3e2ca398f290d8d15c649b89650ae2377a1eec8470d2e48441ee86c106ba0e341b183651e2647c43bc81ef2bfa39ce7b4893a87bb211c360835d071a0d8c1b28a19024e07bc3bc83dd1ce617d21eec76f10ea01d47b48497016202d49c283dd0a6204cca584e7397d61de40f78e729ed31dbc43a849a908f215c9f6835d11660e346c98f6922c50be650f82f901e6126a360c70b06ba0e341b183650d820cb436c86d30612484491a8937108e4fb44598cad0a72515c66f971d02ee3c3a66fc989295a4d54aa64cad995a3022360c35d071a484449b884727da1b02423d21109fa1a5c40591ad202a47d46438d832bba2f92360c11306ba0e3445988472a16337c1fb86c1197e4642423c35d06ca049c0f78d930ef224ec03a80eb108d44e689c8c0aa32f13d422a83b7040659ba8c6c8750bd925d649b8c9b261a4a6c6c04847871a5c041c6918322c624dc4b28653108e2e024b4c69d120520161c68804920702141c6895f103a22844ba8969126e240a89ccc4d174a2a0ca708cf69afb35f46165107a37246842168e529afb2ac46ba8d7d28922f6a68bd4711ae9303e69295c918212a266078d1d1a2e240c54450d987923492804c6250c46441a789d36b126e202c78943bd8da21b3c1de4fbb8db257e2789d50b2365106e20d90d9231a10c48cc441ba33e106c8d54e838a5e519c2944c21984231bc1b68bca9aa302cc05a869e996f0b2c17c49f1998209b2429c6510cae345220ec85313e210748e38423237d32ce6598cb719762e3ca6f8c3e90a74b0c42991c3084a46f220ec42f083a4752678c735266d337e4b288670ae20f242974cbfa86650ec68d4c9ba422324649b8cde8ae324dc2b8886790ce323eb7e837306f22d8a5cfc3070011289e34b83f7144e32fc5cf8f13232e4a6c80f847f1922191c6474a279d0659ec2f98a271aa2326c7dd8cf0801309bc004826a99bf309c5e98d6b060a4022656c3f709fa47d48c791392b5650cca1d95f08d8313f41fb8cad2322469c3608ceb09aa337aa1dc3c5079233b2a19c3c70792336282bc81d04ea2282656d5af195a1964bc95009984e501c5554f8ba0122a3a66dd1f520291b0632b86c10d8e51a466d4f0f909a171482b8f8b1e1e061c519960b142111b69a9971d08da5532502cdff14095096ab385eca81b276c5808c58a75f4ebca0686e908025684516540d9a522c0451853af9a562c0451947b1a362452c88591a70f62466a997d4e722c547ae2b18d54998b17146625195991635849348a32a32707640eb8c6c9aaf24dc6ab90dd8aea24dc86e8702a2cb542c8b150dd92ca532449b46458b8a0e349088937109a459c8c990dd0c1619122e5c38d106a172a20dc41b23294366212841f231d42d609c8be49283030c6a48940a0133494a038c109fe31a5c9088937101645a27b4c9651bbe24da74ece6b13e53906908838d116624dc2b39162914b390444ad1a71ca2109c8cd45cba82a02ec05b81ef0b9617d4a199425112a50344524e8ba82a524a741c60f0caa32443084e739ad23a0a735cc0b19ba39246264cc5a2ce33148b2487397d625944ab8d6910e5395e059824e9c33031ca404d6992ae192c4b24d49818602c417c4d3d9ca210848cd4d39940630445478cd91a0a57d4046815f1d3934c62b18d5c9a33346455c4d2f8dd21004a6885a91ab133166628d309a5b2ad45168d251d1633da68cccf91a523a2c5184d0984be3a5a677d211109933a613a867f0cd13326a9c85988c8b19146b94cc5998a332432385a91a71332669785a31a79331666286471a5933166978d5495b728c46948d4121b23572426c84d0b462b6a65eca31186635749718d4098132ae46bf8c3317ca51246c14b9f997a3314ab98cc894fb30245cf8ce914fa51246774aa9a65e1ef2402c8051fe11f263e48aa895332f0c60c8d49153250ec6a747c98f922f42675cceb1a31337e68483c519bd1f266b894911ad119165118d37184e42d45e9456d9c322f8221dc5831cd510de7b4814f2e6d10ce21b8433088210d421d8e56835f) (ReplayFast.packedGroup 6 0x1f2a1ffca311a521cdc6a043df9a3634dc39b8a22876314d43689514849b10dc48c8db4846b4fdc88e86b6826b04342be412b849a0d8c1b283df02560c7c11a813509da4c9c35b82f708d904d638583b1049a04ac18f8235026a0d8c1b2856d09de0ffc3b7804b1156125a1ffc24d02560c7c11a856d09de0d741b183df076222cc1ff8135071a49cc02886e5092d15b61ae83df076204ac18f88b307fe240a1d8c70b076111b653d9126876304d4126812b063e08d41f8935307be0ec49d986f91272251c2e543b186ba0934095813506ca11b218fc2370c321b5c19642358e1604d41d8931d049a15b409583df06ca15c45138605045208d418f86f9232d15c61d88135263a09341ef836306ba15c491186b70cde25d22b8c36503de04d409583df1d16181411485708c0b2e7c19643b182560d741c6870b076214d48b381371271172e19686db045218122b6c13507be0934402856d07ee579411b80088adb1c2c09a824d07be15b48608805267a0024b838571863e472a2b6c237218a17d2236c8050b961f221d8c35d073b484449b413587be09341b1836507620e743858134873b13b4993849b05ee1dbc957809f0032002209ac39d049a0ec4913812b07be0d8c1b2835d0ada2a241c6846d22b6459c2b8890103de3d048b1915f026a253c9478f450c4a0ccc4de456d94722fdc052446d90ce437449b439d8e160e721d8d2270e160ec220dd3f304be50da1d8c39d07be09341ae838d11660ec41ff846d09de5dac2c6841a88db22cc1ff838d16aa456c65f88530ca2334a1ffcd6910ce25941e4856c87630e346ab9164873b04ac1ae838d06ca15f49088083010202b405b89370fee07ac7a2412b87be0d741c68365065611b41ce870b0256538c5869211001224dc513916482570d94236805506c60934195839d17ee027c38583df06ba0e341d891f11c3604ac1ff800926324c9c2238a2704b25d3c6ab9163123a1914788913a87630d94236824d073a1c2c1ef835d071a2a244b783b12446111c35f825922ce19160f78e812ece4fec84243b187be11b43858531065609ac00486f925050e76385836508da09341ef832b00aa17d4423839d0cb209341ef832b08da01542fa839d06420d8c1b2835d07624d741fdd33d00110ec64598055077e0e342b683b1005a4cf427792912f5a22921d8c12100aa1be41d883fb276600ba2facb0d17ee01d4004439d88da0d94423846d00aa0f7c126839d244601d417b90d2873b11b4298835d1166015419583df049a0e341b1836517ee00241378863013e00b499e82d925065eb436e87bd0442122c9c89211126e441c4b487152b3e5bcc33f93f9073915b64ab946112c911b612683650ada2a24195824d08da011c5fb807488db0cac1b2846d1c360f7c004456d88da0d742b6457192fa50d22b6c70b140911b6195824d0c3e0f7c1b2835d024e11b4544865711662fdc03a8009005a104c0d7446d8656187c1b2835d0e1629f21efc24d0e120f7c1b28a8887bf15c442b836306ba15b41df921107be084411b8c9108da3564692856f1d050f7e1b2835d071a0f7c9088857126e07bc2fa832c87bf15b442b85710e1209341b1836506ba0cac02a91f102c22fdc1ff84ed224e28f4908845907bd15b61b281ef10ae15c4384824d06ba0e341b192270ada484449b8c911e82253c322832d042208d442684ed264e4abc24d484da422029c89c8f45145a503c501464586ca07bc1ae838d10ae15b490889370beb37e47a0456d8ae2215c12692270e120d8c1b2835d065617d43b7807102565a8c08291f10ada19122fad211126e07bc1c687790be915c63848857049a0d741b29211126e2a242b883d907c646543748715109a4e644aa4a89a4b24ca22b8c85706ba484449b838d06ca15c41ae870927a2215c1b2832b14fb20443224a05a42224dc48148058096488c98280748e130d7442b81611c8115c6502857c881b070c422424d86ba0e34385824d1fe10f765138008849b0d941ee840d0ae2289c385836306ba4844126832b100909363859211126e1c241c6826b04de09346a4922b110a17acb8a85f4944f01cc91194248ae31c2c2b8497fa82a1f22481c38d22c915c61ae836306ca484449b91951a5e30745f28e9318651036385840c8adb5db4b009518881b15c41ae838d06c6484438489370ada15f4206890304be25fa481c35d0ada4844402c937071a201495d81c3298910362b6835d06c61c241ee832d0da61b5c184890300e2251c20692b51ee23eea481d211126e0e34135826f049a3524915813d0be915b61ae9211126e0d8c38483dd06ca0c841958903144e01c409589690dd21c542d093af2eda5b8c8db96dd2c5e15b2513d211126e0e34135826f049a35249158f5b0be925fe8b195932dc63e048ad91450a4e0b7c2b48d2892eb484449b8d7d251e25a69088abb2422360461b8c8b29c22fa2481c1270242309444ac12712cd0e3e1c7841490e74d3488e91170829211e8f895fc87bb1c2c1ee46579c7214ca1eec3dd0ae30d741c68ff087bb0d7442b83dd02c222ca1eed21110ae0d8c1b2835d0cae084411b8235108e15c41ee83bf07fa3be4236856c87bb0d741b2836310ae195c1088237108e15c411a83dd0d83365c2494571a42232fc3608c9a87bf19bc4ba43dd86ba0e341ee88572422))) (q (ReplayFast.packedGroup 6 0x8dc0858da3865a1b6429a4d97816202d4909461390a6101c9fc43df87be157468d457da4222464309860f077e17c44a8857c99230e6c648929c95b71c9c56d4d538c96354a470d41511c1362e5478cd9011a280a470c8e10fee22847d788829afb5c547024d75940628445118e5b0a1a4392085c365021534b6352866699bf2ecc59b8c1098d32ecc6928a8f29c23042607d0e918b12a5630893eb0be235d2309c9191b8a184a520d4a92969042e1b1810a8787093c72683c282170c9c0854989911a31324b0c1ef12c229bc4ed8b8310a6023454a4961983a1b9448f808d1db23b343058ec4923f247c52d48cb9d3a3074372947a867b0f1c19e8a2d145217cc455c64b0c190cf60eb808d1d3e362c0a68ed482170d74908833d1156365c2e5810b06521f24a8581ef0ca325844468c1d0dca3b547af808d0ca11f260ef85b922264d9c42185972a461e9a194c17d0652280a0bec96103ae05f46968d0519b24824608432982fa27cc511855d2c4505f608c800718420234735410b8216290409f410ba4220cf408587c91b2e05f4130895503de1f543728c1d1b6624c46d38ea51b4505f64aa853b24220cf43ea8c1d0dca07bc2e5898902fa0ca409b8535297e1b4466983eb0a6a1b4436a8881001a083c3f0825b12623692446cc0b166e2e92194c24d1db23f1c857844b2e1211f4859417d9b2620146d9410b91561f240be9715027e042cb168c6882fb172c45587c919be484419e87d502fa098442483290a75212674c88a48653430419447d593b631345fd8c63241232120bec8ab0f92172c19e92111b2e376454482890f8608d442488cb02fa28a43258a2282fb2a243e181d702fa14e43688bed0faa107c446417d9a325c1c0be87d5085a3692465cd97049a098c6b28a83156253f45554849a9fe2122455c327046e1f2430c85cb0d9e57cc6cb833d24220d74a1f86190bfe3764143861f12c2232ca8581ef0dca3d7c76a906920f2303c14a88aa919737643678f271196212468c824d2636510a68cca271009212682785bf1f2e07ac0568cd08f930c9c908833d1b2e1f2442489611a3235a40eb835d192135a64c68a2d14525abc5114d199462075c68c4d3986da298a424c33d24221f246cb835d12c2326c2e58d7d1ad204dc3e48d971091258653789db189a402c62c48498b9608dc30f83bf24220cf41ae831d0c321b543678f2717da34e4088850b12c221226b4c7c9067a48446b4950b03de37b648190b89ad31f246cb85cb067a35a46bed715257a4aec39280c31c2535a69088d69216a28c469481191e7135a62e5823706ba484430c86cf1e4e2fb432b8d7c8f930c9c3e44d2f8b7a384447c92411a5d326e3938c9a9aaf044c98b8c091ad2377c3238d5718fd377e5118c771a6e39246134d699afa355e6488d1783ae30764de8b37138d1f262e58d57183a0d743e48cdfa79616e4a928cde8f930cf42e58d57183a0c741ae83251ad248443e48d169ad304dc39a85350a760fac36886d51102289c6c28cd3041e16fc2de8249110a3a5a68bcd7f19f228c46a0920918651f262e58d5706ba484419e8d690f92195c68b8ddb8da22e8260ecd5712aa30726e2ccad198b24643238c2d197b31fc59b8bda983b0cf49088d97183a33141ae8cbc998b0cf4908835d198a191c3938c7e998b331463b4c1d83de307467c8ab914623cbc0468ed89b2f28e4706876f014a029c13480b30032093a6beca6f13b631346318bfb02be023476046578cae32441b58397285935a619e921118ee0d746624d57846e50fa69ecc85189a31b4a478c629a2f56c468b4d2fa2265ddc08993791a5e210c6104d2f9c220a240334ceba272446ca7e85f31ae91f266438c770f9231fa66fccdf2751334e90d92970e41331669b8a23184e435c5e94bf7827e2fda48cc91918ed326e64d8c329847308c53746579e76195c1cd4c1d983a32ce5c18c6324be31b260ecc1d14b62a5c92f8aa0995b30cc6438c9b966e2f92393c6e519210a16142925d24c2030c06392750e4d30265188c331812321a1ffd6dd07fd32461cd950314c60db452d4c258fee22844628e49121d308e4ed8c4d10a651ea610ca6f14c626347248a96983b1b94a814c099c9235025fbd50b1b652fce182944697db05ec0e58b9f839a1c8a5bac5c32e51124ea2e804d1b1e027c24980b52bad2d862c28f6696ab3a240628fe896932ffcac04a99824e4ab49834a7d804e021c056810d224e13b41fe4a05998209ba1c8d5e70722166217ccf6905f1260eb5c94249267078449946318be218c24bec6772c5125d62dc81df0582409c70891130da22c64b534649984619224b7c515024a54624b4c1d7031924ce0eb89828dcb07840eb8a1a8b9704ac1ae85cb067a0e722e5c3650dca04ac19e92110b9637544de45cb82560cf41ae92111692172a372c36302560cf4908835d0dca322a43ccc2110f224ca48fcb3714c524665e98b37184d240e8c98fca92035c5c8f948ab82322632452c4f5284916362c6934d2751214e8c989da909b331c649845f194d1f2664296af14dd1cde1b9837916d91c2610293888dcb48446428b8314de51245fd465783ae2632328c119151d1916046829a8c0b18140aa814b1b8518166f6814d1f79172e4e38dd517f515c61f38bf28adb15a4b6e446d885a466a21bc91f028a) (q (ReplayFast.packedGroup 6 0x861ae802080b34f7c35f402186ca172c1b1802101720444908823705821c9c0b8950b05f23be43ec80591c360cac0bd828b1dc20bdc1848a3d09da1d742b885c3256646a42cc43098f86211c2098f69035d016690882c105f21f6405c811100420c249938a3d09da01643478d088613008417c8ef9058205c4908811108350be61608171022202e411b802124221f9c9938a3d09da0bdc3478571013e520a0b8c111017208dc0108a650f860be40b8896f0b1a204424588050f7905c617c8779058202e40108a65022208dc3e19211123207bc0b88309077e39ca184d46306410be616081ef022248446d1853504521b4449c83c311c10b0605c802112ea1f3211bc021046e557c90285f481730d8c05c426594e62a3c3638aaa821728c4619929d17ca38d46a0405980423be419686d90612251cb8e807107ce016425c848d089d02e6908870301720c9c088802104ca0844114810b1df220d498389548217484448c8cad198a183c2be85f1022631fc9fc810a84cb008490880b9064e32b466281111b4609944b784b9108207bc3e18d9307be184c8ed4265822202e46d19211064e32b46628727196648440899629064219c46b48c311a7e20846ac40b9a42202e4381417b8ede287c02682651cae027a05cc11100420be4114953f02f602e477c85b90a2a4c1c9d497a70a72122c160868a82f70be4114802102220c7c05c832b12721bf40bd40b9815a02e49f99528863f02c49f9894082f74d4c95d817b21590be619381110042484418f81132a7e0be441a8c2485f30c7c3e181271e6e008417c96c90cb22a644a0826f0f7a092445e8fe885f33da417c824900110c9e01082371432557c088921107fe0c9c77c841b8826106a393c91f14dd106e0f789772bda422c3099170864f484419343ff8042557c11b8a1912ee0444908838f22e2195c20d43df9b2642e2088c363064a04421eecc9b07fd0c9e56d89db17f6214c63183dd24ed044608883df00424844393950b03de1f2440787c30fce3be42098327109231fc42995569093542c66f86e5159e3072407d327147a13b4131868f1d2d1f9e0f7950b12321f0c0b88cdf0dca30741e48119213a211c7af47c9aa16326ca0647278e0625d47f247038cae0f7460746579a2e3242328c80504d113862bc94d487bf00841ef8a65064e14ec29a895507e21b44af987cd03de364c6cb80751b650f7e010921107be366c4208113181254fc39383ff87fe158c63643ff8e4e214c63695c518c50f7e08892110e6a0f7c88f81ef1b2637b21efc1110f8648440b88c9b242204443e181710e6a0ffc6048c2105be0c9c01085351efe0e3c36883de87ff2d0490881110f8605c439a81130a6a0e3c368865707fd05c62b3817087ff42d4a538d7887bf098c6a487bd1fd213842788cc126ee49d2160ce110d3640aa0b8cb8318fe318c3778139080e4a52088c7e70042557c90883df0c32489c9028dd90d9e17fc40295f30ffe044416087d91d3656445ff832702e23f22088d2112abe28644bb92050c321b3caf99227100a37642ff87ff07fe1b546128bed2b220c9c08843ff8c321b3c36a811307f656440888bed1d3605c45ff43df8042557c50c897724220f7caf683ff195a589caec43ff8042484450c83df195a1c9c1ee43df8042557c50c897724220c9c4ba83ff184a0f7a20dcc7f080e311a1ffc3df07f7020c04080ad016e1fdc0f5880e87bf186448686d50d9e57cc5f6811087bb276c08c8c58875f5b7c74b412ba6b21a6a010c36506ba0082085cc2d145249dc69d40218216008409543759306179a19eccbf06e90ca64ef8d72864330b45148d3b21ae2f6a11acc771ad6309c5e994e1155505f625e871e820707742d19310804359d411a817d0042542c908836303de044cbbb8c23123e307444686e50205008611a80210a2a4e640908127272200b44a98532846b59d41b18021242205f40f789552a1619443b780a7002e2fda0bec7c9004305f4010810b245e484408983631a7a232c610417d804205f4b3a92110faa542c60e8b0119bd05f60858021245e042c1b181ef24221f5448f8c1d0dca22340468da314723b22010c10b245e4844010823502fa044c1b183df0faa3a74b158c6882fb484411a802107be0d8c3ea8c6902fa0ffc190897707ee1f0cb5a8b511ae90c869ed832882fb1f546348d6902fa075c08c965880430084089823507ba0a143e19211021648bc6ef8e9d078e0c841088a948643008419092110042044c11a810b245e0f741b1828518421f54bbb81270836378432c922f02263a746ef8c250ef20a143e1833d07f6384482783af0b7e23545fa441b850a1b441fd8875248201d42f582f70e3247ca1fdc28507f614ca010c3dd00420a16424807311490086010823507ba14ec085841b2e0e04fc6d5402182160cb401086d3060e0a121eec363046a042c917921107ba48bcbbb8d5687bb08d4908810b07ba14ec4bf8a271b550f763e1873519d61c0a18fc32d00421b4c18383dd050b0f0c431423586c608d4085831f022648449b587d518d2142c29683bf244d08d611b936b021648441b188b1063e186430f90c529c64e9c5868d19046a0484ba493ef050a283446b87bd12be25445028663880e198a458c10b1b4a1de4908936b116208dc32c8b551276044c6128d2e9b4b) (ReplayFast.packedGroup 6 0x2b2ca6f8b42886f10dc2c28b6081530064bb1400b84ae1064005907104ba419c0fb806f015242cc65987530eee1ed465fd2110cb932ce31084c100da3a5a658c6a509b532b69088be4995715fc2e24c91a2f611f47834c4596063f323aac1db0ea92e563758334960751e46668b9500422c0c09c93c118892c4e2b790be94f71504a65447583460da2047d5c308ea28bc04786be8ac3451c8b191311e0a422c8f4905086ff0dfc589408fab86023c648856129ee32b453d825108e212f46554a7b992228bc53d86b694733e5451c4cad945e1864a4286b68ac332c430c95c3010e581c65641118ac20442658d5c30daa58042cc45cb8b962912656c5990a3a508a3f3c93506b5023e51780870d7e1adc53f84bd290a185c30c808f00ae32b42c987e70bd532b6a5e8599045636b2397d10b1ca2466c8d791b10e5e452a64dd1150a863f52648d5c308e2580425e87248ea3018c03f84a70ea127564ea93f903b2319a4ecc9d903b255c463540d78de65c5406b955c98d30d841444c2580ae0fa46044c239c8a160c6ee4c2180420cfa60ec14b029a37da051d0f51c76457478180a322d11d263a493730d6d303e1b0974c95332a6420f84391be130260ff802104792fde9698b6e97c719cc65a87170b063c92580c21b16012f6e356928d0ccd2d56786840e96a3086c9f54b0180422b4a0e7c4eb29b5035e0e78d7c800b035c159800495b7453c7f685411fcd24c66d9893115b63a940a88db895b724c4ba18da6876f0edca3746058c0a48da567d12f1fdd2a962198e1d035d2a6e7bd8e25028a3f8a54cd099085a37ba54ac06712952a4e3258d64905f1ad44174a73a48a5c4a29bd5330a6d21be059935e905736ccb72893110de075c4154a659eba37cc0a28fc085d3105420980b505d10cee19d84129473311c4f48f531609289e25b869e92a3280444986771131009e05d8027082e04dc042895111ae28649ff46638176009c20b8137010e02144af89510cc6235a50cd05712bd28167b090b321761aa484049f787d20f7430b412b825626124f1c6d52af622024efccd7055908d66b5823528b50ed69a684b908260ed42cb409b89d62d4c1f29455276a026c94c868b247a17aa1f2d5cd09d62d4c1f28a92931319fc3884983961a4814a2a802e92ff04a44aa497b8bf219a24bac04f192d25be2af95988a1b1434a8285db0b0e0efc94648a98c9e22a214ac2952251259e9f383dc92c313bca414947951e04744c649418bc6176c2d496d08b0b001c2c282971ef10cee6e8833a927b045c4c649398436298a48fc15f283d24666e893529223048c1f58538921b0f2458448e18c9651ca465c4f527863344b1640c1818225341f881230a7522f65ab8647169922c60278d8e912b086c54d488da47e3a8c24c4863967615bc590485799b63574ade8cca90a7145466448499aa632ba423d5a50ac9210e1e483c71895208606180c50d41203e8f08966900b4a148768d9a8fcf03bc58c409b813655f20becbfd02f91f668cf862d221d1f5628485348f9345f45f1479f8f3e4bd23c3c175005d1c9e17f94f08e07023422f8f1e8dfb14d49b18fb70a65030628b80c08d8f3a8438246598de23a5207ec0212ee5017e02f80fc8caf0b2c83f461380424cca256c41f0959091e06e8246817f013405f4601830227da2fad0f312a9172e4d2808d1625163640892648afb0c3c552457b80364caa2b8ce0d2a56434c052456992a650aa22bc3dd0c35113e06992b6883744fc2f643ffa13e0da21fdc1752b0d0f7e285931487bb1b5466a8538865b0fd4017432ba93a255440883ad27310036368800c864f32c42678ce486472fac203895686430734064431f8ac6278a18ec0b12c850c265fa84510f850c1e5068dba85f3302c22f8c16817324f405c88d90bd90bc62b494b685831a2445a42a9818a11c211bc4b7096a1c9211acced1a6e117c6b5420184023e72114c27502f7501ca25866882e3013c1544161875e179a09ac6f10dda2f6a073d58f01cd049e07984fe8243486466841119436155c501410b9a220f34671402186ba008442b85cb06ca0d8c0108111021648443ec8eab2422042c3e4836506c604444aa81110a2a008437b9235242220d4160810b12320484093877912de08a41838323128e254c77c89892eee2582088c5cb021600841788365242208dc085c3650042172c1b1921102f61c0c01085cb0dee57cc0b8816106c6115c459878717da4844669817b022208d4085865505f20efc09a81131842195c4ed8b8317f6318c642815f1f6108a601086010dee375c36d82291e7905c61b1817085f351c46428c31166e45f20b8c365242200842e5817b02e10b060b0802082230d9418e80210b960bd490881110b96008416082f91df20c241b187c8861314544aa883512f64c1a17cd21102220d8c6568c9b189a31b4429968c85834844088823786c60f7465641118b9600840bd8325022105ee37b9477250e1a242df8e15071615ec27a936e822300842e587e924220d8c38185cb00421bdc5f6817b06c6334c08895f32422115c4598237058214ec29988950daa4e92160c02107e20b040908910858314d46d493a5110108de2b383fb184905ee90880210b960d8c0b8ce230dee05c42dc88431e86381a0b8c6570fa904469f68021a7b2008205cc93d092d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11f425484650a9640d42bf8fd106b205fa04acacf21fa032c059848f26ea42f40ff939b23a20a3c1ac844f0129123e23c848121ee0eb48f643b380da07540588ab0837b44140de90ef01de41b40758e0b0162152c5548fd0837b01e40318acf21fa128c21780cb056e13743d4874d0f8e06f45f140e38d56440a05ec0e501c209b2000cacf21fa44042518001017a43ec1d980e31dca03840728e0b21de0adc03791050f5a47b439e848f0f05038e8808acf21fa128c45b874b0f5e01bc87780ef01d641b40718e0a916f440400080bd21f60ecc05688b71c1603ac07490ef20da0adc158910521c647b423c924d26ea00e485e8f732eda07fca5c48b7959e43f425188b721de03bc83680e381c6053c7b948b7885e01bc3d6878f8e7a3b6a227c1852069038e03680b101c502f656790fd094602c422787ad0f561cf43d08743017a43bc07280ef01d63b94836847d0072266a071cf5b1cb902f62178acf21fa0ad415890f521c6038c77280bd21ee3b6c1d58e0a817b543c9a3857f0b06060405e903481c703840718e0b20da053c72e92c71ee51e0e3dd90f6889f10bc56790fd0196136423e8ee501ca113c8774001959e43f488084a3085e000477280e101ca038c877844f1c16017456790fd0946032c3d487c71cba253c81a406f885e2b3c22790fc800344040008fd10a8643fa000cacf21fa4404251842f019602d405980ad000241b407487831c1643bc019806f0e7e1ebc227c78f220501ce7058033159e43f4251842f2f29000603c8acf21fa4404251842f016630b445b805d0002382c07590ef00e643ec227828f052e0a4c85e939b21c501ce02e8e0b00e648fa616c42f159e43f406587a909b2120423e90f721f648fc87f844702aa382a217cacf21fa02d420c90ff085e108c87b933f21f12f8e81a894f1fa12d360c08185206a040475e4b03a73a438a567c0ed01e609b24cdc99b1cb92ac672e8aa9829e266e7ad8f7280b32ffc02c446788ce445ca41489986ce0084951909f046656e4bba86cf0e0a0d9c875812d0c3e25dc4cd88991f51266e1df921110f644344cd864f1b3d28a61b98be2913328047f092291131266e1af910d160a327cae98c04915b48446428be106da30c243dccbd185a0d7c63f8ab115520b7c6bc82d900422d344568a29133621ecac093f9240d21ee5588021169a31fc4cd88ad145233cc046887a933722b44cd4aa998fe22b44368a28915b32f44564a9586d61c8c39085a10cde177c1cb86b093df158ca20499b822e28a2456c36118592216abb86688f6f122c91087b7267a0fdcb83948d12a9214e8c491751ff91dde9088fe08ea72aa421946958dde1b9c5f4458584ba1c2a2bdc9bd023a2eca22bd5a7160d104e56788ac85d32ffc993428580421592124c5932b69028625a933880cf04e420c806705d25b24209911d005604fc7374067a01e05043bc96d921523e640a78e64803f1ddc00f8067014200841428249159a2bb45a586eb06f21a52124c021050a08fc124437f95d6191c57843339596191c56842498b0a191c5688af1163e495c1bc839b0d965a8419940a184a64f3c3bb8021003e1d4c5798b4d16b62d5ca6f8ad280cf008400f89ef0ea6094c124806706c200848ff870500ca1b443699363025200a40808e4d06b5019e00f89ef0eee1d4c12b825b04a60084033837f0d8e47fc22b870500ca05845a086d109ee13ac9b180a102520ab401488531c22093a22bc28508ae2b3457693f928b1115e22b8ad115e22764a2c44578c8e2594ab9437f80420926a718cb280cf007c4f781370ea6094c010806719660fa422b406793de096c03383e32a19019e12d813713de008400f86c70eee0a141c680670e0a01940b084e516821b44091880f0492221444b89050bd218142d0895706fe1594a6090231659019e1b3877704ae096c1298066850b2d3c5ac8647168d019e8ff87050da214d43bc8e1f034e214a00fc9ef0eee095c12d82530042308499391ff050a0d9c2bd870516061b449b184f527aa007c1b08067148a252c9668a3a90a70e3454a86048d7b0e3457a8fdb0c0915ee12b89ef04b64c9c2bd87770d72139c16a86a08af71af416a8915049e07f422842858042308414289ef04ae4c9c12d82530e0a1b3c30c8852814312442bd80a090a72c0c27a81ef025a214c9958d911261214e27a81ef025a4c7409f8930850b30844f782570eee096c12980210e0a0a1436886d30dba2c0c2738cc12966114c1f5853523fe492c09480290202093c72680c306b6214c2b28b251336332657a8ad5198b2cdc56f499b855a1c44033899a9983172420b8dd10a6d2c0e35e891508a927be3bb875304ae096c129802113de2bcc5828b5b2a624bcc5ab81070c32268c36b85ff19822c0c9f09581167655447a681dd15ba358c59781751c9a0a82581c61f077e00844d18b11213e515c5814cc18c3e0efc01089a3218a43ac588909f014e2c0e521925b0f96023421f848893df1ddc12b8021198a2bf45818cc1159a2d3c57689ef0d7133060108cc90c962d1c5758acb06f23302664c02129ae2b8457f8ac106f20084660d4090ac92bf66608aff0c8e2bf2660c6550c9e2cfa581cb4319822c0a662c253279d330632a864b169532ce45e8b4496c32c84bd092528eef51e4610475380421bec19f458595d6) (ReplayFast.packedGroup 6 0x6e41668283041a082c234808503da0ee40de81310b762d220dec5c327be1adc38c86da82630d7c0dc81ed07721684166846904e204c435b92e90cde501490886dd0dea1c446c096851ae504c61af8361037211ac0f683b90b420b3414180290032496c234808509da123424593df11a20d74a0286dd037a1bd4acd92110cde25fc01480190262542c38887e1146506f61668283041a082c0148019010a4c3c0de86b883db0d7413941bd877223e40e8835d0db604a49e581bd0df107962ed89e0837b1c2c131882a83730d7c1a883570b3a145428d81b9092e126427784ed09c60ff400c81bc83730d7c1b0835706a206e404f9127003213bc27181bdacda1674368859b0e4216bc06185cc8373039427986be835b542c7c2419b80422b420bfcaa707de06e41ee41799f324fdc7d641638232045c5624151809a04040cd812882972a5479d41458daa185429c413b805a006c11e412fadaa32ca070cc4f025e27e40708021162e07bc0968117260504be0718367150d0386070812f28f2344a097cc4f025e0de45d4412f97521f7c0718a870cde19948418d0e81c7038c62741058bf233a2071cba901c630341b6839901c6303416c82df1a1e1ae4337810505ea343468585f91071038e07080e31a1e51e4082cd1317520de437587c52cb61c4a071c2df073e0d840eb89f881c3484468840bf912e02f62dc822f05ae1c8a055cd651039024643d893701210256370869481270004a6c918a81235d9c8b340758bca5c4a039c79d0f121e02037d3650b8901ae2bf8476807b15fc91040338d7e097c30c400f86ba04b2001c55b10c50006037906d0002003c7054001800643f4037906d007a179488090ff00d643fc00190fd00de41b4000887500ea3dcc00b8147006501ae224854121f100f600190fd244600f47b98875089243e403590ff0e16542a035c06f20da43fc00190fd10223e5c2a09100808304b409481050a6500f6037906d21fe051c7e88001038607ca001c00300de41b401e9495004243fc05f8f73028e010201ec00300de41b40358f73257200f2035c06f20da382c0a2804182823f4201ece0f1c15000e0208fd1000643dc037906d21fe383c0a38e0b1ee600f4920404180de0504836403d888e4522007d0ff1c1e054c94f8f728007000c218910280073b94240803d077e1314001800f008201ac04390fb092a0e941e980210a42008c00a8833025e046c7b9406b85b2382c02e8481007a034c037906d00e61eec998873b0e7e1cf42e887430f5e4d1c3df84db03020a3c35192ff2a7606ac87a868312e60a62020c0031c163b943c9806a801f000c70590ef1dca1e3c24087450f5a1efc9ba8ee3051e0a4c85e8b032209000e7728481007a000c00a8049008e42f47b991030c16010487793752a0e1d140078dcc8083120401e806f20da01cc020879107ae149c87f40418902034c037906d0e8a1eb49a384d90302061c2e88dc1206900ce09d8fd080073b94240803d01a6440c001825f217a182c02091050d4a00cc3d687910f660f5c32f857521fd0106037906d220604dc0008075000601cc772825f217a010481a860b004201b4240803d098a1b7c88080910ed61e44a8883d7001e0e8c290822521f2046c7b986352719024624080d30e8a1eb49a384d9030e174c0ad4073894a128c88286df22010106881813700de41b400081c10082127425282eb17fe32dc882404180de41b40e091030c16120401e80d300e601049a385d10e8a4bfc3b58791032a54441eb8f73001e046c112407380de41b40e08021077e00040c081ed0ba243c426c955b0f5a3dcc3c8811907ad000e88180211dca12041df80d3098a43bc13386ab000640d403984db0f561d0c9a3818121e2556c35f8a011ee501ce250849f094643e487d83a12201000e35581370902034c037906d000201cc12a8ee309be136c87d91050ba212742518a21220243d45fe916f05a2060400190e280e7120401e80d30f5a1eac3c88743268e024c0c08187051e0a4c7b990e3025a3024290860707ad01be0378fd1029643fa037c7791ee6054487f406b8e7e3b6a020c4812d3a4d1a01cc139135100060008e0b21fe383c0a98f7301623d6a000d0ff000210bc56790fd019602c407080e91dca41b42ec803921ee12040208181031206147b99035169a05e487d857f093e1e7ca87404181c23b9456790fd007243dc24090ff01d241b42ec80eb21de10bc06593470e961ebc07184de807300e41d590f880730384772807901d241b407590ef21fe000456790fd0196010487b803908f211f487d83ad2ea209242bf9035030a06b4035816301ea03ec9738fd080d7128403185d90ec64aac3ac87af01561d9446f82db03c900e656790fd01d241b40708ee521fe02c450987ab0e8600e47b985451eb63f42020c0e920da0384772842f159e43f40658481007a284c3d687ab0f221d0c2a2806b008202447e885211ee606040fa4033894a32c2000c001159e43f488085d720da03a4077826c8003440400090f9017a3b94037906d01d200cc03990fa806703a47058033159e43f4251842f26622b3c87e80b508f212049dc90f680df01e40318acf21fa10bc03782470766382c07580e321dd01be0de8acf21fa128c1d98e0b01d643bc15a82b121ea438c03787ab0f421d0c04a90fb074e)) (q (ReplayFast.packedGroup 6 0x42a485084211bed09967fb8b5684ab267cad94247965e284486f8bbe81c7038c52d423d822e286a11cc0311a3d05a693d80fb8ce61592020c3e9278a014c02040a5880e331a048c091278608f405280fb048e165c2dc80a501f6091c11e859d0b2e16dc2dd863902d202444a78239005a00ac00d85fd0ec25c741fc861706ba0d54a93840b17fe1afc35c88d50d1a1be43858261105508e605280fb048e08f42ce863902d22c3411c90c50f0e0caa11cc0a501f6091c31c823d0b2e16ec2db8bff0d7e235435c82d509f616744a78169012208e491193f30c3d08e601082690472556c498423dab8608f2126c61f0c2e17f4a114169812217b40b480a501f63acc04884f509d2041c7b28247120a167409e819d279e1c2c1308930800b468c8a58e512336442c25380048493401c8cf85452361091e28a93be82d3029407d8eb306c2024434585b909d205a211ec0fb01225804b1a85ea844b269c18d422186c25c0a105ced71d9e152c74f4203880e019a052c091014a17a20ffca2d1422117c4f941f59a0a15cc65341e7a42215949628c308373008458240bb80420ffa052c0a501224f0a052c0fb2c8202942de85bf28f202ec84f81b917fe38340f341b981f6590405280bb213e3764a3c85bf0d7e2354a9581e6817716fc6ec859f28f202441b083670bda009c46a40a58176029408381af8e164f3c992825d0371029605d81d3039a5ae45868021213e0b3405281ff104207d435c950106d21b5c1ad40bb835e02ec2e741f58e162c3407d909f059a008404881cd03a60da41ad86d70c3207d430b41ff961a427c1668021012243143b085ed25f602dc0e681d303fd0296b5c80fb213e029458682cd0042590404893ed28ca4c9411c921103ca06bc0e681d3184207d43b081ff8fce0da20fad03927e625dc9f24027a422009a0dcc8210d7106beb5c92fb114d03ee0489272815715ec569409181f6024405585e519a21afc0408087026e4ecc12e921111ce32448bf40ababbe179c27a8a2f015606bc0e281b9057e0b5c9b88091055603ec10881e706c60d7cb78859f284204dc86686fe83cf48440f2c137103a1fdc4af88e70e06243a0dcc1af038a1ae4164838b06c23fa20d7c091046606bc2f384f5204e06e40dec02106d106e607d81e7020e167c3929211004e1d720d7c0910bce13d481393f3035e13a41b0835f1c2207ac0f68b1903860d6c9278daa835f03ec0488325067d03ee0d784ef145e0244155932509d251e4283870b09ea1794a8086b9261e583c410973904c2185c6f186fb0c0e1a8c7f4814106c2068c0cc84131f6a255c5f585671536101c07d834520b506be35b97b319a2179a048d3cf012104c68b1915d085638ea055ce8d015504862fe861c815728bc1bb40919842048405580ef27da13d427486b50bca484430c861f0dae1b3c2ff85c90e3e041c3318e1111ca2c642d7835b049e0242090c6b727da048471485e6824302ac9f6812125d2130c2f341218c320bcc93086cf0dae0b2c07787230d1e349c0e39443163244cc1ad9211143102ae35c921127da0484347869102620d840d2889706ce486c09b80aa826350dc9f6812103d616fc0e2955282434ca40838901104207aa07dcebb0e5e11bc07d8ea702423c8207dc0fb026239c207dd76f01f612ac2a58fd71b9600147f540fba29a40348e6905b056a034407d82b88263042441441218a963c5a027c56713d101265318abb06e629ba018c361001707d409883b900160d7c1ae81bd02760b1c23481ed006220243098053009e015c0248705037248cc24d84c52d4604842d0923f2a1606bc3f081e483db07fc166413183ea0d7c0de81b900160d7409d8a8b07b6138c0f68515026201ba0fac00b06be0d740de813b04e646ec1ed81ed89da32344588498837b06f4a229637130506f61af800b04560b34a2a97af047206f436c851d0b220ee46d68203081e0d6c545874f28f2203438e92110cc506f6a2a800b047218e449a898302ea16741ad846903a62ffc13f805880170d7c00586190c3e481436a86d70d9e17fc1668639060e05d4b1b859d06b611a4b9681d32511021603f84a700e5002e1af800b06c202146ec89e507b64f7c0dcc015106a29f2042c00b06be02141b08a8b0e9e06e417b82ef224e4f7c2718173037a36642cd41b986be02141b0800b15161d3c99386b90d7e06e40de93df05aa09a43b78651093106f60b99361136d06e627988c705ae166c0b993de81c72c045e9400b810a0d7423482730b26002c018c273010e1b4c1ad81d30e362ffc0dc8e290d7613bc31b400b810a0d74139859306c211ac234808708b20d7c0718eab024206e42dd81d306b61f9c90886d7061a06f40f6800b07ce0fc445d804b23f2103c12b87071471002e2dd81ed0d6e00c417d81d10c42126c3b78a1f279607d4228891504d6106433792110d46093432e87b50e7e082c4eb92db0016369a105c20b25360c5c599927b168d082e94d947e83eb1b5c8fc8257292507b6276934304424b5a0dec6bf264e12343828d93067e15820dcc05917fe5e0a071c35d04e611a4043835f06c204c4382846925d2122c27693bd2422168440880e28263170c6ec805881c7542c97484c501c6176c4248d4c81c7542c07185db195d02161ab808481c7542c13285db01c6562c6a6408586be) (q (ReplayFast.packedGroup 6 0xbd6908881c82cf41848f291ef23b605943d2816685630ac40fc93e885df3acc1b442eba65213d4385932504c60582073c0311232039c1f782390926521c36042e18ce25134ad8929b0d5a142c28780af0f4504161bc87c507360b8c08242db8b66530213fca9904fd0b5609c8f34847308e49f8407581e201d20dac1b52ebd04d6371813485a748445ab4069898e01a2163c69719e10ae69058a3084cf0a5cad941df845e077c62282b9135602445c6909f1496099c5c38b73011a045cad941df845e077c15cc36706c2292c5c98b5f05fe2faca0341df9732218442e89ab04ce2e1cbd28b930ce6077c5c4811d124619b444297710d921b141df83cf0782474c33384010e2255a439686b108b606fc52582e12279077e5cc915305722e4c3398267170e1a8c1638b8b0dd22e4c5cc87110b42077c9d485ef0bf2587430d8b912b6e0fd432b95c0858f4c249928b90857326ac10889ec84cf26ac1338b8929f2487c8754267823a55acb278211077e187a117ccbb187e2e3c1bc86eb24a2504c654410585fa5774a57938724ae12bc0d994dc81af035c0f38b39045e2cd408292a31666194c9928b3a81af0ae4082835f020a099c1b38ae9159254b40f780d710e1079e082836703ce08be15c9479045e0d7c082422f967a2ba411795dd159108be095932d15d22b2459e8379045e18945ca42b9a4222cea117c22f04cf2cf4574810515920d9c1bc8dd5133108bea3c950916750416564822f167a15940828b392c5e2ba2082c10502562b2459b8ae8820b0d8408281e7966a079c59e8ac915d254b4a2c41e790763aaa082d2111676041459981e728f22b2437785650bf22cf433f81df164a26220f3cac90dde0384285944f288e26649968361025504169088b3b0aca17e451d883b03ce04ac13a81050cd22cf4337896a83cf099c070836103cd099e9088b3b161a0b3456486210aca28ec41d86c70ec2431457d87490272101c133827502560d8449a8ae903de54b47df894f257a0d6a133cac9027220ec7ef894f257a4c7c89a87e727f908be9089479167507ae4fb810683cf513c4cc41df8e2216849a4866683830de437580fb0e25062610d82df053e0c6c0c4950282fb3cbc1cf8c868257008456c8b67025650bc070412b825605f460c92110d8e307a095c02115b204ac070942f16cd04ae0e0812b183205f6010817d15b107069088c1e82fb2d9c86f89c516ce4e1c10d836714c104ae60085670ec217ec60d840716ce04e437886590aa60dac2d0955d10f102fe6c18373190d007e015801f017e05f4095920b106a00ac49b838d067e3e04842946d26f2384488991612a3623e4355914482fb20d401587050dea50a40be839b25a62d720bec95725a62db4327864717d63bfc5b440bf8a2a00ac0ea8955017e14cc2f68779244612441c6817d138218120bec1d51b6e061472c8d9d02aa361a095d2d3138d007e00f812b1346075c579412b83aa145441a802b12aa02fc6e885f50a6617b4b0992eb247216ec9118491071a18146db89c102fa061472c401f8056145441a801f12aa397c2fa85331ba203fc2db85bb025648e40be839b15ea2afc8648ad682fb1c1437a89570382159c2f68beb24463bfc35e833306f20dfa00fc17d017e00aca8d85b70b7604ac4aa87050e16374491c86f512ae007c0e090a70c4e41ca0e0c5e503d603a40b087bd08ad05f62e8802b017e546c2db85bb02562554382870b1ba248e437a838d003e424c2f281eb01de1ec2095cadd15e65cd45ad40bfaa422552015c7e9005502f652d8d3914dd00ae0ef8f510b7200ac09581e9032a5a9c2cd86d1017a05f405f412b805600842dc90f280a3290c08d8a8e80573d442dc8fc300a248442dc802110f600ac0e281c1045e04ac368859704e612e41c582d3067e536400041c18056071401080511ea21a3c16b875d11ca03a4a61412b804216e411786d10b2e5a9c25c894f067e214a015c02100a23d442dc87230e4a079c368868f0d22165cb53889704e61e9c015958108e1014602885b90256557439187250da219bc2cb96a708b212e44a781c104ce371c908887b05720b1c00086271f063fcc0a39170858f484443d977b22fa3cc433342b9aaba3082133c5b901e2179a095c2d50b72099c05980b501d204ac1154267838a3d442dc826714420b5c25e82c70715099e0e2805105aa0ae416983870b722614010833f045e1b44b53894f0b2e12e41338093230e084443d812f258a192215cc5b9045e1b44b538f510572032216ac0ef03ce4fd40e288cc858f551c0f541e781de16e439187250da20b2c2cb84bd03cd014604885b900a2166c2cb81c10da2381405e822f02da3f3a028c5b900a22614392822f0da25a9c908887b0972008419f82b9058e03a458c82d301250b1e2dc8051045e1b44b53898500420cfc4a78daa8573031c889816d2055014604884bd00a21a6a14cce27132108ae01094c283cf3d442dc8b19144226e4b534051897a02f436896a700a20d9c1af87a7005622642384051897a02cc05e86d12d4e16e49ac86cf0da60b5406180910e5219bc22c80512772079c0b681ea83cf484443d80210c3608441f681e680a300847a885b908d606641b4963700a208acb9694230c3901464ba80510c3908ae7a885b909360fcc2b4822b1c050a0e908887a84ff) (ReplayFast.packedGroup 6 0xdfc9319041004215f4337807b00fa072403b830f0b8658040d28097204203243498dc705960d3425c9031207e410c1cb862b0cd222e2187d681061e48f21bfc07b00fa072c1b382c5059e07244e590470e3a412c0e9836b2a861bcc01080770b8e0dfc1dd809701920e84164903f0d5220544ac884b0e4e501c44d437f80fa01ec8258e1520623b1c1a684b90c5a410a167c6f319a5072e1628dbd2aba4d640e5838a858b0d9c379807b00fe01f41628cd320890b161b3819f0de601fc03c807d19a63bca102c07f00fa07a649f938b12c506661b38198839f3bac791862d1e310676ae895eb2515066601081cf071e4c941a6807700fe01e403e8361119607a427281990bd20b140ce819f039a24bc498844928f2173c2c98ef3040a0dfa162c5e906c24c9416281a7008a4f5400b92e712610b161a6807b00f201f47578ebb11da1ca47568ec30c4a3b020ccc4e500ee232c03d807900fa17940d28199112e3f0c75f8eaf1d760b3c1628ed11d6a3ac4761870f103e25b416f88c883d30d841a6807b00f201f42f685e724e207a40d281991d5e3aec67388ed1d863ab431684b91d71073e1c7807709d650f4ac2927103d2229c1eb838f287a07a427592712b0a4c941a6807b00f201f41b081a5033211d40e784971d5e001c25d8ce711e6046c9318ec311fe19dc47a43d7871e50f40f484eb24e2561403d807900fa209c3fe81a503323abc67393c7147a212a1c7c07900fa0e3c413882d0ffa0fb441883d700ee4d6a1f6c3ed107a4c94a7e834c87db01e403e809107af252442543918dd65c321c7c3612a8a0e3c2b38890871f55149928361112201ec03c834d071e101c78b819f20b50dfe03f80791e2a3ba21bac021109d0d8e9cf889e865f21d491185388657005482642c7a7261f4a155cf2d01ad0a9e4f98c4d03ba338a152cb97188e52bc66741ff93fa07fc4f489f3143613348bb42a394822992146cc2103de423c119d211120508ae18a80d6821f53cc60e810e84030d847f09428835b1ddc0d641c3927a290a0cbd2111571059e90693632bee14d20a1cfa7202e050c85b416382825c542f44131897e48e2087cdcf02aa3f1a051c163135e046c4c740538f7a5b24219404780422d62020ca2b023a348a00fc8e51a4d0026004836703de007c29a85170a320104a1280ad19ad01060f785e51fd202dc66b401f803e002415583671c22444c0f78363253e014c8788047098a17949118de31fd20714020836706c6014c094802321e2374423b835f262e0a9c119970712c204c41b1836700a604a487882332e0e11e47f49411249e37441af82a5021e065c99282010d32059c0514197858e190412983f280830d9c1b1805321e2378c911812900460efc08982a704220104098835f06c60c6c2b293eb07f104c67e18e070455011e1b38009003e044c10881ef03aa0dd4908947906be0d8c886831b165e49dc56e401f80120aac1b38e11222607bc1af952528da2554bd1929f24220d8c1b3895510220d7c19581132a4a223428a802b07220a9c02382530d7e1ef400f869d188a1904a7591551c62053480e40478e160fbc446835f07e500261b38e11222607bc1af8363032e002441a951b0b7623e446c82ad12aa0a340148e5e8013011c00483d706ce38440f7835f06c6509487880ef00323cfa023c00907ae0d9c70881ef06be0d8c2f290f10a7614cc7f48019002a006c023929f2a5e1b4436a81c5051a48446c282ad02625ccc08781c30c7e4caa0e1c6d106be095c3828937265d04c61af828d0f2d00261eb836706be444c708819703de075419785e51fd2070c0e2837f001248841bf82a28147028c5f5895707da3bd2051c13101450a8e1b38fe91bc6488c1af836304d209ac15182f32e6611e41f783f102ce1c146104167816e1b4429a812901ea30847e19325021e059c20983ed8ace2faa0b3c16722860fb413d8329045e2594236416782ce0fe41948c2b0caa300a194c6470c963112163d211058e0ae443d880b1b420ca2004c3671fd202dc6f1922306be0d8c10282ad05e6095cb99870b07de0fc41fe86d10a6a04a4014800907e50ff66c283f391660e74098437f9bc6488c1df83e907d613d41b38fe9016e0d7c1b1826906fe3f0c99280650e0a044c36e83f31382104a1f9c3f907e60ff45fc927718c10ff61fe8b5928522f9a1fec73724a10fe64b2841287e756c41f6c95708250dfe908835f06c60dfc1f3cc2104d50dfe12b932f1b5604a401489370013381c0044269855a0814134432f87ae0d7c1b381ef065e509407782ad040a374a197c36706fe0f5c1af91131c22065c0f78fb924224cfc1978c2128f20dd2197c36708ce0d7c1f3910d1f2a0cba1f3d22f06e90dfe1bf81ee865f2134602832f194d0f5e1b38e11222623640e3836703de0d8c2f384910a7643c4a978dfa832f2c640cb80ef142d0f4e01082d2879f008406b43b987361c3c1cf95890bbd0ece08b8a22875b40142f64235a422044c010812f0236045c1d982351ade0d9c1b096bb258a30ca11ac87b0c8e0eac1d685350a2a08d21d9d78914450eb639a8d9b07574844bc643a38ca621ea1d0c75d01921c8416486ba86ff03a4a12403983b200e21bbc9332af225e21acd79f0c210d4608d964e867f484452d43258ce62f5a186c02115c1060ea0f818325a5)))) (q (q (ReplayFast.packedGroup 6 0x4f2c177836906aa0fd49d183068067039c0488105072e09443b08471081e0ea41d0921103ca01ec0738761020a0e5c2388091024e383490886b714fe07fc7ca8bed04be00cc3cd861f0bfe49840b7832c83cb020441a921103c90ea60738091020a0e5c09386b70d12094400f8dff06c2009a1d0c25118410e5e34793b126d9079604181a903c90946082870482ff28340b7875c81cf00840bf80e706d1041637b86f3242221ec3678929154e1d8430c8749072e041435c86b704ba0942082c6f70de61b74048921110f619bc03d82110042041426283a1242201ec1d487d11ab10ea628785f91eee2c444678ba487432efc9c38b2e872f1b3c3b086190c2e2a9c010883528460bbe1fd82ee87230084591438f85f60d6a1c5c21100425a7c590425184a21ad404941058d7e097c12e8f9480ef01dc082407380ee01ca034c07700d10e1603b84ac86ff01dc3ab405f80ee017a1bac07725410d8e03b8eca869b01dca6e433980ee5002190c0770e99004603b8010861f01dc39642ed80ee4a4a172c07705c90b3e67b8a8304ea302a163c1ef12750b165e4855f172d036606c8640855b2bdc1e3890c84571c340d541f989fe5c4c92441aba8f207a207cc1e901f248440d594791a8106ae0f480f9242208ac3e194791a6e243c16288cb1a7e0084a0e8cdd058e1ae435f84f90eba06ac3378d33165e242c167821104362a5c1b38a1118c60b2c94d968524d20ad422d827104260ab4ad9938303f10b3e0f486b9121e1afc33784c511963aac43d82cf182e00849628b2e859f1bb469985f300422cbc1b08a1118c64a6cb4286112a26077423f85df031e15049349387070a18ca165cd3313f6318a163cd3f00422cbc16c82f3152e086ca5d8e87182e0d8450842c59a0a0b140108b2f269659dc54b42c59a0a0084597949f1a6508ae1159479194d08ae048822b28f20b14631422985fe08a2162c0911a6600845978b131a0a538c49482110daa0a6e432831a85171a4417686b8848f2cbc43d8c172e561bb498a422b80421b3c3798929165e34cca4f8d0481f3484407c41fb8042091a0fcc113221a047429d8d0481f307a4a3c828b04562adca3c822b18c603e460b8bbf06da505c0c18367142103e603b94791a7e08ac0fc8d37042e087c2f9828f06822efc17e9429053603e4333938b0cea4b843bd92b1292e07ec361805f067107ee2f992f881f334fca1482fd03f234dc10b821f0be60a3c97c807710f6242c36180f907521cb4395877b0ee207ecb42866f292e0cd41b5964a83f707ec97082bb06690a6e32394610ce2516ca2686ad0a4a1e8a0fcc0771a7e242c1478607254621eca9e945b177e0bf49c39429289a00fc0fc822301f20ea4991428b83d208aca3c9211194e0a2c4878eff2d610a2ea3c8a97045634dc5568bbe84570084a3c820da4222cba0f4d2111a8a07a40108b31178208160328113285107a60108b311a0e50bc5e041cf85260a5c86141cbac2a11c201bc03726fd072670b8e650c5a39e20cfc0d72dde08aa0cec4b5064106665188a2d0ce628ca0c5c1130635025e14d95ef0cd501fe58889a3011a290a03ed16f11a101ee6498ca7198e523c657401b8056272c91e801b192e17b203cd5c3047101de90880770042209c03c807d022e01ec0c8407780fe01dc0c580210ff901de04b802100ee062c16380d6812f025c0c5c07d00f601e40eb81170315025e010809710464f1c4258091107a0bac09c882d0ace4c941a6864b2a8101f603b8199033a01dc3ee807f0f9e067c03f80770f9e01e403e809111ba1f920cec09728f206720cfd3c70fe1067603b87f900ee1f743f185a90dd21c541bc87d680ff00841af807700f601e40ce819f2a8a01fc3e9419f80f601e403f87da833b209caa2888a833300843e94097918601dc3fa807b00f201fe0eb818e80ef01dc1ba807700f601f41b0836280ef06641b0809700ee01ec03f8079071a06740e488a310aa0de40cf41c980ee025c0ce838d00f601fc03c81c9110e0db40cfd055033e3c2a0e4c077033a01ec03e93c8833b01ec44581c91191025e03d819d012e222c0e4d2cb10b1025e010819d012e16840e488250722208a0e4c0970b420674aa294af10a9067603b809729ee24ac45188c900f601e41c6888706da3ad40d281e12049025e03c807d0392067404b819f1ded025e03b80970396073c2d4812a839f025c03d807d0695072e03d807d0696228a04bc07703d216a404b419d839201dc1b3807911da486caf48c69033a030c0b58595246a1bd409e84b9069a067c0e781cb040a3b9c3168f08840b1c3c0f4c8c911460db444341cb9e3a152c75441c986ce072490d8367039223b403b807b00f231a4607828b01660834763834d0972072c10281e9058a18b44e58eac840b0a2c106807b00f23b0c04b88170c3a16a410242c5a52e5d54476807b03d218b481d9033206e1aa438786bb12d907a6145820d252e01ec03f807900fa3ae482988170e1e18740f441cba0c640f4316905c839301ec03e904900ee0d9c0e4807b00fa272c82380970bae0694810409780f601f4457892b279204aa03bc36700ee01ec03e80210de60b14aa181cb012e55744c28cd3039241249a2857d14424084a5889cb08ee411c28a85d701c2035ca17886a812f072c162954306ce1bcc03d807d059e) (q (ReplayFast.packedGroup 6 0x1bcc37b887b0d9e038469288a9193e23bc68d83ab2806087c170424d8402080c133800b0de61b3c12680e11a5209440188d1b182209eca1c8a8e84f71bcc8868f4700f1080600586f303fe2ecc5f086f30dee21ec2fc850b0dba0a2c100426780161bcc0ff826717662f2413d8ba485170d8498a8b6e84f71bccb488bd30d9e494c1df861b04225332133c2670de61bdc43d800b01c2142cadf42678406002c37986f710f61b3c368826704f623ec66c82511a3653f43e182af0422086c54782f3051603f4aac91ff049e02c45ba8916855f4e1c005427ba85e002a133c00b05fa099ca1786f31a36336437981ff0dee21ec0058d211a5213442f888f70dba368433d8679288e5a2ca20860f28c238ac28985110b56010c10b80db06e9099e37986f710f61b3c1268cd91a52134469286712eea2a3cb1d8078849b002c0ff8f6a8407080c379972b03fe1b3c1268bb3174a14a41df83cd0c2e2f4a126c6dd0de61bdc43d800b2e5656ec37986cf049a346c128c38b0c310936126949f0015093610186f32e5607fc36780e119c614a41df83cd0c2e3532101c6f32e56002c0ff824d04a203845e48d4d04062ab455042518de61bdc43d824d04be07fc1288bbf0b4614345d9425f8be217e46b5425180161bccb9582fd0dba1b32126c6f32e5607fc36786190c2e0e2c1df8528847b23bc5cb42038a560d9cbc8400b8de61bdc43d80211642002c169823d168a080c52196af0ac9080e37986f710f600845a28ad30dba0d7c101423d8de60084590850b03fe1b3cae5852880171bcc0108b2103fe1b3c0058b452aaa185a005c0210de61bdc0ff86dd10f62c842858ad30016082e5f98adc8017035c1b089a316c2002c579960d165d080e56e83050a16511a100cf8f137907fe379950a83db08f406b41e5984e086c56e41d3a3ca47bc2c19060839350c439141b39326046458441af84ce0c6a002d479000a02440d78d89270a18dc453417f84f60722084c5411f8901ee03d9110810b1d1c9894005810a0012067c1c52d7d02162c293ce800b1afc35c84b71d0a024435193cf264a1c14385947904c21b44367861723ee17240f6973910425c5c350972d257607cc1578005010a5c3c6528c94810b1bec30384190826043c32f87b30f0a0214105879d15b5021632f87b30f0a20a40428de71bd247249ee40858f0a06c43ce80cf1c5e1d4471640058d7e4c9438286cf0c2e172438593cf04c21ae4a3c882125765dbc048971703e65cb425b97391d0a47dc12986fb0c0e1a8c72c800529e6042420c88291c6637d473480851cc1042635c932528f2208495d80912e2e07cc38593cf04a61afc25b973904c21c1436786172e5a172400280210da20844b878ca50b2e05fc1b08beb10f20424a8b9747063505fe096893082e34aec4984005800a46c2093c6ed07bd048e2d48cce824306740e688a6820b1ae439088c10e3d03ae2bb856b1a09039e0ef8ac081770d9c00640ab842243aa050d5dd295e12bc1bc82fd07320e6c9c3925701b606cc1a6407ba0121f6203cc07918ae0284629807b1872193c1018b7680f7484462c80bb00f62ddc05592a31e9e5dfc1af8bee815700849088c5900f629a462a80ab14d2008457287050d9e23bc6258361139a04b471393d325b102ae3868b7715ca0bf45f78867280d01ee055807a81cb46d42ea9096815702ac9928c52815702ac05dd47918b502ae5bb807918ae19dc62886470be21bbc317840300f2315c62886472b620efc22684c51d1d01e605d80ab00f22dda05dc0bb0142314c62d86e71312315205dcc5b015616a407040ab8156024462880a118a600849a5910906ce2b9461c83f7108604b4713864b1f2102ae0488c5114d200845728aad16ed0286992807ba422316203cd21101c2008403c9479164207841009417182101e6908947918b100ce9088021001a21ec0198bb315a62f842fc81350a16589c98a80ab06c22dba019c03324a60efc30b86cf072e187c10880212422024458682cd270e079c2b28af310a20934285944d060a2b741b0816f13462ffcb189512806700340109211012203841c58b21151e349462c861905fa17e4a2686d50d9e08a4b958c1106c201e4005859d1406362cb354027872e03243ae86b905921c82011c1cd06b500566ac8aa1297604aa009c3e10241003607380210122094400680132bf65e143b08471004e005401180b703e60794089812906c2484445092d310a1009e00680130d7224a4930978513ee24a4862817f0175004e00680e70ec258e400985150b3a1454010881126c614d417788e88027003435f80e701225c3c07686b90d22004c30c85ff0ffd004e048800d0d7e039c539970f01da02c405681050ec209448628b0d1102009c36d8615154a004a013c9351c09003608280910ec20e5c00693d107d2538ca3796730d6a03cc390871f03a60b2405088350b8d00360738761020a0e5c2388021001a009c28a859d02ce4ea2013c00d0066039c0488105072e049c35b868904a2004c3a980eb2309004e908807a801b039c0488105072e049c35b86890ec209441b0800d0246047c0138a0d0c32004c30b400d8752039c072800d035103960b880e52816187a006c10501ce0e5c3b0847100660d8400685348067008407382510ec204141cb84710752079401985150b3a) (ReplayFast.packedGroup 6 0x101c8ed864f0c962ef40488bb884cf513c010812d048e045c03c81d70ace3d7c0a082d5174d091e0108567132e03ac563813904ce2d041238091264a2c9c594864b2031099ea278b14848f00845968021158e04e42b384190e0a550437a864f165106beab98b2881d7008407581af048e265c06b81dd045607a4a2c8ac6848f03ac11581af03d2091c50394131361091e0f490df063e2eda106c267014106be5bc89cf0042437c57340eb81d6484463140eb81d6484469940eb8042484450882cb01d6305c597835f152e045c0d740eb80420834873827b242228441238d37130e243c17f81e901f23aac43d864b01d61bb469f94711f12511a075cd0501d63d52123c341004209ec9f6887b2b1a07a469f85f9048e427c006427b85920aac166827b182a318450781dd2e6a06aa166c2ab059a0b8407c84e1139d0b8616682ab063e273a166c2ab00420b344cb81dd063e03e426a82e8859b0b2415582cd13862cdc4d842cd85c20b32174c55f0bc50b860ee80772e6a2d92155c2c90042035c503811705550b2601082c905d20b8486f80d685c30b2417482e10042437c57381dd07360de40d542e985922de45db8bbd163a0d7c52742e1859248445df8c631a6635040ee9459059b03e42af9564859326c40108997139e283c03b8a0f139e281c97e80f8855f317403c956b0cda08441df92ee854b4c44073427ba4223502137c02115d5097e90897a084a3106465f424d8c8e0e8a11ec63b27c600b4208422fa58a04aa100c6270505077e61b8c330ce630c2091cbd50cee2f42073c02103be039c62081230402039c48d8b908247048c99280e7024651e466142018246039c9928afe83bf4c9409140e783be09341008c452ae62fac1af80e68403077c073824d0cca19bc947835f17d5077e0738367049a077c0108b0683bf09345cc90df13d5039e0918201000a31140ef822f05be181c126802101ce537c58390df13d60d848658c06845f08040ef824d14f2048c0028c450c0e008411e8a36840308bc126825104be080453c425f845e097c12881df1496099e37385f1119e4f04132c547295d097e117825103be086c9c3825f0cfe2e4a12fc123270e4a3c434831b022600840328361014509460ef8021049a2c1c51b8251188a0ca44be425180420934583845715824a3c33788eb0d71077e53381df045e008443b8ae083bf0c340918005188a093462486770c0e1b9c38987110b42077ca14938717d6084430c85ef18864bb4a2d836108b2160471393a918750936a3c8122847b01dc0ef4201955a2e620dcc379284d048e9088123037101dea6f8076824745644f48201047a333c3e1911910f6331c8ac89e906ce29dc0918dfd188908f617f915913d2311c1b983670c8629da100c3611809048e1008b97024608bc53b80211971048e46b8e850246329c5cb823d00423aac0068b0510f6331ca528c9e847b02446578123194e333c2d282a4841719bc96741238372048c1b0820114ee082c117821b2281082e091820114ee235c0838eab001a0d8443d8cc700363014101c5f90451048e10089e9040602446578b9705fa248c64f800d02460a92093c5f9024d080e4f4820114ee08bcb34920f193d08060dc836706be27a4602909f0f86333c4c38c4683ff4844a3c8d1a825f037c17640af984209ba052c2590611006e90880af001600ac379972b0dee21ec01086dd00361a8c0528ad3168a2bcc132812f2c52290c1af820a814b484443d825f014a233c5e940a5a42221ec12f95bb0c8e00ac908870d0f922efc33884d32b622e941df8bda80371bcc90886f7015e002c05281ff0406006c1af910d023a50a45fb401b8de61bdc00580a5242202bc0ff820310f6097c00d87c304020f24455401b801607fc3799211015e1bdc052820300360806a178bd280371bcc37b800b014a484405781ff0406006c8be8aad1569006e052800b005607fc3799211015e1bdc101820100360efc3e6836102364fac96989388037002c27793b32afe006c0d2965113fe16f4174401b80165dacabf802106d2006c3404203a42221ec015802115a62d14169856515e62384582934b0f9a0d8459b8adc83ff1bcc90880af014a00840ff8b452f42201a0ffc00b24221bcc01586f710f602bc12f81ff04062f94bd58d408407002c3799211015e02949a587c3067a49520ffc6f3242202bc05281ff01c65332100cd6f17ca2ab455c40af8016024401580210de61bdc43d972b015e35fc16994d317c902be1008203047a002c37986f710f6516c22c8b53113202bc53b423d8de6226455a420384021bcc0528021040645f42b28ab505fa0d9c4918a2c84071bcc005802b2e561bdc43d86dd0056080c11e8bbf09a62e9211ec5f9119d080e338802b004208f45974201801600ac37986f710f602440108201165e09942b28203047b20dc588420380422bcc14780212c52193c04d8b048403002c01586f30dee21ec367870d03fe1f245df867109a62e945c196290c9e08f20ffd42f014b002c01580210de61bdc908887b1a0a2c845d987ed1a49002e00581ff272d002e0ff86f30dee1b3c005820304ce0804126825104f6029437986f72ac221ea052c87b1ad623bc66383b5014a0a2e32791da84f70944100800b0de61bdc43d86dd0a1656ea128c24d0d46002c10082fd04ce))) (q (ReplayFast.packedGroup 6 0x48440864267a422099a0f3d21103cd077e90881de8b274844698438ba4220e2a0f2d21103c90056908801483db48440f642cfa4220b3a03fd21100fd16469088c3c838748440e14199a4220662162d21105890a9e90882a6817f484405f40e3a422038a05ed21101790146908805082fb48440be404fa422013a024d2110091161690895ce8b034844ba2457da42222f22bdd2112d7515e6908893c8aef48444a34575a42255d217cd21105f1042e908810a8ae7484442b456ba4221b9215cd211057115a69088e088ac34844886455fa422350a2add2111e951566908880a8aa748446e4454ba4225d92293d2112e411496908971e8a434844b7c451da422239a28dd21110a1146690888828a2f484443f4515a4221fda286d211103113ce908892089d7484449244e9a42223ea272d211117d138690888c489bf48444b844dda4222fea26dd21118d913669088c8689a7484466c44cfa4222e9225ed211150512ee9088b10896f484462644afa42233e2256d21119c512ae90888e2895348444f944a5a42228c2251d2111319127e9088a2c893748445794495a4222b72249d21115a5123e9088b20891b48446424481a4222e0a23ed211176511de9088a8e88eb48445504471a42229ba237d211156911b69088aba88d348446ae4467a4222f22232d2111915116e9088d8288af484467d4451a42230da227d2111ac110ce9088be8885f48446954421a42230c2207d2111815102e9088a628807484461943ffa4222dba1fed21118210fee90888a087f3484444e43f3a4222d6a1f6d21113b50f8e90889c687bf484451943d7a422290a1e4d2111b010f1690889a2877748444de43b5a422280a1d9d2111a510eae1b0921100421594516811724f10ea632580e68747484417e967f051502ee9088be1017628b401090df0ac902ee90883a30756257c1d48e8501763aac4848032874748446428361115a0e8a1d5d211190a48441d480911afe0d9c55a836118620b7c8658be0875348441b08c31004215941b38ab528720a2a1d1d2111afe3cec1b38ab48743484455c8ab50ce62aea1aad21116b603ec169434da0b246d42c191a4868f5ba4033433d8a2a019a196c76d002108969c392c504490ca69c392c5148d0c36004965083d702ec0f54307878e45b2182d3cb00cd0bbe2cb806685d3546c03342e1861e1dea0bdc30502f50b561e280e6859b156407342cb83ae045c90342c9984245ca163c6890d710a2e010828a855f25bc073428b968a4dec1d98361184e31dc1458021168a0d846138c7705fe0e64962834705220d9c55542aba1a24b1214dd01125890a2e1b68bd284f72fd407341b98056019a026caef009906bea0f812a81831bc473e404da422008402680c107c614cc6cd90f10daa521a04ecc21058d01364208067009a0304a9f822b12320f8c0d7945d013a20120d7c1b9035e070c08b8c98835f06bc18d426781c6182497c422b81ae268c9718adc821b2d6c17f8c3681830f8c29d80c1034e00b442083e328b903061f1810d018101361b0804c83d3008405441e79842240c0f7908c83835aac06b404d8042246442083e31b3643c4026945c83732d145e98d4d1cf6288a0d7d42901c506ae96f82912de9019e0d58b7900422b9c17e81af045607a403383610ff62fc20d5c02103722b1c01081b903562cb40d7822b038207a20d5c1ab037206bc11581e906f21bac010925103cd06aea0981aa848f193c07341b9837206ac0d7824704f60a2c5dc86c701ce4c94133428b84f608140d7427b848e06bc13d86a3000a0aaca178cfe84f706bc99281ab2a6e340c68094df174d099e0d782ab1776193c4be42478372086c1238aad0636046c5d342478372086c0d787050da20a6a0cfc361033d07ee2bc80e68373019c1b381ab149e0bf40dc8a4e835706ac0d7d211035d07d610d835883770efc1e3858d01cd06be033836106ce318c0108b2f182e0bfc54b8bbf06da501c69f40f9899e039a075c3c901cd019e908802103f607d40d78ae7048e00840d78ae7037629ac03380e701d607ec9928c5f01f21c3410d940318c213d42f396b9114906be01081af04f6099c563427b835e019c0fa81fb0516039a0d7c27b03ea019c0fd932501f2008486f8379035d0a2e5dc86c7289e2e9a13dc1f503f60a2c86f827b05572ee40028bbc8517019c07380eb01f2008459684f5158e52ac2f3427b83ea437c133c1f5022e06eca8e8a4e83eb06ec0fd80eb0042265c4c081f5141e02445048aad136107d603380f9264a282c37389cf0cee576c4d841bb80ce039c07581fb264a03e49a581f5141e273c50586e70cee0d7c0dd89c283eb0084075806701ce4d2c99280f903ea2b9c5948b2d2ae60de4563424780ce039c62e86c7055d07d608b92d328520d7c5b2406780ce4844123826704f60d7c0fa427b907e305a0fac067242207d469b824704ce045ca8e8a9683eb091c13381172ade019c908824718c6075c133811703ea008413d8cdd25a6305c0c9808d06be2a5a13dc91907de53ec9dd88990925099e010806713ce2cba0fac247004218040338419242207d4b138d04848f019c4f38a1080cf091c9928a0b083203ac2b38873080e019c50480050516283a033c247264a282c203864b00ce26c2123c0eb04ce091c20c8021264a0cec86f8bbb0ace) (q (ReplayFast.packedGroup 6 0x2cb5983c3061600941c48b9f0541009604c83c3004a041435a83970032363c149869923fe00ac01393df26d2250c07680e7047a4cf403f827e801700c401080990056002c36883611bb24e84127403186be51e40198031184209b2019c033016e1ad408283890e4a1b4c01880b1018606741ad939b04d620bc610403180660e2405880c3016e026401886b5105e041439286d3033a0d6c13182830b5e00b49128092806351e401583610066008404c8283017602b4993803101ce019c09a828b0c9604f4a3a847508e2040c251413d81ae0f14081849a826b030c05b8b0d13060a1c0b740ad806600acb31844908960e2405880c3016e2794b1f80ad01fa1c8c0ce835b00e2257207ec6d10a66002a056c0c3273603f2019cdd906be51e4015813d015a4da40738099050602ec09a80f302f60034a85803282f70a2c32594a3203d04d605d80ad27be00ac1b0809905064da4010875d019229d4b8993411eb208dc38f836b026a002a09ec02b06c202b49ef936901320084076875d019229d4b89934103f208dc38f828301760dac0058f59026b46ec033845f060d02b6015802101060204056813706c207c4a3c851b09d6138428c851505fa0c5c0ee902f1db102f614582f50a362ab428c40a780420014006851b0a3213a4ad1851480670264002803280ff274c4ea8a9306ed017e94183c2803f51e405d801f00fe029c145813505fe017cb3f833e80bf01fc09a80a70516007c04c82830bf200ac35183a3017a11c423a86ef05fe016446792c52196505c120821f03c60cdc90082e700be1e1209ac021003e00a2053c07f003e026414185f90042003400d80a709260f5c2c0817a814f003404c82830bf2008417f81350dde04f40538032827b0264141801b040504d600d8229067d029e23b81af0a461b3203fc01f00420264141849507fe102c17e807f051600340198a8107f9007e0108e850516026414185f905e6029c0739327003e03f41088367046218441df90f1044a097a053c099026a3a1414582830c96106401085f900561584053813d0926119c28b8481058a0bfca89959d0d9a518430784d7099216ac28885130796085c13b8374827b008409e8b37093504f604c82830bf24bb414580990506158401585090bf2562c73d80e1174222aa053c64b0bf212541ff947328c2233c7c483fc814b0bfc17e83fe80ff2ab41ff405988160bfc19f80bd0669007e0108293051602ec02c8367003e0b64014807f08e202f41cc407f84362ab4a5d83fe8053124c24a83d729c2126a00fc09923fe376434c805906ce007c149824f017600b4012801905061ae435f96390cde4f54014875d014a029c145813d01c6086c03f84bc827b0ca476f9439081e0be41e6932107f9029614980991bb21a6400f824f004a1ae48ff805906ce00a43ae866f051602ec14180a5135a029e35c866f0176008404c82830b0225ea052c28b00420f5c25e833f00ff56b441b850916ea019a014c0190d7e4f54014809905060a2c05884f901da03c4073933d0c9604f46b284bd078e39b202cc01f01323764127802d0052009400c91ff00b20bcc96889de80b3008404c91ff05260a2c6ec824f003e0064053805903fa01fc00d92830a1202ec09a80a480ff160412f807f1ddd0296052840f08160ff410d940e814b0264892828280b3007c04c8dd9049e082405d8207004a0a0c149828b00b24e0408280670cde5a1441b82ce80b31b4404c8dd9049e00849d0401f803e0164368829305160264141804d01ce192c29983bf28c10166149828b01320a0c00f804d01ce192c6ec824f026a009411f81050cde18c200fc0991bb2093c05d869905060a4c1458021014a0d9c00f84ed01ce192ca39848f08fa2ab423b401f80360e5c6ec8099049e00941498699014a0164a6381050cde02ec14586bf04b2095c00f9493034e1fcc24b40a581760084052979d06d1029600d9283072e0094015828b005a00a46ec80990506039c20889070c960294160836b28e611ba052c0a50d7d0b0600d872327be170c28f429381322c34a50409981320b1a0e2d0c31dba0a4c86741af87ae50a419f41a5835e035a04cd18105b24a1c1b580990732138204cc689250e2304a3b402b813200ac0d24099a8f20b0404c84bd004212ec048828b155a133a04cc02b00ce51e404c82c1038a143c2d0836709520d7ca3e840e838b51e4a3b8283005602641608021097602ec03387ed099d0266a3c912b01320714186801b0e450b06015806728f2024414582c10cde02ec22f929a858351e405d947901220a2c16086f7050622d423942c1a8f20b0445a828301220a2c239d4fd01cd0b0623c802b08e6019c22f947901220a2c16080e7078e3aac09b90c123810696aef92732b2e02640d287cc89a712ec10d84bc899b1334073449f862a0fca237c46f01c112361c4800b004d11be03c926907690c1e153839b096d0afe227846524d20f7a0e2c2f31842071435f41f389a612eca4f84ac838b0afc0e280f103e50afe35f8091051613d427780e70d720afc09b851d21820c1a210d2f701cd0f262d091bb19dd05ae0b58066875708341ff958d08cd02ee1d58285084202ec41f849e8557086c18d96a906b102ee1b3846f06c2108405d848d07920dcc1cc802105561592145d211051508ae908822a821b) (ReplayFast.packedGroup 6 0x11e27a9479008e13d4032877928f20de401082c71baa2682102c4f5040a08d614580210afa0bf411a8316829303cc1f4844b077e0522167d2d30805052627a814905160934656414989ea008402684c528f21c1436e8149059e2f445be8bd502464944b1d895b06be294a167c0650ef251e4262864717022f9c5d182cf13763d5ca2f8b6d06be2962167cb8128f22f9c163837306c22db2163d60b030a1814129c361071905260328113159a2f34a8e92d316d60d7c52a40f38b920b1c03288750ef2044ca999479004204dc079809109de1bf4b83933d06ce32848fb8091059e06b41298149159a2f3452a836104360e344ab90da82930ea40d38acb16fa294c78b8e610292267a079c2c700ca1de443a94790a0e172407982e705ee0b3c5ee42f78b9213140d6825302722f640d08bcd2eea2954b1e8bd685cf2dfc167c1ad0272094e80681fd1b9503ce163870b004201943bc811328f2141c2e482470752094cb9980f303aa17943b981851fd226d41b082cf191230d45f3836d08250b3e1678af128522e02167c2cf2e6a2db2167c5b3295d094e1f78d71168631d448d8bd081e7106c1d482470ef221d4a3c85011aa25b3412980f303f2188c0fe8e7484a735c463a8bd106f21812079d77501e506162f280f102ff033417440f3a3ee1de443a9479004217442e4841b0a0203cc6a896cd048e04dc9e78b0d04a632840bf807b020206ec82d90a71e2e36fc0c28766858f172414182c5048e024446984af07c20fd409b8b0d110200bc8968101035a069c05d972d239a117c0ba42c585060ea414542c1a4460b041628e4303fa378c8b842c5a4460b040dd81f91bc638f2160c2c12446391c8c182011bc645ca160d17f058245cc103918285834cfc05a917f2306071442d8e4685433ecc2c18ff8852b45e471f8155029a3fd4844405b8962016a149c5b30b46113a146c4bb0cfa12f2143c5a903f65672136c0910516131427784f504d909fe056848e84ef090424d426d89760064a2f425f867a0bba120c3c503ae097c12082d284bf00041f9825f073609ae1bc849284bf075c1e24241816e540c1eb40a7878a035c0ee80a7092a0904135956302264e3c044826d07a600041f9825f0b4a50642c487d5091d097e06b827305de125c12f85ac84db035c1e280b7163a0f5a135c3c501ae02dc1eb8a8d097509060ae80a7092a0f1406b81dd016e0f5c12082e9091e05ec03385090db2097c139852b05a6061c447894906d609c41ad4241878a035c2b1960c814f0f1406b81dd016e0f5c053973507e5029e1a080d703ba000405382d30976223c16f8645068a2a3205bc3c506be00cc24a800105a6096425d849b016e09b406b885f04d6097c120815d00cd090624d835f04821252136c1b902be090205bc03300020b4c12c84bb078a0d7c24a849b0b4202dc06b81b902be49aa12fc33d0005014e0dc80d700020b4c2d0805284b309641e280d70936097c2d0959d000601340fd425f84be09641e2826b00ce142419e848f00061c02135c35f04550966019835f092a0f140dc815f04b1097e1af849502ba096624d82418692124a11ec41907a9039e22180e6846f10140734231884a039a114c4d701cd089626480e68413132c07342078846039a101c42701cd080621580e683ff10fc07341fd885a039a0fcc42901cd07c621880e683d7107c07341e38872039a0e7c4d501cd072e21a80e6838b10f407341bb8882039a0d6c56701cd069e20380e683431954073419d8afe173a033c59900cd05ee2cd806682eb1674033417382e6019a0b7c46b00cd05b62db8066827b1704033413582ea019a090c16d00cd0216aca8084821300141c5407d8bca01f2083c4b103950416041819c820700140f540fd80021632076c1ff1a3901a61e880688187000465140bd800215c204dd5b9013502de0ee946a816300c41f940ada89e0f12019c3f309360d9c1e281d72e6a00ca053c2d3092a02ec053866f0ce20d5414186f70e42124c1b58a5e814f0a3c2c080bb05a6125404f80d72d0a0a2c053897b05060684ae685a101ce554493f40a7ad0a0a2c02680e709aa1ab46709530813f0fcc05d84952892124a04cc4d10975024e00084a3081611b44c3847080ff00040dd405f8002041a029c003288100ce1af849480631bac249402d838a00b477882911df900b60e78294805700841f94027894607742384025a30a14e2011d1b10a8a401a00fc023004a007c94040258c4629ea011c1092502150c8ee401f9936150c31291da80330f1c07340018002007a007c27f01cd002e226841d01cd0006000800b2389003602980e68003002c00086b701321a3c0124001801e00ac0058361001a1bcc04c86bf04c60964000400f8056003404c92c901f90036015800b06c20264010800d0db2017c35f801904c61c1c01192c90a66003c0d6402386c2000200cc00b072e1adc04c8024801b003400580192a9e00841cb86bf00461c1405e402385ee2ffc01383890045003600580192a9e5acc0158361001a1afc17b80a7004e1234090835a80332c3400586bf0056002c1b0809905ee0edc00c802d04b2098c383800184660a340f780010402421a016c30908aa4cf200cc01900160d8404f8021005a08e424b40278e3e1c8c1c4875c804b3a5c3a980e680170d7c018809906c2))))) (q (q (q (ReplayFast.packedGroup 6 0xa2c26980e32852028203ec44507b2112c00e8137129a092c3208c2113e101661458047034200741ec844b026e01f402c894c80fb007414580470342111403e86030a6901f6145804703421114010844b0a6204a408080ff02ea04dc6108295127601f41508c23029a5b3a02cc24b044e0f9a023c01700420a2c1df804700af15ec025d3eb0175011e00b802106be0b4c1b3855f059d00a68fe8468802f016402580570052124400b835f05e609a200bc01d00b2378c05780550096015c00b80290922027409f804704ae0b02023c02124b610dc023408f81e6120c269405980b200a4248809d0042007426283bf1bc6180c04784fb01220a2cb83933d12a602ec091835f035e05d417788f10209048e05d81770e12048c0ba408f803a378c30180590052124404e8001098a0efcb31886f0c6e0524047828b2e0e4cf44a982ef0b5e02ec091c5f3004206bc2c78610811f000404e886f2cc60e5431b8029011e0bbc0008efb0246079e1ce96088293000402c809d2cc618dc01083c90052079a02cc0290042000400e83bf07de122c27184ef051602ec2f98de30c0601bc177861100b20d7c287826704ed016677d822b014a5af2014c059003a378c0578361005102be32086b526a100a602c804b003a378c0008efb017604dc1b38057004208fc01486d10daa18f435a80ae80b304dc010801d029208fc125888104421b7405d836706c200a6081828b0be600a4052831900b1088600e81490496008409b82211299052604e801d0762047c0d19223027e052204ec3e9009a027400e83eb088a180c010828b09ce13d400084c5077e0934b9682f6849b02ec0d7c5f30c2259e4269409d88960bcc05784f5003a0fac222860307b2112c09b8cd7044e203c29a80ff01390526610893a81e70d6425d80a187ae517c1e2404787ae15e40d7401d803a011c05080f305160934162804d09b211a4610964903c2164c84540a18042028400e800107e60a0c09b83bf058e040c14585f106ce052423642c78002028400e84650042011c1f98283077e1614091828b086626b4a0b846d06be11420bec83f08a1048e00083df098a0efc1f78e8508ae517c23640a1803a0a0c02383bf0142048c1f4828b0042035c0be84db06be0eaa0bec02101ae26b423a4123814200741418047098a0efc12382c508d20fbc02f84ad1d0a53a4a2f84748143007402380a102460b141f780f31d0a0b141df84b708e2017c262945f07d9048e050801d077e0fa4091828300420a2c2f8849b08e2052610d8610824700741f4828b049a011c1b38123029255b493d41498e1a156493d412385b20bcc0be40a1803a0a0c02384c5077e504c05083e902460d9c38685631281048e14585f101c61842050c4c50841007602383bf003a052405082c7098a048a17cc31f13210b1e1638c670042035c86f89d106ce26b453642c78042083406b40a182920284000801d008e0efc1638d550042035c4d68aa306ce437c50e42c782920284000801d077e0b1c640802115ea39ec4ee8367135a29c2163c0a12a66000400e8021058e0d8429a81132852331217bc06f05dd0b1e0508021046a0faca998001008e1314b688ffb0a6a04a4080945105d10526050801d008e0014000802105f20004163814918f108d60508005003a011c2628021046a000417b82f995d62d1ca0980d685ef000409c81ad058e31e46f58b37144a0d8461442c782720b1c9e08c64858f000473d92cd06f259f44b242358752000411a8c81169e355459b8e7b185e0d845154235846a035c86f8a15270e0d9c44a423583f616a411a89d50bc108d6000836112ae4b32050c047058e27242e480a128f20bdc31b82348143028402380f3058e0be400e837928f235ea17ccc7d075231d217bd6cd136a1412163c047003a02842e4804d28f20c742818393098a18dc95d8413058e31ac64485630b52533a163c3791abe158c81640f387d2455a00ec0a1003a011c5e384c528f22f9c17b8b80803b011c00e80f3000a000426282c716fa2f5417bc5a925e10b1e023801d077e03cc26282c70002158c0918b852a2626fa163c00106ce0d8416389ad14ba29244a292cc858f008456a81238ac62e6a079c005098a0efc5e183a909da2e7401080d701e626cc1b389ad14a103ce5bd80011baa517c43c835f14a100760508047178a2f640008bdd0b5213142b1801d16fd028602380a101e6191ca3c8bc517ba0c9493d40f3a8f20284351804701e60fa45e68bc317aa048c93d40f381421a8c023824709fa0fbc5e640a18d46011c0508247034213f41f78d470342091c0108b3f28f2359c63886eb06f250a4089853506a60cf2050c0470b920efc225804d07d251e4050864701e6355467a8021169e35dc3dc942908be0af6089826f867a14d2079d4790d46013418e8503072603cc33995a906f252bc2d08235908a104a079c64728f21a8c18e85030726289c0798205abba0b9a079c64701e60de48d98e5302a650a2079d27b18cd0286a3c80f30142319463c82bd18e10286a3c82050142359a102d47929be05266a7926d12ca437c1b08a2481e709bc01082f6808f03cc22584f507d2052411a8205008e0b1c137802128f20bde59f94df168d0b1e032877928f2191c1738021169e0de46ea82c713390b9e0108aec808f13d4023802115e1) (q (ReplayFast.packedGroup 6 0xdac337824a8053008401487772a6e50a423e4029800254dc01483b281a7000c000950b0ada25dc2ae943d03aa034a014c1d50051034e00180d325a60ff41af84770636086c04d828a81a700843bb802980f20d9ca81847680370404033401582ba11640ba400380060054014801b0b4627ba001c0150036000c014833d01a6116417785a113dd034e0018015003600a419e8533077e1ee2029c1a7048e039a00dc0d3096e2cdc2674003800600542e8802103e5000e02980150052134406985d10216000c7ec92e300360442001c0d3002a000c962821100a600a426880f48217034c00a8003258a0844029802909a201e407ac0bb2cf2117c1df83cd28b60cd4145405381a6000c00a805300f24b1410896910aae03d2029c0d300060bfc01080530eee0c5a029c0150052174402985a12a16510200dc015003600a41b3814b08ed014e00a802909a2034c00182ff00360c5c089805302ba05ec22c9395011206a40ea8a950735014e06980150006006c0148a95283d000e01080150ba212ec24d848f00a6142c001405380a647f400a4053804212ec22c823f002a1744010849b0976014c001850905dd00a600a85d10042034c00084af05a60bfc18a821100520ecc71b962301eb494c14583bf153a02ec0938282805300a4010800105a6034c01fc2ff057a0c5a014c0150ba2000401440158002005406984d9166e32b200ac015007e02ec0dc850f01a603d40dc92150ac103d61b380210976034c41f84a8807f00840698015051e02ec06b84ad09e613ac96992c5007e0844085814d05164fb4141953d048e03d4a2d414d8216008406b80d3258a4b4c25680bb0be6182c0a682bd2a6e03820a6c45f1a5a59e2085c02101ae034c96292d3007e044c00a80bb000205342f99471077e042c1508304829b084427584f3095a0a3c14593ed050619c4a9e945b029a03d613c845d0476088c07a832c802b02ec06983410042086426d847503da0b7c1458015042209d4a9e8396843302ec0dc821905ea12f422f945b05061bdc8fd85a11b09086614881b90176034c13a939f2e460dac13592170cd612ac25b846106de2524a8182190e810a46010849b061a034a135c66f0ce20e8a0f6c0d7287211d20ecc02104d505362b982470d59034e0108369052207640dc836101a6035c23a94e90596136a069c369052207640dc836107560ec40f6814d01a50ec60ec81b905220d841b48001095e12f425683b1095107661dd81d906d20f0c25184a90176117c811945b0b420fb414191211e750f0e1b0829087770764148800106c21292014c4af047e00a21d8cb1d096d0eae010827683b300840ec849b0042060412041d986d2437c19f82cb0901032637b8e230d2603241c38720829b076408b9429029a064a148c3ab02560a4492f83fe8757008424a840f06d2102c1fd80010806137479d836b2a0607541d583b1076f54dc1fe43b19dfe0a2c05781132a390eae16f80f92c761acc33782470747592c1414291881e0da42058021092a00040dc84030256134405283150422079405d8291072f4fb414142918ce254f414886b0872b07741f1436986be0d9c1f1802106d212521c9c15d0b420ba20f6c001004208cc2af968d03d90e2e0fd85e286d3045c010849528520ffa1a9c1ef0466422a033c1752c02019a1a5d27b29d10d260108032868f07f425241218242019a19aca9d05050cae18884cf09a64e1a194c21b08e90aa605d94090505095625284d904aa11a20fec3df077601dc1f641bb8b4205ea0bbcdb11f3e06ec7d141339b623e8c0fe8f92820304040bb82a902650c961fd854b258a146a17bc02105ed0c76a1c828a86333084401430d87ae124ca7080ba84d70f5c05d849b29c2124a0d7c03307ae0fcc048826b051609dc1b0849501761494b478a85069611640d7426b84d6126a001c0d700060fcca09849280070c3424784790002006c02982d3013209041a380032c420a2c18c83d71e76206cb1d43198a3608ea186c48f2aa20b5616a852886170f8c08e83fc8133026406b430987e6035c001961e860f116c79d846485ef5aac169409981320b4a167c08702e90b1616285e8858f008424d42c588360672160c379067d05b619e82e902ea14cc0b693b88543143c150845f0b0e4be42d1846685434be42674295af56133a079c45701e612dcaee84ce84d3116c268844e84cf0404b9d424d889e136c10684668497006c390423f88be02ea115c2cd2c4d089e22d8465073a3cea110d64d00cd06be0ae817a829b0cfc04684ce813f008404f41498776247c1ff403180621c5209fc12d12ee3e12040c0830102145419589fc813f027c1eb4129814a0c5a069d4290775034606980d11ef9048e16980f9097503fe91680ae81e712bc339845681c739dc21d8de481b3036485290b303fa37ca06cc0d9040608c46fb40d99be207fc85440af8a7617b42f492232e8224c2050c6e90b661c4404ec673017501661f9811707bd011e2f9861128e206842bd402d87c20fa42fd401d8f9607f40164017802e4c9400e4017803a005c02383eb07e20fd4b99828b1bc600840d082d300b208fc656807d85fa030202cc13701b24d42023c04707d230841604047ae5a016414580470342111400e83bf00fa0a2c0d086030a6a044c010804d098a027426280f2813b) (ReplayFast.packedGroup 6 0x4b340b2910909b20f4c4c384a482cb01aca7484db0042261c019414d802201342b492cd05e65604095414b86de0dc4035828b017e327410b821f01ce5e941ba40c980d60d7c008804d00c6008401980c907c608dc1ce806b06be1144147960b00d6114400886e909ba0a2c0a5825f0176116480f938b0e2a0e641cd82170b6a1d520a5c06b08a21ba4b49413f80225a4c17440c980d6008401980c9024f20fc1f640c980d60d7c1ce8561002203240048888819301ac1af838c80d703241b3828b00d600040088003017602e40268127287215a4a3a412788e2102c59b833e81b7139426c87c109b606840e785db0d661ab42f185ab0b4e036c0934129880604ac04d811d839e0e2a064c02100d6000c0de8259023a158205cc0210103076424a406b80060d84008804d0002008403582830e6a0cec0d382c880d70044001804d035a0d84610835300d60e24809406b80223084010800306c2246409481d5046602040dc8e23019201ac05980b8825330841b0813f070e422c1a98fe9222604a209fc6f71c0e072484d81298042000c008891921160d4c77688d9037201ac24b4127856e0b9208ec11702510446a3880ba81eb004407a81110ce60d2c38885a10526017c12f808d2c31044622d842108d104261aa81088217487405d410987e649ec06b41018976134c1ac40f588ae108425640f3867a5a2205bc3f301ae124c7498494812f115c2c2844f04d2158c2f1408b805e04d4033401b867a006a02fc5a908e901462bd92c4806300842bd4029850615649474011806200441e9802900a200c4008857525a60d7c20140298062014400884a507a6065c16584d880230144010827f0052025c07a803100a2025c02f801100a2008412040118176022c05b8673002102deae984508023047418d80b706e60dec1fc89230cda5e94bb888850d92010c33383a50e620044955877f27ae1b149d681650e21039e17181db073d02de38986c51245022e05d83df07c606641b98f25145232d438b815d08b206ea02fc09700a2008402f95370789017e05d8031011603cc010805106be025c05d805f0516090405b818908d902de33683bf0ce61ba4933929b0e2211642d0817b02ba431c9d6405f8042014404b835f016e388410883e500bd02de0288241014b0474115405faad6017a04bc0a50175022e05d80a50176014405b867301ce022c1fc83e300421254491830b2ad619b4bd286cb06020404442804307820c3c358877b0561022e02880b7017635b407a80bb00a202dc33995dd01ce0dec010805104820d7c04b815d0a16022cb1d811b020314b418b86c923a5022e028850d094615dc9d6831b0a5a5e94bb8888501164f5c1e082e0812f0144018835f067e0dac16f809704e20d6c1a382fb124503d6028944f07d9039e02880b701a60fb4ae982c681a702ec1b98d6c816f02ec23283df016e1144409846d2ba60d2205bc4332b460d741f9405186c20142052c42f00f258bc23e405181a60e7401880b700a202941b3810101ea039c65640f58062014405280b701a60e741b3810901ea0cfa084c0a5073a040403b822708d9040623880f5a80e02ea073c29b032d034e0148050816f0edc028c05106c202b6010849480a300841b3849b092600c4169836d1e760f5a018c0010042034c018805107e6035c02f83612b1a125202fc0d7078a0774184405181a600c402880ad00be0bfc00092c5016e10bc0d58476816f4b1417f800124a6155c48e81ab089d014602f805106c20d441fe40518062034c02f800100a219b4088925280a310bc02880e0815b017c1a8800106be00c4217852706ce11ba018c0d300420004018842f091e02b423b835f07fa0d9c07340ad8062008424780910516017c0fa403181a6008400080b707e602b424a8373006212ec27780b180020fcc24a80b101e900c600083f3035e168401840ad86c202b2069c021093601e405bc35100bf008402f849b2a6e01e202fc3bf004202dc1b0805f091e0d9c23b83fd063a042430f405f800202dc1b08021077e034c24a83f306e6017c08083cd02150406010836100020fcc24a83730202042e1459465055104060108361000200cc1eb83f3092a0dccac6839901ae0b6408040f586e65cd4ac6871503aa5adc06b405f81d6017c14540d3816e0d9c05b949f06c2034c07a810b012208ba085d677051504063f79327017619bc7e9840e81eb0d84962840a81a702dca4f83bf0002084430f828b06c20f3410d84bd08da11d402495d50cde4c3205bc0b701a604041df802101ea527c120410181a6024414583cd01d602dc010877702020244145831b25ca134a080c4bb078a4c9c0eb95e081eb008406b94e908ea59a4ab596530515034e05b802108ee0ed4165848e816f0084000835f016e034c21783fd01cf261c1da40d386be008405b80d301ce0c2c3f540e7804202dc969802101ce02da069c35f004202dc06992d301cf04742b040d382560244145934b01d5026e1ca812a80a3504c23e4029800200a4a9b80e1076601441b384772caa01e2014c003005201441b3836101360a2ca9b847728720ff2028c0210eee034c0289627076a01e4165847680a30d7c96983b6805300840148777184204fa014c0290bda1314069836700a250a4b13847c80a30004010811b00a20ecc03c8f3b2c76))) (q (ReplayFast.packedGroup 6 0x1ac023835f013e0cf414580932d5611b2049c011008e0d7c04f833d009e01341458081012602be0fd961e81270a2c008803f009e0cf4023835f013e0204b55802681030044b558474808f013c040806b009e00fc057846507be113c934806b002202bc026804f089e07ec01f858508a20f7c26f846501260a3c02386a306e20dbc2ee89fb2a26169c11482ec815f00fc0278011009a02bc095859109ba026c15240af807e0044027804d051602bc1b98383070213941f684db01761ba417f85f308424b1496986cd0452089410b821f022a14441ba40af8dd204fc0ae941e8127011c01f828b00220cf4b558092808f0c44008833d009a0a2c05780bb1742011a057c561051e00fc035804f0022013414580db015e04a41b980bf089e161408e40af8736018c04d404f809e037c057404f816e013a06fc06b01be00fc027835f0022013414582b90342039a080c39d0291039e035835f01e60a3c080805701ce143c097947d01421142097c1bf051601ac64e82170a1e16c42d984df08a2057c96e836f0296162c231827c820301ac1af80f300ae018cb058450815f013c0358011004200cc05780df007e0d7c145825f0176116494d81df107e0662057c06b009e0d7c008804d01be0a2c0108033015e0cf4137853302260efc05d947125a615a2079c06b07da119470084dc815f01ac07982c503a2004407985ed09e2013c03580df007e0d7c026828b057202bc0d09185021d03ce02780090021037e884804f804200fc008804d0062037c02784a307ae11c40e181ad062e25a4a728abd0725013e01f828b009e0fb424d821b13d9013e06f828b017617cc01f8011009a00c408083c5009e086c55e80f282034edc03440df80d600fc14583f308da0164a8e409f84ee00fe04f803f016f01ac1a4409f80d60d8401f809e8103008403580b6807f037c040803f0022013405d836705160d8418880310022040420581e5025607ec55e833d18f504061b9960b06e6004419e8533077e2d4402f94d081bf0d84188806b051604341b3967f08d902061b3808101be03de035831d08d9037e0408367007e0dcc18e86e925be0b6405d95810802065a040c36106ce0c4420581e5010100fe1b3836109ba0bfc145967f08e100c60188367007d02069c383fe807f0a2c040803f01bb0aac00840d38dd21c542d085b305d100fe0188361010201ac0088049081611b4b05803e810301ac040802100660f5a040c0210101029e1f9849509360dccbad838d0632124a040c28f00620d84040408f87c60c7c0954031804200c4035835f0066023c1f6883f09b9023e0188561006201ac019883f006201ac019835f0516114410683fe80c7060c1cd405786be0f7c25280d307c500c6018806b05160044031805700fe0fb423284d9096e008424d867d043603cc74386a724cd01fe010806b00d212940fe83c480d3075ca8182cb05a5015e035816500ad018e02b8031051606ac053847106f60df401084a3097a11c4351806307ae5e9406e821700d221b425e806300fe122404784a7042501fe03184a1025d01a6008807f00be11d401380690bbd0376008835901e601fc7b6847508f6009c7fd40a78356015c018828b0022029c2548021078a086c079831503ea3db42d991e706060c0423f96870ebe2372053c0310516029c06e80210201037601881ab00ae12dc1be837b051603740ea82a7278600840f5828c81bb0a2c00884b7073e0b74010828d0976134c1c2926701e5029e0d5828b0022023406e83bf00fe029c119819302263db418240a7851606ac00880dd00fe0efc046805700d611ec119818f032606dc0898305195648c40af84db02560dec1cf82dd24ce0d741c2867d014d03760d586a300ae018c14580df0362517c25080dd00e6191415d868306421ecc3d48111094208c4128930b0c4649ea06fc05705160234031945f2cbe12841d3818f032606dc07b81af043a085410d830f01be0e7c16340df856a037c3a841afa8be0a74743861127d6037c2fb92be8357015c018828b0192012c0d4c06b07be11b422b808d019211941b5828b002201fc227829d04e24e3c0ae8345004211441c7849e80af00c4035828b0022015c0d4846508ae0f7c06481ab00fe49a422740c980d611b4064828a8357012c14541a980ae00c40bdc1a9051600440bd83ed096e1ba4b0592cd011a1c5426d85a100fe097c22c848682f70a2c0088dd52c16008419e96ab0789015e145817b00ae06a62388dd50945015e00881a92c16015a0d4c0111e76582c19e96ab058d05ee035846508b63cec23640c9843600aa02bc33d05ed00c61458011009a032402b817b035202ec0d581af00620f4cb0580f2835f068435741ab80d60c1a0d4c06b08da1ba41d0871282f7015c064806b02f611c423684a307321ba493482d90e26082c23a417b8192015c05d828b0be600440358021276e0afcb0592cd067a070202bc057019201ac14583ab0cfa059623882c108d9053601083f309360dcc24a405781920044026828b034207e411881eb029a008402b414d85160534aea8a8b0cde116494d80ba829b0534010806b00220a2c1e482770bb609320a6c06b07390326008804d00d60d7c06481f904620e741458011009a0684035814d08b60bccac085850bc6113a0a6c35f0022013414581a1029a) (q (ReplayFast.packedGroup 6 0x1ba407a83e91002487c1824051808e00c4001846d089e0f7c58e845a809700c40238003003200443108095017615642fc866708b2097c2d0855b0e2216142ef40478032011c0088015067a0124025816b12ce1862025c0190062011c0088015067a004c0334047808e00543b08010808f004400c826f0022006419e80470093020c16740478022047ca1180148063006400a8011067a329200cc015002200c402881370032040c120804b007f000c00a80910526499c02491fa803300c401f80a10062011c001801906c2015e03483de807f000c22d803f095d012e2878003002a0244149804a80a300c40018051097600fc1f940518062011c001801500a216842d982930122116c587920280a3143c00185870092499c025c10b08ad012605d90230cc20a52023c003097a11b401fc50f0b66042a018c0150057234c008402780d2129200cc019004e11b420583d70056000a013c019004e00c41f9829b086500c600180b90032009c015c2ff002a004418b95832589009e00a801108a2125400080030a1e100c79d836b004e11648fd85a10e46381c36883ff05060c4c976402785be005400883ef09320224055829e80331c3437481e6802b005400c85b30a1e1ba4010802700560d84023803100d60a2cb05864d0092125455e803f0aa900ae0108047002a009c0158379067e006414580150b66011c28786e90062155455e8241007f051ca8e402b8032582c00a402780d60d24023828b06ce0054106806b06be040400cc0190056009c9a58015008e009c1af804b011e08ccb9a40278056004400a8019008e00fc013805700a20bc423a805f2c65015e19e8535278606540b6405180220cf400c802706c200ac023828b2d5601440ea81e1278600840314051808e0054b9a80ac804f00ac0238019004e4f0c0ea839f05b20064b1685a1002a1ba4388866f0fdd009e00a8047005600fc0bd837d00a211d4286805f004e49ec2ef8363073d01461458011067a5aac0108011067a005414583c5063e018a015c047002a00ac0258057032e00841eb804f80ee0cfa025c02b00220cf400c804b06c22444299802107b20c944a68011067a14d4089806b25a6029a025c3610516102c01080dd092900ae1b3801100320cf429983d90a6a0d7c01f801a802b00fc035804f0096025c035804b089e013c1ef801100a211b41af845125c60cf4299801100d60144236835f08a2013c1ef804b089e4b8c19e8585002a21940c64015808e00fc0358457009e0f7c025844f00a211b41af845100224b8c19e83bf002a16141cd818706860c5c0154015a71e00542434051851e0324035804f0096161422783df051600fc22b84df008e0e6c0d48a8d28be131c0d7404b80d6013c1ef803f08ae0064023801100a24f0c07e81d5009611441cd807f08da0324046829d068a063a03fc01926960146035804f07be0144236835f0042114441f83f280a3013c02b404b86be032414583bf0095013e1b0806b00420fcc228809b2589006601f806b0516013c0288457089e07ec00c84cd00420fcc2f1809f0b09014603f92cd01020d84049828b06ce0084058803f00a2103a049c28b009e011c01f80af095a07ec2d480212b3a024a057c28b009e02bc157802106ce0ca406b40af855e020603f828b009e011c00894e90dd2582c0108715067a035c4c3859106be018a03fc0b7010201fc1b0804f007e12b415380ae816f011c0408379009e0abc233408181020a2c01f806b08ae0324058c019009501fe040806b051601240a6807f0042086c086849e810301ac1af839c80ff01fc023804f06e60abc095407f808e00fc035845706e6103a031c08101ad014601f828b0976134c962404f80a201ac1ce8021008e018c0278b370925013e027806b007e0a2c03f84570032027e1ac809b86ce0322049c56109a501fe0088063008e034c0ae8f2480c700440278051004201ac1458451092a0d9cb05840b067a5aaa027c0510042013c023807f00c637541f1407f808e01ac1e2803307ae09b40584063809e01ac023807f00c60f7a03fc047007e261c2b0817a80a300841b08277051601441af803f065600640fa405180d60d7c023828b08da083419f404f809e0d7c1b0802100ae0f5c2bc805080af01fc0234051807e0a2c0cb84bd034200649e6404f8042013c049805700a203da049c047007e0a2c1eb812305a606849014051809e011c01f805700a212f496a84ae80a30a2c028828b003206840884057807e0a2c205840f0ad200643ca404f80d600cc1b3806b008e015c0be8047007e0a2c4c3840f0ad200640884047808e0d7c26e80210936049c1b38047851611c4023836109ba0084a1c849a808f0084238849b0516086c00883ed007e12dc14e82712d5601ac23280110db20cf4b0585b301e6591c935403f806201ac008804d009e011c01f84650f822af201fc093007e027c04d84a2813f024c008804f00d6013404d846d050e11d204dc021013e0044027806b008e0a4c02680310516086c33e8359062a072ca724093807e01ac1af8093013602dc1ef837307c502de035835f0136024c008804f008e013405b844f25c6114205bc373050e04aa04dc011009e01ac0238293009a00c423287c10a1e1ba42a6409380d60d7c01f8047009e03cc1cd85850c9a026a023c0210022) (ReplayFast.packedGroup 6 0x1c0688297248e3e94043979b1caa18849fb8f92810f00ec14b877125621ccc3c2822303421dd2042c085000500de001802704c600dc042c177264a058201bc02704c636c4043802704ae3dd412e8f6f006e1ce495481f704c63ccc1218f87054603bc9804037810a009c1318db104ba3dbc01a8fa3205200dc09980899f1a4cfc062874725760a8a042c003004e3e8c09b82571eea09747b782631b62032c06a8f5d010a39fc0f787472b2a4c0458c94791e66071c0c08f871e923e841988d950ee21d6c3c581b4810f3e7c0a0808680a301444d7408581de0212043c15502a63d72040cfdd2dcd01fe03c8379158901de4a797150441014e0288994808f031405a80c7096a011a016c003067a14cc1ec9325026212e412f4015802e0062008c02101ae00440d68bcb000600146a78c6f155a04e45518deb06ce2872008c0211abe00546a781a118de035c49380111546086cb1482df2a060e6490182c304120dfc3c6860f0be217cc343401186ce004200acd5f0022005403b83bf07de0c9c0d68053005a355203bc92d07ba571c0cf40158022357c00a8077077e0d9c55194651aaa091c6af8c6f2c5219c46ad407781c201a61669252802b038406b8d4f01d60d42008c0d7143a004405280508023004450e4013ad923c02008c0092da2004486f8bca802306b42f181cf1cf62f9a004c009002201a40eb806316b2015c5a78013048e069c00a8b4f034e2d6412381ad222610548ed4013800600240318057169e00445ac86c7168e191c00186c7168e004c6ed870480d3002457a8063a8f2000a009d4710ac90046004800115ea004406b81dd00ae000c0008b4f002207bc0028b4715ea2b5459b8adf06be004c02681a70752005619d90a88027000400880d70ac607bc2e580bd1da900469728a8900250026008807725ca000c99286e90022234c034800915e22bb45758afd0cee069c2f8862e8013000c99280090336211caee400981f6004403b806924ce09bc031816703ae0054a8195dd0bda002451a407780d2035c0fd8d35050e05a4578406ba226071c0ce40118006015c034806b00ee004cb998fe9108a03fc90c8011067a21d42998235021d004e009800280ef17b4a1280e9001901ae03480d70ac601ac2668ae328262b0a035c70d1282035a034c00300d200840358077264a2bb203bc00315e21b1c57582db067a45ac299406b951201a401082f901ad01a60348021009a2b0c03580d703ba16a493d946b0cde0ee4568406b80061b1c9928acd00d6179c2d08b2b0ac901ae0019325159a131427a8ad106663a3a034d6570042035ca5785a100ca16cc031406580ca000a031c5e7030a17a2028c05100c603842d4802b24f9018e0019479176a01440708e7b07210146001947900a201665da802116460bf4449831680a3000c010807900b24c94544805100c62b14a6f8b1a80c7000c01080591512014438286cf264a1c2c096807903ae437cb9a8bad16c619dc0348063018a444c0b8406980f2236c5d5818900d1018e001932500f23a5c262963b00d1017e0019325016a13dca44405980b2017c03c81d721be045cb9a8b6300c601a61af8a4c80c7000c002951d1755017e010805f00f10166010807900b2017e9528ac480b3008402890df022e00840968057175a069c33b824702f1015e992800280a32c7c86f8bb0809f0bfc17e8b7080970ab4585404990fa0942016c02d0005011e53a825e807f046c0ad403395e22d64a098ad0806306540f7402b8ac6157407040298ac6168c85b40278e16000a00dc0030d8e001427e401980061c1437a800c802b0cf40ba8ca50f6e14ca009c0052a661bf2008c00328f217b4b9982c48007008400980030e1a00cc1af801109ba006c09340118022005400980030e1a0d7c048801903be1ba4290401980061c34009801100660054048837321ce4fb401440118026000c386835f0022006404384e11b120fec326825e80330054008801329ea00640098d93004e13f42b98367046607bc858402780263a1400a40198026005400c8010800700540098021004e22640014027802600cc1af845100360164969401b86ce004a00cc22d13c63292009c021002a004c00c802b096d0066009849b0022138400a84790006119400c80910206136c01f8049055d006605d801308e200641f684d9002211e400184650dd2126cb0b91e70b420d84174949b09b9006626c847900061194270808d002a004477f80f928be12141df84590032028419e4019802214e4089819102ba02840ba4013802a004400c833d008e004c04893ab0096006c07c8027032d006e01880150026024400d801100320cf49d5804b024612bc03b84ce8097012c00d80150026024402384a3094a0274b1d404b80360054009809100960f5c027819680970054009809100d1006e018801500260244023800300ae11b2009c0190062011c00180490026115c22783df03f61334a894013803200c40238049002612ec15780d680270064008826f0062011c00c804b002a0044089831b04224fb400982830006004405d801b07922caa024c011067a012400a892929c617fc2fe8145069e022c00d404b808e00c40088019002a012c04c85530ae60fa418281130ad6540c12a404b8062000c0848031000602ec0258283008e004400c801500a2)))) (q (q (ReplayFast.packedGroup 6 0x3e008825f0972003c22983d9020e1152007c01104be12e400282e9026a002c00c8021002e0034014801b001e009c0a8835f04e60ddc1ab91370039006e245801b19f900a6022972d0a71005e023800c8023002c00c8011097e011c09e84c3075e0364b6889d5034e00b48f191d703fe399a008c045002205d425c8063270a173400b80292772114a014c4b909fe4ee413d401789721164002835d00160064026816f0472272406c96d113aa59c44eb4011800a05cc03185cc80170d84002c0630022002c00880050ba21d1c3be8141002e015c1c684150825005e03e80050ac6004402b85d10e8e4cd43be803d00620c8c04491d8802300142e88011002e3624655833d04de14cc1ec802906ca00e49834029800a005c2e88cab0052015c4ab804904de044c0274049805a49ea014c011000a174400b8cab04de1de41c6806f067a01242994017800a0e3400b8029000a168c2d4833d04de0ba412f811311fa00e41b2804f811a013c18b403983d209ba014c38d000a00a41378779002e044c2b190b7202e078401c4029802200141c68b4100524244011860480532d0400285630052050c80b81e1022600e609c803916ba2e141b292d30101005e8488043010a1b4400b85328047112c03e401f8042008a008c0050ba2010c36880370a6a004c3bc8011001a016c03a9185016602d49c280c30d3e007a008c043006e004c3688533000a17441c68011002e021419181fb23b5021607291b0800b001443c80190bda021403288750ef2010c368808f8a66022e00b810e810b001443c80190bda010c03286d10ef214cc00b844b021d006600580570026010c03286d1003214ca005c03d00f900161c6800500162d04037c0430da214cc22280170491002e002838d0015008e2598b54802312d431b8d8d00dd002e02186d1006e14cc29a8013002e467c3bc8022800b004400280570bce0214032800b007a0062002c011071a015c2068005007a004c209808b270a216a002c0570a660cf43a38cab000a104a008c5ed079e17b41c683112dde024c054850f011e034c0088bcb00ba015c3788d4f288e3552047c5ed011d02a62f682e9011f057404740938b42024c637926f16f5024e09585a129a22cdc5e540498c0a158c02a805b00ea111c0244091940a2754ad889d2811f42440d2403f83c200fa03ed6d3008501ae27a962d011e0eba016c0210cfe1594016866f0cfe01f4048866514ae086c0fa9537077e01ac5d7409180062f3a03ec02d0cfe19dc5ef406b831614ea016c02d0cfe0a12033c70d0066035c09c8379289e15744d094af0b4216cc0b18121071a400a016c06b00fa18b431286e70c42019c38783310aaa1424016850f0122403cb8a91de80cf0bf4373833700ce151c38a406780ce17c44fa406981d601a2016c50f0a1601e4137802d0ef2024c8ed853f201d024e2a4853d2031019e33f806b18e601ac33b867f00cd01ae17e86e72a3e18a49e082650d99019e0018c828093442c8d391b121b6452c8cd86272f361aac024403d80ca0f6402b803d082e17249a785e70e8d00f61ec8531007a112c03180e9019a019c0d1806a80cf01340334027a476009a047d54b004d01d612d802680b7098c013405584c2009a01ec019009a0f6402e803d291603c4776817e807b00641ec804d007a016c22a403d804e006402683d900ba00f412b80ef019a018c94f805729163bb4021937d0da6007c067802106be0d6c1b080a928a500f600c804d07b237ec02e929f00ae018ca4580f1002e3bb406681d3007a139c27a81ef2b2a0d84049812506ce1a841a6894b011e0a248ce403d80861b4c77680f10042015c0318697019a4a7c0d18e1101524d5c1279549003d006602a8021015a00641f7924100ae02bc0068075007a02aa057c05705d23bb400640ad832a57da00cc05724820064006406b83de01ac2f340198032490429880f10916005c77680cd014a05d200cd241004214c467e86fd032a05d400c80750157005c052c1d301c608040524019a4820062003c007015608c40ff8dae815736d41018f98803b00746b240a7aa6e035a018c26f00620ba2052d1cf23be160c82f40a18dd2142c2d4854e813302646a5409f975a046c566409d86ce2a4204dcbdd285e2d3a04ccc7517a2504c6b840979126028c1bc8299023201e204ac9b50829002600489a081275b349804091a47e4d34177408f82761a6420b801f871a007a045c08f011607141038e4a811f393c8cc8201234d02360408fdb15e9022e72882032335007e2098957003e448a044c5a30b660042042c4bf000b105c99a8f2a80070014001407385d6000a02ec6c700050116a99800280871c1400140378dea000a003cfa30006010c0228f93006e001c223853700563e7a01bc0451f26010c6d8803703c6022201bc0031b6201740228f93008600dc7be805728f23a5c24e84c10e8e26d47d28f5d1f0e1a9c0394045808a3e7a021cf9f00863e4c022c5450a823cccb8a8fa08087000c0428007264a009c12d8f7504c23dbc0fb8fa309724b247cd8f8d0c160e94021808b0ee21da4399823d044611e4489828f0089022e0018085264a009c12d8f7504c23dbc0fb8fa328f200dca768fa50f3213046c88f3304863e1c16b80c32675001e013825b1eea09847b781f7006e3df41598fa3292a) (q (ReplayFast.packedGroup 5 0x14006800b00c6025c1b0808c801b003c0069095002300142ae8078801b018c00880430da200340078057003226d4067933b003500360028b59001a2c7a00dc1412d2a050409c8feb0d4e406a00cc00f00220504731400f800a00440058063001e035c00d80192826224a00cc01b28262cdc009c36115bd003e005811300c6015c009800f02c624c2009c00511262544b229534801f003c038807500aa010c36786d3287a017c02b80630016044c2f485ed075a106ca4c92a7039a04142248083033a0ef4129816b005e083c14082d100f6004c5a5400f800a0044031800b0032003c09c802314022d6400e926f006e16842d985eb00ee0d8400f4023800a018c005802311262bd479d83671489008e0088019001e5914937401f871a007c7de90072002053c0f58dc324463ffa007c0110282015c031801d001e2d3c1238139034e401c04a900e801f018c0088057003a211c02b8205028204e4007401d96b22d2c016928e8033035c031801903c2006e9668af48033001464a80d700c600cc06b81cf0bc500460088a3515a23cec55f4011801600141b380a280170014010800b00c6159400c80110dd243a42008b1e803343a4002807f1645005e002804a8027015c5a78aed00262b3200ac02102722afa009c7c505be537c51f4011800a43a4591400f8c4200b412381a7203a4fdc807400d80ce2bc2005d0e92852002400292d316c50026002836100a1001602b8019000a17b40228533244601943bc808a800b0024006800b00b60012005c045065d0016006800900aa525400784150016001400989d50022069c8708f1b22a20a5c1af8376802700340048055292a003c20a8019002a005c833907d214a3b4c03a8012802f00340048055292a003c20a8019000a0d041188ecf20ca41ec960803b052e1aac03a906f048a0acc0fb82b121aa3adc923907708f2428c32d90aa802b00340048055292a003c20a8019215242048358ed900ea41d40d38060802741c415981f7010e1a12008c2470752276400189d2801f00240068045016a216c0124009808a003402d8533077e018c011805d00160064002800f002200541af80130122002200ac35d000900260048099135a262c52c8e7b153d004e0058045001a003c008806300b6008c02e801913aa281455780092d560262008c0630d2d003e02d80230d7d0036010800f008a001403193630a6a32ac00683612bed003600880130022003c0228533001a005400d80a48023003c02280050a6614d41ec80111d2e1154062879906c2099c35b8063008626d436980450a6600141af835b1c3230947d540118032011429a8779011d) (ReplayFast.packedGroup 4 0x3c009801580f2001c076401380161bbc2858139034e1542005c009001600140008bb5005a1b9c028871306c2323a005d5370005001e01695dc8007001c1b0800900023324001801a800f001400a800301ae07840098af900a607bc09680071ec614bc0f885e2800f001400a800301ae07840048001012e0e6a001c0050012000c00981ad003e014c0038017003a002c0d9401d800a14bc0294007800a007c096801d0012000400980152baa13bcac083db0cde016c91f800711265774051401f80124b941b080050012000c009801707ee06b4000808d071a464200ec367000a002488480530006004c00b88068027001400a80090002006400d8b2315aa513c59b80131349006e002801501ae0784015961e803301cc0044015802a006c0078aeb0032015c17340198be20ea430640158032035c0318af500ae002400a8011151201ac27a85e706c2490cb8a80812005006e002801901ae003c5758079079a2b8c9728008803300240008af5000a01e42b780150141003e0018008801b001402c400b8a160b3416a400980420014005800d0236018c0048bb5112601e459b836118250026002800d0016046c03c800912362ec2004c00500120034005811b00f2015c48d80052ae6027a004c005001a002c08d807900c6219c1bc8008801b))) (q (ReplayFast.packedGroup 3 0x8400780570016018c003801100260034001820d0029002e0018007001650bc5e64005800a010200dc00501c1005e0028078802b00145d64013800a3452008c0051a45002e075800a801b001403c80070006015ca178b7e80170d4400140078006002c008801300d200140048001000e2ab404e800c80270014004801300e600aa003c005000e01e2009c00b0006005c00280090006002c17e800100f2001c0069427000a00041b0886680230014005800f0006004c0088015002f046c37782fd0a1604e40ac8157284e03042a7855101aa102419c873d205200d4af14011800a0044003855d01d9004e0d680050016) (q (ReplayFast.packedGroup 2 0x160368057000a007400440058026001400780150042005e053800e802b16a40108e910019003e00b801b28260052002c0130042000c00f80630022003c0029626801f000c007806306ce2acc10d92c506c230ba007c00f00c6359a00fc0630012007402b91ea803b002c02b84f502c1004e01080068017) (ReplayFast.packedGroup 1 0x15c0098021001600640008063002e0044010809a80030084002800d000600042b7803e8003000401080028003174418880070012000402b800f0021)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37475 : (runProg 6 (evenMask 217) (s37475,get4 s37475 0) p37475).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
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
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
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
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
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
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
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
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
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
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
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
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h43 h46 h54 h58 h61 h64 h76 h84 h91 h94 h96 h107 h108 h110 h116 h117 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s37475 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4196 u91 91),Z7258,(R u1 Z3 1)⟩,⟨(R u65 Z845 65),Z5018,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1764,Z5525,Z1764,Z1764⟩,⟨(R u121 Z2547 121),Z6799,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4362 u91 91),(R Z7442 u116 116),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1050,(R Z5264 u117 117),Z1050,Z1050⟩,⟨Z1937,(R Z5646 u96 96),Z1937,Z1937⟩,⟨Z2839,Z6887,Z2839,Z2839⟩⟩,⟨⟨(R u65 Z418 65),Z4628,(R Z7594 u28 28),(R u65 Z418 65)⟩,⟨(R u57 Z1244 57),(R Z5359 u117 117),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2079,Z5763,Z2079,Z2079⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R Z6990 u116 116),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z652,Z4929,(R (R Z7763 u28 28) u108 108),Z652⟩,⟨Z1568,(R (R Z5440 u91 91) u96 96),Z1568,Z1568⟩,⟨Z2306,(R Z5871 u117 117),Z2306,Z2306⟩,⟨Z3545,(R Z7128 u28 28),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4252,Z7295,(R u65 Z27 65)⟩,⟨(R Z885 u20 20),(R Z5043 u117 117),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1822,Z5571,Z1822,Z1822⟩,⟨Z2613,Z6822,Z2613,Z2613⟩⟩,⟨⟨Z295,Z4416,(R Z7466 u116 116),Z295⟩,⟨Z1103,Z5296,Z1103,Z1103⟩,⟨(R u7 Z1984 7),Z5671,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2877 u117 117),Z6903,(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨Z476,Z4665,(R Z7629 u108 108),Z476⟩,⟨(R u94 Z1320 94),Z5380,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2136,Z5781,Z2136,Z2136⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7031 u108 108),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z689,Z4949,Z7781,Z689⟩,⟨Z1659,(R (R Z5460 u91 91) u117 117),Z1659,Z1659⟩,⟨Z2401,Z6730,Z2401,Z2401⟩,⟨Z3663,Z7164,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4295,Z7334,(R u1 Z44 1)⟩,⟨Z932,(R Z5204 u117 117),Z932,Z932⟩,⟨Z1838,(R Z5593 u96 96),Z1838,Z1838⟩,⟨(R Z2662 u116 116),(R Z6843 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4462 u96 96),Z7503,(R u71 Z329 71)⟩,⟨(R u7 Z1148 7),(R Z5315 u91 91),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2022 71),Z5700,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2939 57),(R Z6930 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),Z4692,Z7672,(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨Z1447,(R Z5404 u117 117),Z1447,Z1447⟩,⟨(R u43 Z2194 43),Z5835,(R u43 Z2194 43),(R u43 Z2194 43)⟩,⟨Z3372,Z7056,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z733 71),(R Z4966 u96 96),(R Z7806 u116 116),(R u71 Z733 71)⟩,⟨Z1717,(R Z5487 u91 91),Z1717,Z1717⟩,⟨Z2441,(R Z6754 u28 28),Z2441,Z2441⟩,⟨Z3825,Z7197,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4323 u91 91),(R (R Z7393 u108 108) u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1010 84),Z5228,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1885,(R Z5629 u96 96),Z1885,Z1885⟩,⟨Z2731,(R Z6865 u108 108),Z2731,Z2731⟩⟩,⟨⟨(R u71 Z361 71),Z4544,(R Z7550 u116 116),(R u71 Z361 71)⟩,⟨Z1198,(R Z5340 u96 96),Z1198,Z1198⟩,⟨Z2058,(R Z5734 u117 117),Z2058,Z2058⟩,⟨(R u57 Z3020 57),(R Z6955 u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z620,(R Z4718 u117 117),(R Z7736 u28 28),Z620⟩,⟨(R u126 (R u94 Z1536 94) 126),(R Z5420 u91 91),(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨(R u43 Z2248 43),Z5852,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3447,Z7079,Z3447,Z3447⟩⟩,⟨⟨(R u12 Z777 12),Z4995,Z7831,(R u12 Z777 12)⟩,⟨Z1746,(R (R Z5504 u91 91) u117 117),Z1746,Z1746⟩,⟨(R (R Z2479 u64 64) u176 176),Z6772,(R (R Z2479 u64 64) u176 176),(R (R Z2479 u64 64) u176 176)⟩,⟨Z4084,Z7232,Z4084,Z4084⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4215,(R Z7270 u116 116),(R u1 Z13 1)⟩,⟨(R u65 Z853 65),Z5030,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u43 Z1782 43),Z5536,(R u43 Z1782 43),(R u43 Z1782 43)⟩,⟨Z2564,Z6806,Z2564,Z2564⟩⟩,⟨⟨Z247,(R Z4368 u91 91),(R Z7447 u28 28),Z247⟩,⟨(R Z1073 u117 117),Z5271,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R Z5651 u96 96),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨Z2856,(R Z6891 u28 28),Z2856,Z2856⟩⟩,⟨⟨(R u65 Z427 65),Z4640,Z7599,(R u65 Z427 65)⟩,⟨(R u121 Z1271 121),Z5363,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2083,Z5768,Z2083,Z2083⟩,⟨(R (R (R Z3120 u108 108) u122 122) u128 128),Z7002,(R (R (R Z3120 u108 108) u122 122) u128 128),(R (R (R Z3120 u108 108) u122 122) u128 128)⟩⟩,⟨⟨Z663,(R Z4933 u117 117),(R Z7767 u28 28),Z663⟩,⟨Z1595,(R Z5444 u91 91),Z1595,Z1595⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z6715,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3551,(R Z7141 u108 108),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4264 u96 96),Z7300,(R u65 Z31 65)⟩,⟨(R u84 Z892 84),Z5049,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1826,Z5576,Z1826,Z1826⟩,⟨Z2626,(R Z6829 u28 28),Z2626,Z2626⟩⟩,⟨⟨(R u7 Z305 7),(R Z4430 u96 96),(R Z7472 u116 116),(R u7 Z305 7)⟩,⟨Z1114,Z5300,Z1114,Z1114⟩,⟨(R u7 Z1992 7),Z5687,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2888,Z6916,Z2888,Z2888⟩⟩,⟨⟨(R Z487 u76 76),Z4670,Z7636,(R Z487 u76 76)⟩,⟨Z1328,Z5392,Z1328,Z1328⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z5786,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3318,Z7039,Z3318,Z3318⟩⟩,⟨⟨(R Z700 u110 110),(R (R Z4953 u91 91) u96 96),Z7788,(R Z700 u110 110)⟩,⟨(R u1 Z1677 1),(R Z5466 u91 91),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u43 Z2407 43),Z6735,(R u43 Z2407 43),(R u43 Z2407 43)⟩,⟨Z3689,(R (R Z7168 u108 108) u116 116),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4302,Z7340,(R u65 Z64 65)⟩,⟨(R u84 Z944 84),(R (R Z5209 u91 91) u96 96),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1851,(R Z5597 u96 96),Z1851,Z1851⟩,⟨Z2668,(R Z6847 u28 28),Z2668,Z2668⟩⟩,⟨⟨(R u71 Z333 71),(R Z4467 u96 96),(R Z7510 u116 116),(R u71 Z333 71)⟩,⟨(R u71 Z1163 71),(R Z5320 u91 91),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2035,(R Z5704 u117 117),Z2035,Z2035⟩,⟨(R u57 Z2946 57),(R Z6936 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u12 Z551 12),Z4699,Z7699,(R u12 Z551 12)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z5408 u117 117),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u43 Z2204 43),(R Z5839 u117 117),(R u43 Z2204 43),(R u43 Z2204 43)⟩,⟨Z3378,Z7063,Z3378,Z3378⟩⟩,⟨⟨(R u71 Z742 71),Z4978,(R Z7812 u108 108),(R u71 Z742 71)⟩,⟨Z1726,(R Z5492 u91 91),Z1726,Z1726⟩,⟨(R Z2450 u107 107),Z6759,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3955,Z7203,Z3955,Z3955⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4342 u91 91),(R Z7407 u108 108),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5237 u96 96),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1899,(R (R Z5634 u96 96) u117 117),Z1899,Z1899⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z6870 u108 108),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z365 71),Z4562,Z7572,(R u71 Z365 71)⟩,⟨(R Z1207 u20 20),(R Z5345 u96 96),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2064,(R Z5739 u117 117),Z2064,Z2064⟩,⟨(R u57 (R u43 Z3030 43) 57),Z6965,(R u57 (R u43 Z3030 43) 57),(R u57 (R u43 Z3030 43) 57)⟩⟩,⟨⟨Z629,Z4724,(R Z7740 u28 28),Z629⟩,⟨(R (R u94 Z1547 94) u96 96),(R Z5425 u91 91),(R (R u94 Z1547 94) u96 96),(R (R u94 Z1547 94) u96 96)⟩,⟨(R u43 (R u12 Z2252 12) 43),(R Z5857 u117 117),(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,⟨Z3489,Z7084,Z3489,Z3489⟩⟩,⟨⟨Z799,Z5000,(R Z7842 u116 116),Z799⟩,⟨Z1752,(R Z5508 u91 91),Z1752,Z1752⟩,⟨(R (R (R Z2503 u108 108) u110 110) u128 128),Z6782,(R (R (R Z2503 u108 108) u110 110) u128 128),(R (R (R Z2503 u108 108) u110 110) u128 128)⟩,⟨Z4102,Z7242,Z4102,Z4102⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4235,Z7277,(R u1 Z18 1)⟩,⟨Z864,Z5034,Z864,Z864⟩,⟨Z1814,Z5549,Z1814,Z1814⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z6812,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z269,Z4375,Z7456,Z269⟩,⟨Z1077,Z5276,Z1077,Z1077⟩,⟨Z1963,Z5660,Z1963,Z1963⟩,⟨Z2860,Z6895,Z2860,Z2860⟩⟩,⟨⟨Z436,Z4646,Z7604,Z436⟩,⟨Z1288,Z5371,Z1288,Z1288⟩,⟨(R u57 (R u43 Z2097 43) 57),Z5772,(R u57 (R u43 Z2097 43) 57),(R u57 (R u43 Z2097 43) 57)⟩,⟨(R (R (R Z3232 u61 61) u64 64) u191 191),(R Z7007 u116 116),(R (R (R Z3232 u61 61) u64 64) u191 191),(R (R (R Z3232 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z4939 u96 96),(R Z7772 u108 108),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R Z1603 u96 96),(R Z5449 u91 91),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2334,Z6719,Z2334,Z2334⟩,⟨Z3635,(R Z7150 u116 116),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z35,Z4271,Z7320,Z35⟩,⟨(R u84 Z902 84),Z5054,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1830,(R Z5582 u117 117),Z1830,Z1830⟩,⟨(R Z2635 u179 179),Z6834,(R Z2635 u179 179),(R Z2635 u179 179)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4446 u96 96),(R Z7479 u108 108),(R u71 Z320 71)⟩,⟨(R u7 Z1132 7),Z5305,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2007 71),Z5692,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),Z6921,(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z491,Z4676,(R (R Z7648 u28 28) u108 108),Z491⟩,⟨Z1358,Z5396,Z1358,Z1358⟩,⟨Z2171,Z5820,Z2171,Z2171⟩,⟨Z3323,Z7047,Z3323,Z3323⟩⟩,⟨⟨(R u7 Z713 7),(R Z4958 u91 91),(R (R Z7792 u108 108) u116 116),(R u7 Z713 7)⟩,⟨(R u65 Z1695 65),(R Z5470 u91 91),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u43 Z2412 43),Z6743,(R u43 Z2412 43),(R u43 Z2412 43)⟩,⟨Z3756,Z7176,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4308,(R (R Z7358 u28 28) u108 108),(R u65 Z68 65)⟩,⟨(R u84 Z997 84),(R Z5215 u91 91),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1867 u116 116),(R Z5611 u96 96),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2674,(R Z6852 u108 108),Z2674,Z2674⟩⟩,⟨⟨(R u7 Z337 7),Z4494,Z7516,(R u7 Z337 7)⟩,⟨(R u71 Z1171 71),(R Z5324 u91 91),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2044,Z5711,Z2044,Z2044⟩,⟨(R u121 Z2956 121),Z6940,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u12 Z559 12),Z4704,(R Z7716 u116 116),(R u12 Z559 12)⟩,⟨(R u94 Z1475 94),(R Z5412 u117 117),(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨(R (R u43 Z2213 43) u171 171),(R Z5843 u117 117),(R (R u43 Z2213 43) u171 171),(R (R u43 Z2213 43) u171 171)⟩,⟨Z3385,Z7070,Z3385,Z3385⟩⟩,⟨⟨(R u71 Z749 71),(R Z4984 u96 96),Z7822,(R u71 Z749 71)⟩,⟨Z1731,(R Z5496 u91 91),Z1731,Z1731⟩,⟨Z2454,Z6763,Z2454,Z2454⟩,⟨Z4056,(R Z7217 u28 28),Z4056,Z4056⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4350 u91 91),Z7418,(R u84 Z183 84)⟩,⟨Z1023,(R Z5246 u96 96),Z1023,Z1023⟩,⟨(R Z1920 u117 117),(R Z5638 u96 96),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2826,(R Z6878 u108 108),Z2826,Z2826⟩⟩,⟨⟨(R u71 Z369 71),(R Z4574 u117 117),Z7579,(R u71 Z369 71)⟩,⟨(R u84 Z1220 84),(R Z5349 u96 96),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2071,(R Z5743 u117 117),Z2071,Z2071⟩,⟨(R u57 (R u43 Z3034 43) 57),Z6975,(R u57 (R u43 Z3034 43) 57),(R u57 (R u43 Z3034 43) 57)⟩⟩,⟨⟨Z638,Z4729,(R (R Z7750 u28 28) u108 108),Z638⟩,⟨Z1556,(R Z5430 u91 91),Z1556,Z1556⟩,⟨Z2256,Z5861,Z2256,Z2256⟩,⟨Z3500,Z7092,Z3500,Z3500⟩⟩,⟨⟨(R Z808 u96 96),(R Z5008 u117 117),(R (R Z7851 u108 108) u116 116),(R Z808 u96 96)⟩,⟨Z1756,(R Z5513 u96 96),Z1756,Z1756⟩,⟨(R u57 Z2509 57),Z6786,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z4111,(R Z7248 u28 28),Z4111,Z4111⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4245,(R (R Z7288 u108 108) u116 116),(R u65 Z22 65)⟩,⟨Z881,Z5039,Z881,Z881⟩,⟨Z1818,Z5566,Z1818,Z1818⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),Z6817,(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩⟩,⟨⟨Z289,Z4404,Z7461,Z289⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5292,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R (R Z1975 u110 110) u118 118),Z5667,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R Z2873 u117 117),(R Z6899 u116 116),(R Z2873 u117 117),(R Z2873 u117 117)⟩⟩,⟨⟨(R u12 Z453 12),Z4654,Z7617,(R u12 Z453 12)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5376,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R u121 Z2119 121),Z5776,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3254,Z7019,Z3254,Z3254⟩⟩,⟨⟨(R u94 Z681 94),Z4945,Z7777,(R u94 Z681 94)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z5453 u91 91),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6724,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3645,(R Z7156 u116 116),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4286,Z7325,(R u1 Z40 1)⟩,⟨(R u84 Z906 84),Z5198,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1834,(R Z5588 u96 96),Z1834,Z1834⟩,⟨Z2657,Z6838,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4455 u96 96) u117 117),(R (R Z7484 u108 108) u116 116),(R u71 Z325 71)⟩,⟨(R u7 Z1141 7),Z5310,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2016 71),Z5696,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),Z6925,(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u43 (R u12 Z503 12) 43),Z4686,Z7655,(R u43 (R u12 Z503 12) 43)⟩,⟨(R (R Z1365 u28 28) u155 155),Z5400,(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨(R (R Z2187 u110 110) u122 122),Z5827,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3351,(R Z7051 u116 116),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4962 u91 91) u117 117),(R Z7796 u116 116),(R u7 Z720 7)⟩,⟨(R u65 Z1703 65),(R Z5482 u91 91),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2430,Z6749,Z2430,Z2430⟩,⟨Z3818,Z7185,Z3818,Z3818⟩⟩⟩,⟨⟨⟨Z87,(R (R Z4319 u91 91) u96 96),(R Z7368 u116 116),Z87⟩,⟨(R u84 Z1002 84),(R Z5219 u91 91),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1871,(R Z5615 u96 96),Z1871,Z1871⟩,⟨Z2683,(R Z6859 u108 108),Z2683,Z2683⟩⟩,⟨⟨(R u7 Z341 7),Z4510,(R Z7524 u28 28),(R u7 Z341 7)⟩,⟨Z1182,Z5333,Z1182,Z1182⟩,⟨Z2052,Z5715,Z2052,Z2052⟩,⟨(R u121 Z2963 121),(R Z6944 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R (R u12 Z570 12) u28 28) u140 140),(R Z4711 u117 117),(R Z7729 u108 108),(R (R (R u12 Z570 12) u28 28) u140 140)⟩,⟨Z1487,Z5416,Z1487,Z1487⟩,⟨(R u43 Z2244 43),(R Z5848 u117 117),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3441,Z7075,Z3441,Z3441⟩⟩,⟨⟨(R u12 Z771 12),(R Z4988 u96 96),(R Z7827 u108 108),(R u12 Z771 12)⟩,⟨Z1740,(R Z5500 u91 91),Z1740,Z1740⟩,⟨Z2472,Z6767,Z2472,Z2472⟩,⟨(R Z4064 u91 91),(R Z7225 u116 116),(R Z4064 u91 91),(R Z4064 u91 91)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4356 u91 91) u117 117),(R Z7430 u108 108),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1041,Z5257,Z1041,Z1041⟩,⟨Z1924,(R Z5642 u96 96),Z1924,Z1924⟩,⟨Z2831,(R Z6883 u116 116),Z2831,Z2831⟩⟩,⟨⟨(R u1 Z396 1),Z4582,(R Z7590 u28 28),(R u1 Z396 1)⟩,⟨(R Z1232 u96 96),Z5353,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2075,Z5750,Z2075,Z2075⟩,⟨(R (R Z3069 u91 91) u107 107),(R Z6980 u116 116),(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩⟩,⟨⟨Z647,(R Z4924 u96 96),(R (R Z7755 u28 28) u108 108),Z647⟩,⟨Z1560,(R (R Z5435 u91 91) u96 96),Z1560,Z1560⟩,⟨(R u12 Z2260 12),Z5866,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3519,Z7107,Z3519,Z3519⟩⟩,⟨⟨(R u1 Z817 1),Z5014,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1760,(R Z5518 u96 96),Z1760,Z1760⟩,⟨(R u57 Z2518 57),Z6793,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z4119,(R Z7254 u28 28),Z4119,Z4119⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4200,(R Z7261 u108 108),(R u1 Z5 1)⟩,⟨(R u65 Z847 65),Z5019,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1765,Z5527,Z1765,Z1765⟩,⟨(R u121 Z2548 121),(R Z6802 u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4364 u91 91),Z7443,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1060,Z5266,Z1060,Z1060⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R Z5647 u96 96) u117 117),(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨Z2848,Z6888,Z2848,Z2848⟩⟩,⟨⟨(R u65 Z421 65),Z4631,(R (R Z7595 u28 28) u116 116),(R u65 Z421 65)⟩,⟨(R u57 Z1245 57),Z5360,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2080,Z5765,Z2080,Z2080⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R Z6992 u28 28),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z653,Z4930,(R (R (R Z7764 u28 28) u108 108) u116 116),Z653⟩,⟨Z1569,(R (R Z5441 u91 91) u96 96),Z1569,Z1569⟩,⟨Z2310,Z5872,Z2310,Z2310⟩,⟨Z3546,(R Z7130 u28 28),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4255 u91 91),(R Z7297 u28 28),(R u65 Z28 65)⟩,⟨(R Z887 u20 20),Z5045,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1823,Z5572,Z1823,Z1823⟩,⟨Z2619,Z6823,Z2619,Z2619⟩⟩,⟨⟨Z296,Z4419,Z7468,Z296⟩,⟨(R u94 Z1104 94),Z5297,(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨(R u7 Z1986 7),Z5681,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2878,Z6905,Z2878,Z2878⟩⟩,⟨⟨Z484,Z4666,(R Z7630 u116 116),Z484⟩,⟨Z1322,Z5381,Z1322,Z1322⟩,⟨Z2140,Z5782,Z2140,Z2140⟩,⟨(R (R Z3260 u125 125) u128 128),Z7035,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u94 Z690 94),Z4950,(R Z7783 u108 108),(R u94 Z690 94)⟩,⟨(R u1 Z1663 1),(R Z5461 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u43 Z2402 43),Z6731,(R u43 Z2402 43),(R u43 Z2402 43)⟩,⟨Z3665,(R Z7165 u116 116),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4296,Z7336,(R u1 Z45 1)⟩,⟨(R Z938 u20 20),Z5206,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1839 u164 164),(R (R Z5594 u96 96) u117 117),(R Z1839 u164 164),(R Z1839 u164 164)⟩,⟨(R Z2663 u116 116),(R (R Z6844 u28 28) u108 108),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4463 u96 96),Z7505,(R u71 Z330 71)⟩,⟨(R u7 Z1149 7),(R Z5316 u91 91),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2023 71),Z5701,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2940 57),Z6931,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u12 Z547 12),(R Z4695 u117 117),(R (R Z7683 u108 108) u116 116),(R u12 Z547 12)⟩,⟨Z1459,Z5405,Z1459,Z1459⟩,⟨(R u43 Z2196 43),Z5836,(R u43 Z2196 43),(R u43 Z2196 43)⟩,⟨Z3373,(R Z7058 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z736 71),Z4971,(R Z7808 u108 108),(R u71 Z736 71)⟩,⟨Z1718,(R Z5488 u91 91),Z1718,Z1718⟩,⟨Z2443,Z6755,Z2443,Z2443⟩,⟨Z3854,(R Z7198 u108 108),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4328 u91 91),Z7396,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1013 84),Z5233,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1888,(R Z5630 u96 96),Z1888,Z1888⟩,⟨Z2735,Z6866,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z362 71),Z4545,(R Z7568 u28 28),(R u71 Z362 71)⟩,⟨Z1202,(R Z5341 u96 96),Z1202,Z1202⟩,⟨Z2059,Z5736,Z2059,Z2059⟩,⟨(R u57 (R u43 Z3021 43) 57),(R Z6957 u116 116),(R u57 (R u43 Z3021 43) 57),(R u57 (R u43 Z3021 43) 57)⟩⟩,⟨⟨Z621,(R Z4719 u117 117),(R (R Z7737 u28 28) u108 108),Z621⟩,⟨(R u126 (R u94 Z1544 94) 126),(R Z5421 u91 91),(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨(R u43 (R u12 Z2249 12) 43),Z5854,(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,⟨Z3449,(R Z7080 u116 116),Z3449,Z3449⟩⟩,⟨⟨Z778,Z4996,(R Z7832 u116 116),Z778⟩,⟨Z1749,(R (R Z5505 u91 91) u117 117),Z1749,Z1749⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),(R Z6775 u108 108),(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩,⟨Z4095,(R Z7234 u108 108),Z4095,Z4095⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4216,Z7272,(R u1 Z14 1)⟩,⟨(R u65 Z854 65),Z5031,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1788,Z5540,Z1788,Z1788⟩,⟨Z2576,(R Z6808 u28 28),Z2576,Z2576⟩⟩,⟨⟨Z265,(R Z4371 u96 96),(R (R Z7449 u28 28) u108 108),Z265⟩,⟨(R Z1074 u117 117),Z5272,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1951,(R Z5652 u96 96),Z1951,Z1951⟩,⟨Z2857,Z6892,Z2857,Z2857⟩⟩,⟨⟨(R u65 Z428 65),Z4641,(R Z7601 u108 108),(R u65 Z428 65)⟩,⟨(R u121 Z1279 121),Z5367,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 (R u43 Z2086 43) 57),Z5769,(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨(R (R (R (R Z3123 u108 108) u116 116) u122 122) u128 128),Z7003,(R (R (R (R Z3123 u108 108) u116 116) u122 122) u128 128),(R (R (R (R Z3123 u108 108) u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R (R Z673 u30 30) u142 142),Z4934,(R (R Z7768 u28 28) u116 116),(R (R Z673 u30 30) u142 142)⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z5446 u91 91),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z6716,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3609,Z7142,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4266,Z7301,(R u65 Z32 65)⟩,⟨(R u84 Z894 84),Z5050,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1827,Z5578,Z1827,Z1827⟩,⟨Z2629,Z6830,Z2629,Z2629⟩⟩,⟨⟨(R u7 Z317 7),(R Z4440 u96 96),Z7473,(R u7 Z317 7)⟩,⟨(R u94 Z1119 94),Z5301,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R u7 Z1995 7),(R Z5689 u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2897,Z6917,Z2897,Z2897⟩⟩,⟨⟨(R Z488 u76 76),Z4671,(R Z7639 u108 108),(R Z488 u76 76)⟩,⟨(R u94 Z1331 94),(R Z5393 u117 117),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z5788,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3319,Z7041,Z3319,Z3319⟩⟩,⟨⟨Z705,(R Z4954 u91 91),(R Z7789 u116 116),Z705⟩,⟨(R u65 Z1689 65),(R Z5467 u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u43 Z2408 43),(R Z6738 u28 28),(R u43 Z2408 43),(R u43 Z2408 43)⟩,⟨Z3690,(R Z7169 u108 108),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4303,Z7342,(R u65 Z65 65)⟩,⟨(R u84 Z947 84),(R Z5210 u91 91),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1857,(R Z5598 u96 96),Z1857,Z1857⟩,⟨Z2669,Z6849,Z2669,Z2669⟩⟩,⟨⟨Z334,(R Z4468 u96 96),(R Z7512 u28 28),Z334⟩,⟨(R u71 Z1165 71),(R Z5321 u91 91),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2036,Z5705,Z2036,Z2036⟩,⟨(R u57 Z2947 57),Z6937,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u12 Z553 12),Z4700,(R Z7701 u108 108),(R u12 Z553 12)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z5409,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R u43 Z2207 43),Z5840,(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨Z3380,(R Z7064 u108 108),Z3380,Z3380⟩⟩,⟨⟨(R u71 Z745 71),(R Z4979 u96 96),(R (R Z7813 u108 108) u116 116),(R u71 Z745 71)⟩,⟨Z1728,(R Z5493 u91 91),Z1728,Z1728⟩,⟨Z2451,(R Z6760 u108 108),Z2451,Z2451⟩,⟨Z3966,Z7204,Z3966,Z3966⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4343 u91 91),(R Z7409 u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5239 u96 96),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1902,(R Z5635 u96 96),Z1902,Z1902⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z6872 u116 116),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z366 71),Z4565,Z7575,(R u71 Z366 71)⟩,⟨(R u84 Z1209 84),(R Z5346 u96 96),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2067,Z5740,Z2067,Z2067⟩,⟨(R u57 Z3031 57),Z6968,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z632,Z4726,(R (R Z7744 u28 28) u108 108),Z632⟩,⟨Z1553,(R Z5426 u91 91),Z1553,Z1553⟩,⟨Z2253,(R Z5858 u117 117),Z2253,Z2253⟩,⟨Z3491,Z7087,Z3491,Z3491⟩⟩,⟨⟨(R (R Z805 u76 76) u96 96),Z5001,(R (R Z7844 u108 108) u116 116),(R (R Z805 u76 76) u96 96)⟩,⟨Z1753,(R Z5509 u96 96),Z1753,Z1753⟩,⟨(R (R Z2504 u110 110) u128 128),(R Z6783 u28 28),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z4103,(R Z7244 u108 108),Z4103,Z4103⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4236,(R Z7279 u108 108),(R u65 Z19 65)⟩,⟨Z869,Z5036,Z869,Z869⟩,⟨(R Z1815 u107 107),Z5550,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),(R Z6814 u108 108),(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z270,Z4392,(R Z7457 u108 108),Z270⟩,⟨Z1079,Z5287,Z1079,Z1079⟩,⟨(R (R Z1971 u110 110) u118 118),Z5661,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2868,Z6896,Z2868,Z2868⟩⟩,⟨⟨Z440,Z4648,Z7612,Z440⟩,⟨(R (R (R Z1309 u28 28) u30 30) u154 154),Z5372,(R (R (R Z1309 u28 28) u30 30) u154 154),(R (R (R Z1309 u28 28) u30 30) u154 154)⟩,⟨(R u57 (R u43 Z2099 43) 57),Z5773,(R u57 (R u43 Z2099 43) 57),(R u57 (R u43 Z2099 43) 57)⟩,⟨(R (R (R Z3233 u61 61) u64 64) u191 191),Z7008,(R (R (R Z3233 u61 61) u64 64) u191 191),(R (R (R Z3233 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z4941,Z7773,(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R (R Z1604 u91 91) u96 96),(R (R Z5450 u91 91) u117 117),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2336,Z6720,Z2336,Z2336⟩,⟨Z3641,Z7153,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4272,Z7321,(R u1 Z36 1)⟩,⟨(R u84 Z903 84),Z5056,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1831,Z5584,Z1831,Z1831⟩,⟨(R Z2639 u179 179),(R Z6835 u108 108),(R Z2639 u179 179),(R Z2639 u179 179)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4450 u96 96),(R Z7481 u116 116),(R u71 Z321 71)⟩,⟨(R u7 Z1135 7),Z5306,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2010 71),Z5693,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R (R Z2904 u54 54) u64 64) u184 184),(R Z6922 u28 28),(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R (R Z2904 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R Z492 u76 76),(R Z4680 u117 117),(R (R Z7650 u28 28) u116 116),(R Z492 u76 76)⟩,⟨(R (R Z1362 u28 28) u155 155),Z5397,(R (R Z1362 u28 28) u155 155),(R (R Z1362 u28 28) u155 155)⟩,⟨(R (R (R Z2183 u108 108) u110 110) u122 122),Z5821,(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R (R Z2183 u108 108) u110 110) u122 122)⟩,⟨Z3325,Z7048,Z3325,Z3325⟩⟩,⟨⟨(R u7 Z714 7),(R Z4959 u91 91),(R Z7793 u108 108),(R u7 Z714 7)⟩,⟨(R u65 Z1698 65),(R Z5471 u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u43 Z2413 43),(R Z6744 u108 108),(R u43 Z2413 43),(R u43 Z2413 43)⟩,⟨Z3795,(R Z7178 u28 28),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4312,Z7363,(R u65 Z69 65)⟩,⟨(R u84 Z998 84),(R Z5216 u91 91),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R Z1868 u108 108) u116 116),(R Z5612 u96 96),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨Z2677,Z6855,Z2677,Z2677⟩⟩,⟨⟨(R u7 Z338 7),Z4495,(R Z7518 u108 108),(R u7 Z338 7)⟩,⟨(R u71 Z1172 71),(R Z5325 u91 91),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2045,Z5712,Z2045,Z2045⟩,⟨(R u121 Z2957 121),Z6941,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u12 Z561 12),Z4706,Z7717,(R u12 Z561 12)⟩,⟨(R u94 Z1476 94),(R Z5413 u117 117),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R (R u43 Z2214 43) u171 171),Z5845,(R (R u43 Z2214 43) u171 171),(R (R u43 Z2214 43) u171 171)⟩,⟨Z3386,(R Z7072 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z751 71),(R Z4985 u96 96),(R Z7823 u108 108),(R u71 Z751 71)⟩,⟨Z1734,(R Z5497 u91 91),Z1734,Z1734⟩,⟨Z2459,Z6764,Z2459,Z2459⟩,⟨Z4059,Z7218,Z4059,Z4059⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4351 u91 91),(R Z7419 u108 108),(R u84 Z186 84)⟩,⟨Z1027,Z5248,Z1027,Z1027⟩,⟨(R Z1921 u117 117),(R (R Z5639 u96 96) u117 117),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2827,(R (R Z6879 u108 108) u116 116),Z2827,Z2827⟩⟩,⟨⟨(R u71 Z370 71),Z4578,Z7582,(R u71 Z370 71)⟩,⟨(R u84 Z1221 84),(R Z5350 u96 96),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2072,Z5745,Z2072,Z2072⟩,⟨(R u121 Z3045 121),Z6976,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z641,Z4730,(R (R Z7752 u28 28) u116 116),Z641⟩,⟨Z1557,(R (R Z5431 u91 91) u96 96),Z1557,Z1557⟩,⟨(R u12 Z2257 12),Z5862,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3501,(R Z7097 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R (R Z809 u76 76) u96 96),Z5010,(R Z7852 u116 116),(R (R Z809 u76 76) u96 96)⟩,⟨Z1757,(R Z5514 u96 96),Z1757,Z1757⟩,⟨(R u57 Z2512 57),Z6788,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z4114,(R Z7250 u28 28),Z4114,Z4114⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4246,(R Z7289 u108 108),(R u65 Z23 65)⟩,⟨Z882,Z5040,Z882,Z882⟩,⟨Z1819,Z5567,Z1819,Z1819⟩,⟨(R (R Z2610 u116 116) u122 122),Z6818,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩⟩,⟨⟨Z291,Z4411,Z7463,Z291⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5293,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z5668 u117 117),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R Z2874 u117 117),Z6900,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u12 Z456 12),Z4655,(R Z7621 u116 116),(R u12 Z456 12)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5377,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u121 Z2126 121),Z5777,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3256,(R Z7020 u116 116),Z3256,Z3256⟩⟩,⟨⟨Z683,Z4946,(R Z7778 u108 108),Z683⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z5454 u91 91),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6725,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3649,Z7158,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4288,Z7327,(R u1 Z41 1)⟩,⟨Z909,Z5201,Z909,Z909⟩,⟨Z1835,(R Z5590 u96 96),Z1835,Z1835⟩,⟨Z2658,(R Z6839 u28 28),Z2658,Z2658⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4456 u96 96) u117 117),(R Z7488 u116 116),(R u71 Z326 71)⟩,⟨(R u7 Z1143 7),Z5312,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2018 71),Z5697,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z2928 u118 118) u128 128),Z6926,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z4688,(R Z7658 u116 116),(R (R Z540 u76 76) u91 91)⟩,⟨(R (R Z1366 u28 28) u155 155),Z5401,(R (R Z1366 u28 28) u155 155),(R (R Z1366 u28 28) u155 155)⟩,⟨(R (R (R Z2188 u108 108) u110 110) u122 122),Z5830,(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R (R Z2188 u108 108) u110 110) u122 122)⟩,⟨Z3352,Z7052,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z722 7),(R Z4963 u91 91),Z7798,(R u7 Z722 7)⟩,⟨(R u65 Z1704 65),(R Z5483 u91 91),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2431,Z6751,Z2431,Z2431⟩,⟨Z3821,(R Z7192 u28 28),Z3821,Z3821⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4320 u91 91) u96 96),(R Z7379 u108 108),Z88⟩,⟨(R u84 Z1004 84),(R Z5220 u91 91),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1874,(R Z5616 u96 96),Z1874,Z1874⟩,⟨(R Z2689 u20 20),(R Z6861 u116 116),(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨(R u7 Z342 7),Z4532,(R Z7535 u108 108),(R u7 Z342 7)⟩,⟨Z1191,(R Z5336 u117 117),Z1191,Z1191⟩,⟨Z2053,Z5716,Z2053,Z2053⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6950,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R (R (R u12 Z572 12) u28 28) u140 140),(R Z4712 u117 117),(R Z7733 u28 28),(R (R (R u12 Z572 12) u28 28) u140 140)⟩,⟨(R Z1499 u125 125),Z5417,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u43 Z2245 43),(R Z5849 u117 117),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3443,Z7076,Z3443,Z3443⟩⟩,⟨⟨Z772,(R Z4989 u96 96),(R (R Z7828 u108 108) u116 116),Z772⟩,⟨Z1741,(R Z5501 u91 91),Z1741,Z1741⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),Z6768,(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,⟨Z4067,Z7226,Z4067,Z4067⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4358 u91 91),Z7437,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1044,Z5261,Z1044,Z1044⟩,⟨Z1925,(R (R Z5643 u96 96) u117 117),Z1925,Z1925⟩,⟨Z2832,Z6884,Z2832,Z2832⟩⟩,⟨⟨(R u1 Z398 1),Z4584,(R Z7591 u28 28),(R u1 Z398 1)⟩,⟨Z1235,Z5356,Z1235,Z1235⟩,⟨Z2076,Z5752,Z2076,Z2076⟩,⟨Z3071,Z6983,Z3071,Z3071⟩⟩,⟨⟨Z649,Z4925,(R (R Z7757 u28 28) u116 116),Z649⟩,⟨Z1562,(R (R Z5436 u91 91) u96 96),Z1562,Z1562⟩,⟨(R u12 Z2261 12),Z5867,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3521,(R Z7114 u108 108),Z3521,Z3521⟩⟩,⟨⟨(R u1 Z823 1),Z5015,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1761,(R Z5519 u96 96),Z1761,Z1761⟩,⟨(R u121 Z2535 121),Z6794,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z4120,(R (R Z7255 u28 28) u116 116),Z4120,Z4120⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4204 u96 96),Z7262,(R u1 Z6 1)⟩,⟨(R u65 Z849 65),Z5020,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u43 Z1770 43),Z5530,(R u43 Z1770 43),(R u43 Z1770 43)⟩,⟨(R Z2556 u117 117),Z6803,(R Z2556 u117 117),(R Z2556 u117 117)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4366 u91 91),(R Z7444 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1070,Z5267,Z1070,Z1070⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R Z5648 u96 96) u117 117),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨Z2850,Z6889,Z2850,Z2850⟩⟩,⟨⟨(R u65 Z422 65),Z4632,(R Z7596 u28 28),(R u65 Z422 65)⟩,⟨(R u57 Z1248 57),Z5361,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2081,Z5766,Z2081,Z2081⟩,⟨(R (R (R (R Z3118 u108 108) u116 116) u122 122) u128 128),(R (R Z6997 u28 28) u108 108),(R (R (R (R Z3118 u108 108) u116 116) u122 122) u128 128),(R (R (R (R Z3118 u108 108) u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z654,Z4931,(R (R Z7765 u28 28) u108 108),Z654⟩,⟨Z1579,(R (R Z5442 u91 91) u96 96),Z1579,Z1579⟩,⟨Z2313,Z6713,Z2313,Z2313⟩,⟨Z3547,(R (R Z7133 u28 28) u108 108),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4259,Z7298,(R u65 Z29 65)⟩,⟨(R Z888 u20 20),Z5046,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1824,Z5574,Z1824,Z1824⟩,⟨Z2620,(R Z6825 u108 108),Z2620,Z2620⟩⟩,⟨⟨Z297,Z4420,Z7469,Z297⟩,⟨(R u94 Z1107 94),Z5298,(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R u7 Z1987 7),(R Z5683 u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2884,Z6906,Z2884,Z2884⟩⟩,⟨⟨Z485,Z4668,Z7631,Z485⟩,⟨(R u94 Z1325 94),Z5390,(R u94 Z1325 94),(R u94 Z1325 94)⟩,⟨Z2145,(R Z5784 u117 117),Z2145,Z2145⟩,⟨(R (R Z3261 u125 125) u128 128),Z7037,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u94 Z692 94),Z4951,(R Z7785 u116 116),(R u94 Z692 94)⟩,⟨(R u1 Z1666 1),(R Z5462 u91 91),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2404,Z6732,Z2404,Z2404⟩,⟨Z3666,Z7166,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4298 u117 117),Z7337,(R u65 Z62 65)⟩,⟨(R Z940 u20 20),Z5207,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1845,(R Z5595 u96 96),Z1845,Z1845⟩,⟨(R Z2664 u116 116),(R Z6845 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4464 u96 96),Z7506,(R u71 Z331 71)⟩,⟨(R u71 Z1158 71),(R Z5317 u91 91),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2030,(R Z5702 u117 117),Z2030,Z2030⟩,⟨(R u57 Z2941 57),Z6932,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u12 Z548 12),(R Z4696 u117 117),(R Z7688 u28 28),(R u12 Z548 12)⟩,⟨Z1461,Z5406,Z1461,Z1461⟩,⟨(R u43 Z2198 43),Z5837,(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨Z3375,Z7059,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z739 71),Z4972,Z7809,(R u71 Z739 71)⟩,⟨Z1723,(R Z5489 u91 91),Z1723,Z1723⟩,⟨(R Z2448 u107 107),Z6757,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3866,Z7199,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4330 u91 91),Z7404,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1017 84),Z5234,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1893,(R Z5632 u96 96),Z1893,Z1893⟩,⟨Z2738,(R Z6867 u116 116),Z2738,Z2738⟩⟩,⟨⟨(R u71 Z363 71),Z4546,Z7569,(R u71 Z363 71)⟩,⟨(R Z1203 u20 20),(R Z5342 u96 96),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2061,Z5737,Z2061,Z2061⟩,⟨(R u57 Z3022 57),(R Z6961 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z625,(R Z4720 u117 117),(R Z7738 u28 28),Z625⟩,⟨(R u126 (R u94 Z1545 94) 126),(R Z5423 u91 91),(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨(R u43 Z2250 43),Z5855,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3469,Z7081,Z3469,Z3469⟩⟩,⟨⟨Z782,Z4997,(R (R Z7838 u108 108) u116 116),Z782⟩,⟨Z1750,(R Z5506 u91 91),Z1750,Z1750⟩,⟨Z2489,(R Z6777 u116 116),Z2489,Z2489⟩,⟨Z4099,Z7239,Z4099,Z4099⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4224,(R Z7274 u108 108),(R u1 Z15 1)⟩,⟨(R u65 Z856 65),(R Z5032 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1794,Z5544,Z1794,Z1794⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),Z6809,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z267,(R Z4372 u96 96),(R Z7450 u28 28),Z267⟩,⟨(R Z1075 u117 117),(R Z5273 u117 117),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1954,Z5657,Z1954,Z1954⟩,⟨Z2858,Z6893,Z2858,Z2858⟩⟩,⟨⟨(R u65 Z430 65),Z4642,Z7602,(R u65 Z430 65)⟩,⟨(R u121 Z1280 121),Z5368,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2089 57),(R Z5770 u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3211,(R Z7005 u108 108),Z3211,Z3211⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z4935,Z7769,(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z5447 u91 91),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R (R Z2321 u61 61) u173 173),Z6717,(R (R Z2321 u61 61) u173 173),(R (R Z2321 u61 61) u173 173)⟩,⟨Z3613,Z7147,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4267,(R Z7303 u108 108),(R u65 Z33 65)⟩,⟨Z897,(R Z5052 u117 117),Z897,Z897⟩,⟨Z1828,Z5579,Z1828,Z1828⟩,⟨Z2632,Z6832,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z318 71),(R Z4442 u96 96),(R Z7475 u108 108),(R u71 Z318 71)⟩,⟨(R Z1125 u118 118),Z5302,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u7 Z1996 7),Z5690,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R Z2899 u54 54) u64 64) u184 184),Z6919,(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R (R Z2899 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R Z489 u76 76),Z4672,(R Z7641 u116 116),(R Z489 u76 76)⟩,⟨(R Z1338 u122 122),Z5394,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z5817,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3321,(R Z7043 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z707 7),(R Z4955 u91 91),Z7790,(R u7 Z707 7)⟩,⟨(R u65 Z1692 65),(R Z5468 u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2409,Z6739,Z2409,Z2409⟩,⟨Z3691,(R Z7172 u116 116),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4304,Z7344,(R u65 Z66 65)⟩,⟨(R u84 Z950 84),(R Z5212 u91 91),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R Z1865 u108 108) u116 116),(R Z5606 u96 96),(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨Z2671,Z6850,Z2671,Z2671⟩⟩,⟨⟨(R u7 Z335 7),Z4474,Z7513,(R u7 Z335 7)⟩,⟨(R u71 Z1167 71),(R Z5322 u91 91),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2041,Z5706,Z2041,Z2041⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z6938,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨(R u12 Z555 12),Z4702,(R Z7714 u108 108),(R u12 Z555 12)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5410,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R (R u43 Z2210 43) u171 171),Z5841,(R (R u43 Z2210 43) u171 171),(R (R u43 Z2210 43) u171 171)⟩,⟨Z3382,Z7067,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z746 71),(R Z4981 u96 96),(R Z7819 u108 108),(R u71 Z746 71)⟩,⟨Z1729,(R Z5494 u91 91),Z1729,Z1729⟩,⟨(R Z2452 u107 107),Z6761,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3967,(R Z7205 u28 28),Z3967,Z3967⟩⟩⟩,⟨⟨⟨Z141,(R Z4346 u91 91),(R Z7413 u28 28),Z141⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5240 u96 96),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1908,(R Z5636 u96 96),Z1908,Z1908⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z6874 u108 108),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z367 71),Z4567,Z7577,(R u71 Z367 71)⟩,⟨Z1212,(R Z5347 u96 96),Z1212,Z1212⟩,⟨Z2068,Z5741,Z2068,Z2068⟩,⟨(R u57 (R u43 Z3032 43) 57),Z6973,(R u57 (R u43 Z3032 43) 57),(R u57 (R u43 Z3032 43) 57)⟩⟩,⟨⟨Z635,Z4727,(R (R Z7746 u28 28) u116 116),Z635⟩,⟨Z1554,(R Z5428 u91 91),Z1554,Z1554⟩,⟨Z2254,(R Z5859 u117 117),Z2254,Z2254⟩,⟨Z3495,Z7088,Z3495,Z3495⟩⟩,⟨⟨(R Z806 u76 76),Z5006,(R Z7845 u108 108),(R Z806 u76 76)⟩,⟨Z1754,(R Z5510 u96 96),Z1754,Z1754⟩,⟨(R (R (R Z2506 u108 108) u110 110) u128 128),Z6784,(R (R (R Z2506 u108 108) u110 110) u128 128),(R (R (R Z2506 u108 108) u110 110) u128 128)⟩,⟨Z4104,Z7245,Z4104,Z4104⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4243,(R Z7285 u116 116),(R u65 Z20 65)⟩,⟨Z871,Z5037,Z871,Z871⟩,⟨(R Z1816 u107 107),Z5563,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2596,Z6815,Z2596,Z2596⟩⟩,⟨⟨Z271,Z4396,Z7458,Z271⟩,⟨Z1082,(R Z5288 u117 117),Z1082,Z1082⟩,⟨(R Z1972 u110 110),Z5665,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2869,(R Z6897 u108 108),Z2869,Z2869⟩⟩,⟨⟨Z446,Z4650,(R Z7614 u108 108),Z446⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5374,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u121 Z2115 121),Z5774,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R (R Z3234 u61 61) u64 64) u191 191),Z7016,(R (R (R Z3234 u61 61) u64 64) u191 191),(R (R (R Z3234 u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z679,Z4942,(R Z7774 u116 116),Z679⟩,⟨(R Z1605 u91 91),(R Z5451 u91 91),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2339,(R Z6721 u28 28),Z2339,Z2339⟩,⟨Z3642,(R Z7154 u108 108),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4276,(R Z7322 u28 28),(R u1 Z38 1)⟩,⟨(R u84 Z904 84),(R Z5193 u91 91),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1832,Z5585,Z1832,Z1832⟩,⟨Z2651,Z6836,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z322 71),(R Z4451 u96 96),Z7482,(R u71 Z322 71)⟩,⟨(R u7 Z1137 7),(R Z5308 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2012 71),(R Z5694 u117 117),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2914,Z6923,Z2914,Z2914⟩⟩,⟨⟨Z493,Z4682,Z7653,Z493⟩,⟨(R (R Z1363 u28 28) u155 155),Z5398,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),Z5823,(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,⟨Z3326,(R Z7049 u108 108),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z716 7),(R Z4960 u91 91),(R Z7794 u116 116),(R u7 Z716 7)⟩,⟨(R u65 Z1700 65),(R Z5472 u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u43 Z2420 43),(R Z6746 u116 116),(R u43 Z2420 43),(R u43 Z2420 43)⟩,⟨Z3799,Z7179,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4315 u91 91),Z7364,(R u65 Z70 65)⟩,⟨(R u84 Z999 84),(R Z5217 u91 91),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R Z1869 u108 108) u116 116),(R (R Z5613 u96 96) u117 117),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨Z2678,Z6856,Z2678,Z2678⟩⟩,⟨⟨(R u7 Z339 7),Z4506,(R Z7520 u116 116),(R u7 Z339 7)⟩,⟨(R u71 Z1174 71),(R Z5326 u91 91),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2047,(R Z5713 u117 117),Z2047,Z2047⟩,⟨(R u121 Z2961 121),(R Z6942 u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u12 Z564 12),Z4707,(R Z7723 u108 108),(R u12 Z564 12)⟩,⟨(R u94 Z1479 94),(R Z5414 u117 117),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R (R u43 Z2215 43) u171 171),Z5846,(R (R u43 Z2215 43) u171 171),(R (R u43 Z2215 43) u171 171)⟩,⟨Z3388,Z7073,Z3388,Z3388⟩⟩,⟨⟨Z758,(R Z4986 u96 96),(R Z7825 u116 116),Z758⟩,⟨Z1735,(R Z5498 u91 91),Z1735,Z1735⟩,⟨Z2461,Z6765,Z2461,Z2461⟩,⟨Z4060,Z7220,Z4060,Z4060⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4352 u91 91),(R Z7421 u116 116),(R Z189 u76 76)⟩,⟨Z1032,Z5252,Z1032,Z1032⟩,⟨(R Z1922 u117 117),(R Z5640 u96 96),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2829,(R Z6880 u108 108),Z2829,Z2829⟩⟩,⟨⟨Z387,Z4579,(R Z7588 u28 28),Z387⟩,⟨Z1224,(R Z5351 u96 96),Z1224,Z1224⟩,⟨Z2073,Z5746,Z2073,Z2073⟩,⟨(R u121 Z3046 121),(R Z6978 u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z644,Z4732,(R Z7753 u28 28),Z644⟩,⟨Z1558,(R (R Z5432 u91 91) u96 96),Z1558,Z1558⟩,⟨(R u12 Z2258 12),(R Z5864 u117 117),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3505,Z7102,Z3505,Z3505⟩⟩,⟨⟨(R (R Z810 u76 76) u96 96),Z5011,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1758,(R Z5515 u96 96),Z1758,Z1758⟩,⟨(R u57 Z2515 57),(R Z6789 u108 108),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z4115,(R Z7251 u28 28),Z4115,Z4115⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4248,(R Z7292 u116 116),(R u65 Z25 65)⟩,⟨Z883,Z5041,Z883,Z883⟩,⟨Z1820,Z5569,Z1820,Z1820⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z6819 u28 28),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨Z292,Z4413,(R Z7464 u108 108),Z292⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z5294 u117 117),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z1977,Z5669,Z1977,Z1977⟩,⟨(R Z2875 u117 117),Z6901,(R Z2875 u117 117),(R Z2875 u117 117)⟩⟩,⟨⟨Z459,Z4656,Z7622,Z459⟩,⟨(R u94 Z1315 94),(R Z5378 u117 117),(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨(R u121 Z2128 121),Z5778,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3257,Z7021,Z3257,Z3257⟩⟩,⟨⟨(R u94 Z684 94),Z4947,Z7779,(R u94 Z684 94)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),(R Z5457 u91 91),(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6727 u108 108),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3651,(R Z7159 u108 108),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4291,Z7329,(R u1 Z42 1)⟩,⟨Z915,Z5202,Z915,Z915⟩,⟨Z1836,(R Z5591 u96 96),Z1836,Z1836⟩,⟨(R Z2660 u116 116),(R Z6841 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4458 u96 96),(R Z7491 u28 28),(R u71 Z327 71)⟩,⟨(R u7 Z1145 7),(R Z5313 u91 91),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2019 71),(R Z5698 u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z2929 u116 116) u128 128),(R Z6928 u108 108),(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4690,Z7659,(R (R Z541 u76 76) u107 107)⟩,⟨(R u84 Z1435 84),Z5402,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u43 Z2191 43),Z5831,(R u43 Z2191 43),(R u43 Z2191 43)⟩,⟨Z3353,Z7053,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z723 7),(R Z4964 u91 91),(R Z7799 u108 108),(R u7 Z723 7)⟩,⟨Z1706,(R Z5485 u91 91),Z1706,Z1706⟩,⟨Z2435,Z6752,Z2435,Z2435⟩,⟨Z3823,Z7193,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4321 u91 91),Z7380,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1007 84),(R Z5221 u91 91),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1877,(R Z5626 u96 96),Z1877,Z1877⟩,⟨(R Z2691 u20 20),Z6863,(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨(R u7 Z343 7),Z4535,Z7536,(R u7 Z343 7)⟩,⟨Z1196,Z5338,Z1196,Z1196⟩,⟨Z2055,Z5730,Z2055,Z2055⟩,⟨Z3018,Z6952,Z3018,Z3018⟩⟩,⟨⟨Z599,(R Z4714 u117 117),(R Z7734 u28 28),Z599⟩,⟨(R u126 (R u94 Z1533 94) 126),(R (R Z5418 u91 91) u96 96),(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨(R u43 (R u12 Z2246 12) 43),Z5850,(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,⟨Z3445,Z7077,Z3445,Z3445⟩⟩,⟨⟨Z774,(R Z4990 u96 96),(R Z7829 u108 108),Z774⟩,⟨Z1743,(R Z5502 u91 91),Z1743,Z1743⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),(R Z6769 u28 28),(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,⟨(R Z4071 u96 96),Z7227,(R Z4071 u96 96),(R Z4071 u96 96)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4360 u91 91),Z7439,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1046,Z5262,Z1046,Z1046⟩,⟨Z1928,(R Z5644 u96 96),Z1928,Z1928⟩,⟨Z2834,Z6885,Z2834,Z2834⟩⟩,⟨⟨(R u1 Z402 1),Z4586,(R Z7592 u28 28),(R u1 Z402 1)⟩,⟨(R u57 Z1239 57),Z5357,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2077,Z5761,Z2077,Z2077⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),Z6985,(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z650,Z4926,(R (R Z7759 u28 28) u108 108),Z650⟩,⟨Z1563,(R (R Z5437 u91 91) u96 96),Z1563,Z1563⟩,⟨(R u12 Z2262 12),Z5868,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3522,Z7123,Z3522,Z3522⟩⟩,⟨⟨(R u65 Z840 65),Z5016,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1762,Z5522,Z1762,Z1762⟩,⟨(R u121 Z2541 121),Z6795,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z4191,(R Z7256 u28 28),Z4191,Z4191⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4214,(R Z7263 u116 116),(R u1 Z7 1)⟩,⟨(R u65 Z851 65),Z5029,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u43 Z1773 43),Z5531,(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨Z2560,Z6805,Z2560,Z2560⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4367 u91 91),(R Z7446 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1072 u117 117),Z5270,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z5650 u96 96),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨Z2851,Z6890,Z2851,Z2851⟩⟩,⟨⟨(R u65 Z424 65),(R Z4636 u117 117),Z7598,(R u65 Z424 65)⟩,⟨(R u121 Z1270 121),Z5362,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2082,Z5767,Z2082,Z2082⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R Z6999 u28 28) u116 116),(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z657,Z4932,(R (R Z7766 u28 28) u116 116),Z657⟩,⟨Z1594,(R Z5443 u91 91),Z1594,Z1594⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6714,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3548,Z7140,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4263 u96 96),Z7299,(R u65 Z30 65)⟩,⟨(R u84 Z891 84),(R Z5047 u117 117),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1825,Z5575,Z1825,Z1825⟩,⟨Z2623,Z6826,Z2623,Z2623⟩⟩,⟨⟨Z298,(R Z4422 u96 96),(R Z7470 u108 108),Z298⟩,⟨(R u94 Z1113 94),(R Z5299 u117 117),(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨(R u7 Z1990 7),Z5685,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2885,(R Z6913 u108 108),Z2885,Z2885⟩⟩,⟨⟨Z486,Z4669,Z7634,Z486⟩,⟨(R u94 Z1326 94),Z5391,(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨Z2151,(R Z5785 u117 117),Z2151,Z2151⟩,⟨(R Z3263 u125 125),Z7038,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u94 Z695 94),(R Z4952 u91 91),(R Z7787 u108 108),(R u94 Z695 94)⟩,⟨(R u1 Z1672 1),(R Z5465 u91 91),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u43 Z2406 43),Z6733,(R u43 Z2406 43),(R u43 Z2406 43)⟩,⟨Z3670,(R Z7167 u108 108),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4300 u117 117),Z7338,(R u65 Z63 65)⟩,⟨(R Z942 u20 20),(R Z5208 u91 91),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1848,(R Z5596 u96 96),Z1848,Z1848⟩,⟨Z2667,(R (R Z6846 u28 28) u116 116),Z2667,Z2667⟩⟩,⟨⟨(R u71 Z332 71),(R Z4466 u96 96),(R Z7508 u108 108),(R u71 Z332 71)⟩,⟨(R u71 Z1161 71),(R Z5319 u91 91),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2032,(R Z5703 u117 117),Z2032,Z2032⟩,⟨(R u57 Z2945 57),Z6934,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u12 Z550 12),Z4698,(R (R Z7693 u28 28) u108 108),(R u12 Z550 12)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z5407,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R u43 Z2202 43),Z5838,(R u43 Z2202 43),(R u43 Z2202 43)⟩,⟨Z3376,Z7061,Z3376,Z3376⟩⟩,⟨⟨(R u71 Z740 71),Z4977,(R Z7810 u116 116),(R u71 Z740 71)⟩,⟨Z1724,(R Z5491 u91 91),Z1724,Z1724⟩,⟨(R Z2449 u107 107),Z6758,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3868,(R Z7200 u116 116),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4340 u91 91),Z7406,(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5235 u96 96),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1898,(R Z5633 u96 96),Z1898,Z1898⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z6868,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z364 71),Z4548,Z7571,(R u71 Z364 71)⟩,⟨(R Z1205 u20 20),(R Z5344 u96 96),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2062,Z5738,Z2062,Z2062⟩,⟨(R u57 Z3029 57),Z6962,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z626,Z4722,(R (R Z7739 u28 28) u116 116),Z626⟩,⟨(R u126 (R u94 Z1546 94) 126),(R Z5424 u91 91),(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨(R u43 (R u12 Z2251 12) 43),Z5856,(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,⟨Z3472,Z7083,Z3472,Z3472⟩⟩,⟨⟨Z788,(R Z4998 u117 117),Z7841,Z788⟩,⟨Z1751,(R Z5507 u91 91),Z1751,Z1751⟩,⟨(R (R (R Z2501 u108 108) u110 110) u128 128),Z6781,(R (R (R Z2501 u108 108) u110 110) u128 128),(R (R (R Z2501 u108 108) u110 110) u128 128)⟩,⟨Z4100,Z7241,Z4100,Z4100⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4234,(R Z7276 u116 116),(R u1 Z17 1)⟩,⟨Z859,Z5033,Z859,Z859⟩,⟨(R Z1813 u107 107),Z5545,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),Z6811,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z268,Z4374,(R (R Z7451 u28 28) u116 116),Z268⟩,⟨Z1076,Z5275,Z1076,Z1076⟩,⟨Z1957,Z5658,Z1957,Z1957⟩,⟨Z2859,Z6894,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z431 65),Z4644,(R Z7603 u116 116),(R u65 Z431 65)⟩,⟨(R Z1282 u91 91),(R Z5369 u117 117),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u57 (R u43 Z2095 43) 57),Z5771,(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨Z3231,Z7006,Z3231,Z3231⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R Z4937 u91 91),Z7771,(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z5448 u91 91),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2332,Z6718,Z2332,Z2332⟩,⟨Z3633,(R Z7148 u108 108),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4268,(R Z7305 u116 116),(R u65 Z34 65)⟩,⟨(R u84 Z901 84),(R Z5053 u117 117),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1829,Z5580,Z1829,Z1829⟩,⟨(R Z2634 u179 179),Z6833,(R Z2634 u179 179),(R Z2634 u179 179)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4443 u96 96),(R Z7477 u116 116),(R u71 Z319 71)⟩,⟨Z1129,Z5304,Z1129,Z1129⟩,⟨(R u7 Z1997 7),Z5691,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),Z6920,(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R Z490 u76 76),Z4675,(R Z7643 u28 28),(R Z490 u76 76)⟩,⟨Z1355,Z5395,Z1355,Z1355⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z5818,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨Z3322,Z7044,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z710 7),(R Z4956 u91 91),(R Z7791 u108 108),(R u7 Z710 7)⟩,⟨(R u65 Z1694 65),(R (R Z5469 u91 91) u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2411,Z6741,Z2411,Z2411⟩,⟨Z3696,Z7173,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4307,(R Z7356 u28 28),(R u65 Z67 65)⟩,⟨(R Z969 u91 91),(R Z5214 u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z1866 u108 108),(R Z5610 u96 96),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2672,Z6851,Z2672,Z2672⟩⟩,⟨⟨(R u7 Z336 7),Z4486,Z7515,(R u7 Z336 7)⟩,⟨(R u71 Z1169 71),(R (R Z5323 u91 91) u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2042,Z5707,Z2042,Z2042⟩,⟨(R u121 Z2955 121),Z6939,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u12 Z557 12),Z4703,Z7715,(R u12 Z557 12)⟩,⟨(R u94 Z1474 94),Z5411,(R u94 Z1474 94),(R u94 Z1474 94)⟩,⟨(R (R u43 Z2212 43) u171 171),Z5842,(R (R u43 Z2212 43) u171 171),(R (R u43 Z2212 43) u171 171)⟩,⟨Z3384,Z7069,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z748 71),(R Z4983 u96 96),(R Z7821 u116 116),(R u71 Z748 71)⟩,⟨Z1730,(R (R Z5495 u91 91) u117 117),Z1730,Z1730⟩,⟨(R Z2453 u107 107),(R Z6762 u116 116),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z4055,(R Z7211 u108 108),Z4055,Z4055⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4348 u91 91),Z7416,(R Z164 u20 20)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5245 u96 96),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1919,(R Z5637 u96 96),Z1919,Z1919⟩,⟨Z2825,(R Z6876 u116 116),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z368 71),Z4571,(R Z7578 u28 28),(R u71 Z368 71)⟩,⟨(R u84 Z1215 84),(R (R Z5348 u96 96) u117 117),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2070,Z5742,Z2070,Z2070⟩,⟨(R u57 Z3033 57),Z6974,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z637,Z4728,(R Z7749 u28 28),Z637⟩,⟨Z1555,(R Z5429 u91 91),Z1555,Z1555⟩,⟨(R u12 Z2255 12),Z5860,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3498,Z7090,Z3498,Z3498⟩⟩,⟨⟨(R (R Z807 u76 76) u96 96),Z5007,(R (R Z7849 u108 108) u116 116),(R (R Z807 u76 76) u96 96)⟩,⟨Z1755,(R Z5511 u96 96),Z1755,Z1755⟩,⟨Z2507,Z6785,Z2507,Z2507⟩,⟨(R Z4106 u117 117),Z7247,(R Z4106 u117 117),(R Z4106 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4244,(R Z7287 u108 108),(R u65 Z21 65)⟩,⟨Z873,(R Z5038 u117 117),Z873,Z873⟩,⟨(R Z1817 u107 107),Z5564,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),(R Z6816 u116 116),(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩⟩,⟨⟨Z288,Z4403,(R Z7459 u116 116),Z288⟩,⟨Z1088,Z5290,Z1088,Z1088⟩,⟨(R (R Z1974 u110 110) u118 118),Z5666,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R Z2872 u117 117),Z6898,(R Z2872 u117 117),(R Z2872 u117 117)⟩⟩,⟨⟨(R u12 Z452 12),Z4652,Z7615,(R u12 Z452 12)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5375,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u121 Z2117 121),(R Z5775 u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R (R Z3235 u61 61) u64 64) u191 191),(R Z7018 u108 108),(R (R (R Z3235 u61 61) u64 64) u191 191),(R (R (R Z3235 u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z680,Z4944,Z7775,Z680⟩,⟨Z1614,(R Z5452 u91 91),Z1614,Z1614⟩,⟨(R (R Z2342 u110 110) u125 125),Z6722,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3644,Z7155,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4284,Z7323,(R u1 Z39 1)⟩,⟨(R u84 Z905 84),Z5196,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1833,Z5586,Z1833,Z1833⟩,⟨Z2656,(R Z6837 u116 116),Z2656,Z2656⟩⟩,⟨⟨(R u71 Z324 71),(R Z4452 u96 96),(R Z7483 u108 108),(R u71 Z324 71)⟩,⟨(R u7 Z1139 7),(R Z5309 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2013 71),Z5695,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R Z2925 u116 116) u118 118) u128 128),Z6924,(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R (R Z2925 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u12 Z496 12),Z4684,Z7654,(R u12 Z496 12)⟩,⟨(R (R Z1364 u28 28) u155 155),(R Z5399 u117 117),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R (R Z2186 u108 108) u122 122),Z5826,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨Z3328,Z7050,Z3328,Z3328⟩⟩,⟨⟨(R u7 Z719 7),(R Z4961 u91 91),Z7795,(R u7 Z719 7)⟩,⟨(R u65 Z1701 65),(R Z5481 u91 91),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2429,Z6748,Z2429,Z2429⟩,⟨Z3800,(R Z7184 u108 108),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4316 u91 91),Z7367,(R u65 Z71 65)⟩,⟨(R u84 Z1001 84),(R (R Z5218 u91 91) u117 117),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R Z1870 u108 108) u116 116),(R Z5614 u96 96),(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨Z2680,Z6858,Z2680,Z2680⟩⟩,⟨⟨(R u7 Z340 7),Z4508,(R Z7522 u28 28),(R u7 Z340 7)⟩,⟨(R u71 Z1175 71),(R Z5327 u96 96),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2048,Z5714,Z2048,Z2048⟩,⟨(R u121 Z2962 121),Z6943,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R (R u12 Z569 12) u28 28) u140 140),Z4708,(R (R Z7728 u108 108) u116 116),(R (R (R u12 Z569 12) u28 28) u140 140)⟩,⟨(R u94 Z1481 94),Z5415,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u43 Z2243 43),(R Z5847 u117 117),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3390,Z7074,Z3390,Z3390⟩⟩,⟨⟨(R u12 Z770 12),(R (R Z4987 u96 96) u117 117),Z7826,(R u12 Z770 12)⟩,⟨Z1738,(R (R Z5499 u91 91) u117 117),Z1738,Z1738⟩,⟨Z2463,Z6766,Z2463,Z2463⟩,⟨(R Z4063 u91 91),(R Z7223 u108 108),(R Z4063 u91 91),(R Z4063 u91 91)⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4354 u91 91) u117 117),Z7427,Z194⟩,⟨Z1038,Z5256,Z1038,Z1038⟩,⟨(R Z1923 u117 117),(R Z5641 u96 96),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2830,(R Z6881 u116 116),Z2830,Z2830⟩⟩,⟨⟨(R u1 Z392 1),Z4581,(R Z7589 u28 28),(R u1 Z392 1)⟩,⟨(R u84 Z1227 84),Z5352,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2074,(R Z5748 u117 117),Z2074,Z2074⟩,⟨(R u121 Z3055 121),Z6979,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z646,Z4921,(R Z7754 u28 28),Z646⟩,⟨Z1559,(R (R Z5433 u91 91) u96 96),Z1559,Z1559⟩,⟨Z2259,(R Z5865 u117 117),Z2259,Z2259⟩,⟨Z3506,(R Z7103 u108 108),Z3506,Z3506⟩⟩,⟨⟨(R u1 Z814 1),Z5013,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1759,(R Z5516 u96 96),Z1759,Z1759⟩,⟨(R u57 Z2516 57),(R Z6791 u116 116),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z4116,(R (R Z7253 u28 28) u108 108),Z4116,Z4116⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4251,Z7294,(R u65 Z26 65)⟩,⟨Z884,Z5042,Z884,Z884⟩,⟨Z1821,Z5570,Z1821,Z1821⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),Z6820,(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩⟩,⟨⟨Z294,Z4415,Z7465,Z294⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5295,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1981 7),Z5670,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2876,Z6902,Z2876,Z2876⟩⟩,⟨⟨Z473,Z4664,(R (R Z7628 u108 108) u116 116),Z473⟩,⟨(R u94 Z1319 94),Z5379,(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨(R Z2131 u107 107),(R Z5779 u117 117),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z7025 u116 116),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u94 Z686 94),(R Z4948 u117 117),(R Z7780 u116 116),(R u94 Z686 94)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z5458 u91 91),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R Z2347 u125 125),Z6728,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3661,(R Z7163 u108 108),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4294,Z7332,(R u1 Z43 1)⟩,⟨Z917,Z5203,Z917,Z917⟩,⟨Z1837,(R Z5592 u96 96),Z1837,Z1837⟩,⟨(R Z2661 u116 116),(R Z6842 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4461 u96 96),Z7492,(R u71 Z328 71)⟩,⟨(R u7 Z1146 7),(R (R Z5314 u91 91) u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2021 71),Z5699,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R Z2930 u116 116) u118 118) u128 128),Z6929,(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),Z4691,(R Z7671 u116 116),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨(R (R (R Z1443 u76 76) u91 91) u96 96),Z5403,(R (R (R Z1443 u76 76) u91 91) u96 96),(R (R (R Z1443 u76 76) u91 91) u96 96)⟩,⟨(R u43 Z2193 43),(R Z5833 u117 117),(R u43 Z2193 43),(R u43 Z2193 43)⟩,⟨Z3359,Z7055,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z725 7),(R Z4965 u91 91),(R Z7801 u116 116),(R u7 Z725 7)⟩,⟨Z1712,(R Z5486 u91 91),Z1712,Z1712⟩,⟨Z2437,Z6753,Z2437,Z2437⟩,⟨Z3824,Z7195,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4322 u91 91),(R Z7381 u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1008 84),(R Z5222 u96 96),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1879,(R Z5627 u96 96),Z1879,Z1879⟩,⟨(R Z2692 u20 20),Z6864,(R Z2692 u20 20),(R Z2692 u20 20)⟩⟩,⟨⟨(R u7 Z344 7),Z4536,(R Z7537 u116 116),(R u7 Z344 7)⟩,⟨Z1197,Z5339,Z1197,Z1197⟩,⟨Z2056,Z5732,Z2056,Z2056⟩,⟨(R u57 Z3019 57),Z6953,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z609,(R Z4716 u117 117),(R Z7735 u28 28),Z609⟩,⟨(R u126 (R u94 Z1535 94) 126),(R Z5419 u91 91),(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨(R u43 Z2247 43),Z5851,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3446,(R Z7078 u108 108),Z3446,Z3446⟩⟩,⟨⟨(R u12 Z775 12),Z4992,(R Z7830 u116 116),(R u12 Z775 12)⟩,⟨Z1744,(R (R Z5503 u91 91) u117 117),Z1744,Z1744⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),Z6770,(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩,⟨(R Z4072 u96 96),Z7231,(R Z4072 u96 96),(R Z4072 u96 96)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4361 u91 91),(R Z7440 u108 108),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1049,Z5263,Z1049,Z1049⟩,⟨Z1931,(R Z5645 u96 96),Z1931,Z1931⟩,⟨Z2836,Z6886,Z2836,Z2836⟩⟩,⟨⟨(R u65 Z415 65),Z4587,(R (R Z7593 u28 28) u108 108),(R u65 Z415 65)⟩,⟨(R u57 Z1242 57),Z5358,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2078,Z5762,Z2078,Z2078⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R Z6988 u108 108),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z651,Z4927,(R (R Z7761 u28 28) u116 116),Z651⟩,⟨Z1566,(R (R Z5438 u91 91) u96 96),Z1566,Z1566⟩,⟨Z2295,(R Z5869 u117 117),Z2295,Z2295⟩,⟨Z3524,(R Z7126 u116 116),Z3524,Z3524⟩⟩,⟨⟨(R u65 Z843 65),(R Z5017 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1763,Z5524,Z1763,Z1763⟩,⟨(R u121 Z2542 121),Z6797,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z4192,Z7257,Z4192,Z4192⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37475 ok37475)
