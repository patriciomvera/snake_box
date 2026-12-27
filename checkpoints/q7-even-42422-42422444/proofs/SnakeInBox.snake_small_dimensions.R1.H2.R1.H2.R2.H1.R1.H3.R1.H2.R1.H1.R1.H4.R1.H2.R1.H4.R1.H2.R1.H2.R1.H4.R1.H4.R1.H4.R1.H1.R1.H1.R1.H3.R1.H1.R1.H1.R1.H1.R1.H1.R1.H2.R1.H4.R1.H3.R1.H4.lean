import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1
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
private def s30543 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1008892085954936860) (lf 57349) (lf 57349)) (node (lf 1008911880453079184) (lf 1117019159479058534) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 42336231399437) (lf 6493992585651732906004) (lf 42336231399437) (lf 42336231399437)) (node (lf 140204243271902) (lf 999900283486847014) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 1138699) (lf 1008908577555300406) (lf 1138699) (lf 1138699)) (node (lf 26391299309604) (lf 720650714149552136) (lf 26391299309604) (lf 26391299309604)) (node (lf 46734747664404) (lf 7305631311597431685142) (lf 46734747664404) (lf 46734747664404)) (node (lf 3227973) (lf 909831590682116158) (lf 3227973) (lf 3227973))) (node (node (lf 14027071633) (lf 954865381221695546) (lf 14027071633) (lf 14027071633)) (node (lf 104466155389082) (lf 7010429357724455305228) (lf 104466155389082) (lf 104466155389082)) (node (lf 53332622835744) (lf 6125039693076896153626) (lf 53332622835744) (lf 53332622835744)) (lf 126452897726518)) (node (node (lf 8043492070650799079562) (lf 9150620998433449492552) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 97926681115943860034904068) (lf 8781442889593360089100) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 69826572574823) (lf 7674728328156437577760) (lf 69826572574823) (lf 69826572574823)) (lf 136347495727111))) (node (node (node (lf 1138823) (lf 123151745204268) (lf 1138823) (lf 1138823)) (node (lf 15235113123) (lf 8190984947447971807240) (lf 15235113123) (lf 15235113123)) (node (lf 14027448523) (lf 7453250299084138692628) (lf 14027448523) (lf 14027448523)) (node (lf 3178765) (lf 8781559997477323096102) (lf 3178765) (lf 3178765))) (node (node (lf 81000834017446539126980612) (lf 109956263641142) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16040468655) (lf 828755799051681800) (lf 16040468655) (lf 16040468655)) (node (lf 16644833492) (lf 828753600967917590) (lf 16644833492) (lf 16644833492)) (node (lf 3342673) (lf 999910180299456586) (lf 3342673) (lf 3342673))) (node (node (lf 14161240211) (lf 1035930176393625658) (lf 14161240211) (lf 14161240211)) (node (lf 140200686117051) (lf 7453160222693544607756) (lf 140200686117051) (lf 140200686117051)) (node (lf 57731139018789) (lf 7453232287984164061210) (lf 57731139018789) (lf 57731139018789)) (lf 954868683447631936)) (node (node (lf 720662262378037388) (lf 136347495727180) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 56630151012419) (lf 7674737324360576057356) (lf 56630151012419) (lf 56630151012419)) (node (lf 62129856913489) (lf 1071944679627227168) (lf 62129856913489) (lf 62129856913489)) (lf 900805692213264412))) (node (node (node (lf 1409392645) (lf 1035937872303685676) (lf 1409392645) (lf 1409392645)) (node (lf 1035923583015338118) (lf 6124994647185017716744) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 53331750395977) (lf 1071957876316946452) (lf 53331750395977) (lf 53331750395977)) (node (lf 3293467) (lf 101166479114282) (lf 3293467) (lf 3293467))) (node (node (lf 1302673) (lf 1035944469373550646) (lf 1302673) (lf 1302673)) (node (lf 12953460881) (lf 1071957875511640072) (lf 12953460881) (lf 12953460881)) (node (lf 999919527894007962) (lf 8781442895090918227990) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 126452897726475) (lf 891817186803892286) (lf 126452897726475) (lf 126452897726475))) (node (node (lf 1237015) (lf 9150539929242110165056) (lf 1237015) (lf 1237015)) (node (lf 4362469408) (lf 7010483400919983849484) (lf 4362469408) (lf 4362469408)) (node (lf 131407143297191) (lf 7674755346455666966554) (lf 131407143297191) (lf 131407143297191)) (lf 119856096297036)) (node (node (lf 10805829787) (lf 1035944470044786772) (lf 10805829787) (lf 10805829787)) (node (lf 57729796874311) (lf 7453160227091591118868) (lf 57729796874311) (lf 57729796874311)) (node (lf 1859795) (lf 7674638258362913259556) (lf 1859795) (lf 1859795)) (lf 9371783744745506291740))) (node (node (node (lf 1105927) (lf 1035947767908483116) (lf 1105927) (lf 1105927)) (node (lf 101166882259080) (lf 7231817306008113594376) (lf 101166882259080) (lf 101166882259080)) (node (lf 123159329702032) (lf 8781587009179482718228) (lf 123159329702032) (lf 123159329702032)) (node (lf 3244331) (lf 7305793455477668479024) (lf 3244331) (lf 3244331))) (node (node (lf 3288473613) (lf 126451354222646) (lf 3288473613) (lf 3288473613)) (node (lf 531458844581576726) (lf 8781541966586139164680) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 123710025195679) (lf 882787997316579350) (lf 123710025195679) (lf 123710025195679)) (node (lf 9328951340) (lf 999906876395864132) (lf 9328951340) (lf 9328951340))) (node (node (lf 1269787) (lf 1116998268758130752) (lf 1269787) (lf 1269787)) (node (lf 14161584323) (lf 6272640659568023879692) (lf 14161584323) (lf 14161584323)) (node (lf 66527500738633) (lf 7305703374689027883040) (lf 66527500738633) (lf 66527500738633)) (lf 119856096378970)) (node (node (lf 6509830173) (lf 1117012562409291866) (lf 6509830173) (lf 6509830173)) (node (lf 13490495625) (lf 8191048004439824875540) (lf 13490495625) (lf 13490495625)) (node (lf 17114783975) (lf 7674737337554715590692) (lf 17114783975) (lf 17114783975)) (lf 9150485866255372320796)))) (node (node (node (node (lf 548869) (lf 85769423978524) (lf 548869) (lf 548869)) (node (lf 2885984291) (lf 5460866824533992112136) (lf 2885984291) (lf 2885984291)) (node (lf 43985633050636) (lf 738671709728833556) (lf 43985633050636) (lf 43985633050636)) (node (lf 3162371) (lf 7453340380972290916390) (lf 3162371) (lf 3162371))) (node (node (lf 614411) (lf 1116994970222805046) (lf 614411) (lf 614411)) (node (lf 3288719399) (lf 7305649318299359805448) (lf 3288719399) (lf 3288719399)) (node (lf 14295802005) (lf 720658410730946582) (lf 14295802005) (lf 14295802005)) (node (lf 3227975) (lf 891820490707484740) (lf 3227975) (lf 3227975))) (node (node (lf 1543675923) (lf 9371900854828492554298) (lf 1543675923) (lf 1543675923)) (node (lf 35738356244535) (lf 7674512144379207122956) (lf 35738356244535) (lf 35738356244535)) (node (lf 123710025113761) (lf 7010483408616565243930) (lf 123710025113761) (lf 123710025113761)) (lf 136348502523958)) (node (node (lf 1286173) (lf 1117009263874179148) (lf 1286173) (lf 1286173)) (node (lf 954873085387358340) (lf 909828289194442764) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 13503521126143398363182) (lf 7674737335355692335136) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 126453166243942))) (node (node (node (lf 1204363) (lf 1008908577555300396) (lf 1204363) (lf 1204363)) (node (lf 6778298403) (lf 5903624711100845686792) (lf 6778298403) (lf 6778298403)) (node (lf 13893198023) (lf 7305703368091958116372) (lf 13893198023) (lf 13893198023)) (node (lf 3293453) (lf 999890383721447462) (lf 3293453) (lf 3293453))) (node (node (lf 702640716170477700) (lf 109957874253878) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 12819226791) (lf 8191120055436793167880) (lf 12819226791) (lf 12819226791)) (node (lf 52232909840411) (lf 8191102048734865047574) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178857) (lf 1071971072872398928) (lf 3178857) (lf 3178857))) (node (node (lf 237589) (lf 7822320312737077985344) (lf 237589) (lf 237589)) (node (lf 140200551866527) (lf 5903651734897633214476) (lf 140200551866527) (lf 140200551866527)) (node (lf 57181383196708) (lf 7453277323980437848090) (lf 57181383196708) (lf 57181383196708)) (lf 1116998270033264704)) (node (node (lf 87971467526284) (lf 139646433361996) (lf 87971467526284) (lf 87971467526284)) (node (lf 127007083520195) (lf 909804097522712588) (lf 127007083520195) (lf 127007083520195)) (node (lf 62129789796432) (lf 7674593222366639472676) (lf 62129789796432) (lf 62129789796432)) (lf 1116978477548273692))) (node (node (node (lf 4630814725) (lf 116553870311468) (lf 4630814725) (lf 4630814725)) (node (lf 12416589991) (lf 7010438362724686807048) (lf 12416589991) (lf 12416589991)) (node (lf 101553310987325458780586000) (lf 7674728321559367811092) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3244321) (lf 7674755355251759988778) (lf 3244321) (lf 3244321))) (node (node (lf 1433739) (lf 1008926169741606966) (lf 1433739) (lf 1433739)) (node (lf 483379) (lf 7674701293364533772296) (lf 483379) (lf 483379)) (node (lf 69825498701915) (lf 909828289865531414) (lf 69825498701915) (lf 69825498701915)) (node (lf 900805696709787676) (lf 909831585313407038) (lf 900805696709787676) (lf 900805696709787676))) (node (node (lf 450583) (lf 8486484164185122619456) (lf 450583) (lf 450583)) (node (lf 106115288670369) (lf 7674566187574735667212) (lf 106115288670369) (lf 106115288670369)) (node (lf 1071983720075411622) (lf 6272631663363885400096) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 126453166161996)) (node (node (lf 10671579287) (lf 1144030862041284692) (lf 10671579287) (lf 10671579287)) (node (lf 44535120437257) (lf 8781325800401094754324) (lf 44535120437257) (lf 44535120437257)) (node (lf 2023543) (lf 882806693040783396) (lf 2023543) (lf 2023543)) (lf 8265006121918684200988))) (node (node (node (lf 581639) (lf 123152819290156) (lf 581639) (lf 581639)) (node (lf 90067113590792198824411146) (lf 8191047997842755108872) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 745555) (lf 6272586621870053474326) (lf 745555) (lf 745555)) (node (lf 3211569) (lf 882802290967740464) (lf 3211569) (lf 3211569))) (node (node (lf 5435957257) (lf 139646433361974) (lf 5435957257) (lf 5435957257)) (node (lf 1531963) (lf 8781559980984648679432) (lf 1531963) (lf 1531963)) (node (lf 140202699612319) (lf 891795196571336726) (lf 140202699612319) (lf 140202699612319)) (node (lf 136348770959404) (lf 8781560015069509140550) (lf 136348770959404) (lf 136348770959404))) (node (node (lf 85231410240267290920763402) (lf 1117002666804346952) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 15235342531) (lf 6494019602851450667020) (lf 15235342531) (lf 15235342531)) (node (lf 13282196222757368004680) (lf 8781442900588476366880) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 1117012563415990362)) (node (node (lf 87046201075363972919820304) (lf 1144037459110953056) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 50033081294923) (lf 6272613642368306118676) (lf 50033081294923) (lf 50033081294923)) (node (lf 8121139304) (lf 909817291662245924) (lf 8121139304) (lf 8121139304)) (lf 8043735265026314502172)))) (node (node (node (node (lf 286739) (lf 9371981903129110954012) (lf 286739) (lf 286739)) (node (lf 11208532131) (lf 6051162634893771505672) (lf 11208532131) (lf 11208532131)) (node (lf 6376005711) (lf 828753600833699860) (lf 6376005711) (lf 6376005711)) (node (lf 3252619) (lf 882796793409601574) (lf 3252619) (lf 3252619))) (node (node (lf 1663115) (lf 954868679756480566) (lf 1663115) (lf 1663115)) (node (lf 4228243499) (lf 828753600028393480) (lf 4228243499) (lf 4228243499)) (node (lf 64877494943814) (lf 828752501456273430) (lf 64877494943814) (lf 64877494943814)) (node (lf 3244363) (lf 107764488405060) (lf 3244363) (lf 3244363))) (node (node (lf 10134659219) (lf 8486511182484352008250) (lf 10134659219) (lf 10134659219)) (node (lf 69823350956087) (lf 5682272791614206427148) (lf 69823350956087) (lf 69823350956087)) (node (lf 6913040483) (lf 8191075029336124031002) (lf 6913040483) (lf 6913040483)) (lf 954865384912748602)) (node (node (lf 18143888187405) (lf 119854284357708) (lf 18143888187405) (lf 18143888187405)) (node (lf 116561655931012) (lf 7231979437793722482700) (lf 116561655931012) (lf 116561655931012)) (node (lf 17114718439) (lf 7674755349754201849888) (lf 17114718439) (lf 17114718439)) (lf 1144040757645852683))) (node (node (node (lf 1597587) (lf 954868679756480556) (lf 1597587) (lf 1597587)) (node (lf 1368103) (lf 7305577260705321746440) (lf 1368103) (lf 1368103)) (node (lf 16040714439) (lf 8781442893991406600212) (lf 16040714439) (lf 16040714439)) (node (lf 3244303) (lf 7231916403891613597738) (lf 3244303) (lf 3244303))) (node (node (lf 253969) (lf 1144024264971190326) (lf 253969) (lf 253969)) (node (lf 35737416622125) (lf 792708308187611144) (lf 35737416622125) (lf 35737416622125)) (node (lf 50033282596890) (lf 828755799991205910) (lf 50033282596890) (lf 50033282596890)) (node (lf 3162479) (lf 7305793463174249873470) (lf 3162479) (lf 3162479))) (node (node (lf 117108525670547) (lf 1008911876090331200) (lf 117108525670547) (lf 117108525670547)) (node (lf 9371810785588751483038) (lf 6493947545257412608012) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 57731273252903) (lf 999900282681540634) (lf 57731273252903) (lf 57731273252903)) (lf 981894679258415176)) (node (node (lf 4228128799) (lf 8486484175180238897236) (lf 4228128799) (lf 4228128799)) (node (lf 8486430125394151096454) (lf 5903633724897170210836) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 974947) (lf 7453250307880231714852) (lf 974947) (lf 974947)) (lf 954848888547098652))) (node (node (node (lf 13221568645) (lf 136347495530540) (lf 13221568645) (lf 13221568645)) (node (lf 11879620745) (lf 7674521149379438624776) (lf 11879620745) (lf 11879620745)) (node (lf 101553901350691461164236816) (lf 891794097059708948) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 3227941) (lf 8191291210914331230250) (lf 3227941) (lf 3227941))) (node (node (lf 1695879) (lf 1144034160575987766) (lf 1695879) (lf 1695879)) (node (lf 12550824083) (lf 7453367386077380771848) (lf 12550824083) (lf 12550824083)) (node (lf 69825498701855) (lf 1071957876451164182) (lf 69825498701855) (lf 69825498701855)) (node (lf 1116978478555529244) (lf 1071961172301643838) (lf 1116978478555529244) (lf 1116978478555529244))) (node (node (lf 10604437638) (lf 1008911876358930496) (lf 10604437638) (lf 10604437638)) (node (lf 869299194036617376) (lf 6272631652368769122316) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 62129454243941) (lf 738678306798600224) (lf 62129454243941) (lf 62129454243941)) (lf 1008922873824018516)) (node (node (lf 14966579351) (lf 1008926170815397978) (lf 14966579351) (lf 14966579351)) (node (lf 114912455614661) (lf 6272586620770541846548) (lf 114912455614661) (lf 114912455614661)) (node (lf 8523800679) (lf 101166076461092) (lf 8523800679) (lf 8523800679)) (lf 9150449837458353291292))) (node (node (node (lf 1630343) (lf 136347495727148) (lf 1630343) (lf 1630343)) (node (lf 10994520702000933650442) (lf 6493974564656153624584) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14295916739) (lf 7674539171474529533974) (lf 14295916739) (lf 14295916739)) (node (lf 3162431) (lf 7674755358550294872112) (lf 3162431) (lf 3162431))) (node (node (lf 9731940489) (lf 7822284280641524072506) (lf 9731940489) (lf 9731940489)) (node (lf 34088820293658) (lf 5534689831825006821388) (lf 34088820293658) (lf 34088820293658)) (node (lf 9371954918371161129118) (lf 909809595080851478) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 9328754742) (lf 999907975907491910) (lf 9328754742) (lf 9328754742))) (node (node (lf 87421711769747) (lf 9371927884122838220872) (lf 87421711769747) (lf 87421711769747)) (node (lf 42336097181763) (lf 7674611223571009454092) (lf 42336097181763) (lf 42336097181763)) (node (lf 1958059) (lf 909828290536620064) (lf 1958059) (lf 1958059)) (lf 1035951068658057312)) (node (node (lf 106113677893777) (lf 1144037459111051360) (lf 106113677893777) (lf 106113677893777)) (node (lf 12175256455500821782538) (lf 7231844334202947633172) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 2089087) (lf 7453250308979743342630) (lf 2089087) (lf 2089087)) (lf 9150539909450900865052)))) (node (node (node (node (lf 1138821) (lf 109955995058220) (lf 1138821) (lf 1138821)) (node (lf 11476983971) (lf 828739306377019400) (lf 11476983971) (lf 11476983971)) (node (lf 7449731147) (lf 8191102047635353419796) (lf 7449731147) (lf 7449731147)) (node (lf 3211529) (lf 891803992664358950) (lf 3211529) (lf 3211529))) (node (node (lf 42334217674757) (lf 1035933474257109046) (lf 42334217674757) (lf 42334217674757)) (node (lf 7449600047) (lf 7674593206973476683784) (lf 7449600047) (lf 7449600047)) (node (lf 16711852233) (lf 738672809240461334) (lf 16711852233) (lf 16711852233)) (node (lf 3178833) (lf 999907981276201030) (lf 3178833) (lf 3178833))) (node (node (lf 10403111059) (lf 1035930175722520634) (lf 10403111059) (lf 10403111059)) (node (lf 96114251527134608588390430) (lf 6493929530858903093260) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 15504007363) (lf 828752501724708890) (lf 15504007363) (lf 15504007363)) (lf 900825487650652224)) (node (node (lf 88521223397525) (lf 1117015860944044108) (lf 88521223397525) (lf 88521223397525)) (node (lf 5302198343) (lf 7453367388276404027404) (lf 5302198343) (lf 5302198343)) (node (lf 17114718383) (lf 8191291205416773091360) (lf 17114718383) (lf 17114718383)) (lf 1144050653250650119))) (node (node (node (lf 872488965) (lf 1116998268757737516) (lf 872488965) (lf 872488965)) (node (lf 88859811120685952352403462) (lf 666607518621007880) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 53331750412365) (lf 909828289731313684) (lf 53331750412365) (lf 53331750412365)) (node (lf 3162395) (lf 882806693443436586) (lf 3162395) (lf 3162395))) (node (node (lf 647215) (lf 139646433067062) (lf 647215) (lf 647215)) (node (lf 11216124826914795126800) (lf 909828288926007304) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 122060489244874) (lf 7305703369191469744150) (lf 122060489244874) (lf 122060489244874)) (node (lf 3342703) (lf 882809987549134910) (lf 3342703) (lf 3342703))) (node (node (lf 116558702747794) (lf 8043735284817523802176) (lf 116558702747794) (lf 116558702747794)) (node (lf 35738356162593) (lf 7305604284502109274124) (lf 35738356162593) (lf 35738356162593)) (node (lf 131407143526567) (lf 7453367395972985421850) (lf 131407143526567) (lf 131407143526567)) (lf 1035937872303685643)) (node (node (lf 6375596059) (lf 1008922871475208276) (lf 6375596059) (lf 6375596059)) (node (lf 1646665) (lf 6493929535256949604372) (lf 1646665) (lf 1646665)) (node (lf 64877763379250) (lf 828759099465662500) (lf 64877763379250) (lf 64877763379250)) (lf 1144000075715231772))) (node (node (node (lf 11074183301) (lf 116555749425196) (lf 11074183301) (lf 11074183301)) (node (lf 101166882275492) (lf 5903651732698609958920) (lf 101166882275492) (lf 101166882275492)) (node (lf 1008921229322158224) (lf 909808495569223700) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3309863) (lf 101166881767472) (lf 3309863) (lf 3309863))) (node (node (lf 7600842271574581133446) (lf 1117015860944044086) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3355738132) (lf 7453376393276635529224) (lf 3355738132) (lf 3355738132)) (node (lf 8523603999) (lf 7305793441184017317910) (lf 8523603999) (lf 8523603999)) (node (lf 116553870049291) (lf 7674755369545411149892) (lf 116553870049291) (lf 116553870049291))) (node (node (lf 2214764553) (lf 9371954901322555981888) (lf 2214764553) (lf 2214764553)) (node (lf 5033730115) (lf 7453223273088327909388) (lf 5033730115) (lf 5033730115)) (node (lf 62129454243913) (lf 7674593220167616217120) (lf 62129454243913) (lf 62129454243913)) (lf 1117009264881107028)) (node (node (lf 2214846493) (lf 1117012562409193562) (lf 2214846493) (lf 2214846493)) (node (lf 114912455614601) (lf 7231817312605183361044) (lf 114912455614601) (lf 114912455614601)) (node (lf 7986798647) (lf 7305793448880598712356) (lf 7986798647) (lf 7986798647)) (lf 8265042150715703230492))) (node (node (node (lf 9731907717) (lf 1144050653250650156) (lf 9731907717) (lf 9731907717)) (node (lf 26941055131685) (lf 7305631303900850290696) (lf 26941055131685) (lf 26941055131685)) (node (lf 981901281160872082) (lf 6493974572352735019030) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3309887) (lf 8191291214212866113584) (lf 3309887) (lf 3309887))) (node (node (lf 10805715081) (lf 8265042167208377647162) (lf 10805715081) (lf 10805715081)) (node (lf 105015911211163) (lf 6124985642184786214924) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332689952801) (lf 8781587010278994346006) (lf 53332689952801) (lf 53332689952801)) (node (lf 119856096297014) (lf 1071967769371410506) (lf 119856096297014) (lf 119856096297014))) (node (node (lf 120407060603027) (lf 109958679789640) (lf 120407060603027) (lf 120407060603027)) (node (lf 55531042054213) (lf 7305703363693911605260) (lf 55531042054213) (lf 55531042054213)) (node (lf 16040681643) (lf 8191210140623480274976) (lf 16040681643) (lf 16040681643)) (lf 1144037459110920199)) (node (node (lf 864779649745649808) (lf 1144040757645852772) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 14698504387) (lf 8191075026037589147668) (lf 14698504387) (lf 14698504387)) (node (lf 69826907979838) (lf 882806693175001126) (lf 69826907979838) (lf 69826907979838)) (lf 9150566931048665137180))))) (node (node (node (node (node (lf 90117) (lf 9150593952646429409308) (lf 90117) (lf 90117)) (node (lf 1008911880453062800) (lf 1144040757645934694) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 44535388872717) (lf 7305649324896429572116) (lf 44535388872717) (lf 44535388872717)) (node (lf 140204243271870) (lf 101166210678822) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 106507) (lf 102261292744758) (lf 106507) (lf 106507)) (node (lf 24741830492172) (lf 6272631650169745866760) (lf 24741830492172) (lf 24741830492172)) (node (lf 5704810516) (lf 7453205264187376533526) (lf 5704810516) (lf 5704810516)) (node (lf 3342661) (lf 936853188446388286) (lf 3342661) (lf 3342661))) (node (node (lf 14027202705) (lf 1116994970222952506) (lf 14027202705) (lf 14027202705)) (node (lf 102816283967642) (lf 7231790286609372577804) (lf 102816283967642) (lf 102816283967642)) (node (lf 6510215200) (lf 6272613645666841002010) (lf 6510215200) (lf 6510215200)) (lf 126453166161974)) (node (node (lf 8043618172539944263818) (lf 1117002666804641864) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 117111478853827) (lf 855785093665898508) (lf 117111478853827) (lf 117111478853827)) (node (lf 62129856897103) (lf 8191237162221244547104) (lf 62129856897103) (lf 62129856897103)) (lf 136348502524004))) (node (node (node (lf 1204359) (lf 6711328812) (lf 1204359) (lf 1204359)) (node (lf 8338730055520019054755) (lf 630578721601978376) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14027448519) (lf 7674611227969055965204) (lf 14027448519) (lf 14027448519)) (node (lf 3195149) (lf 8191291208715307974694) (lf 3195149) (lf 3195149))) (node (node (lf 81000834017453136398098442) (lf 954873077803057206) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 11745452199) (lf 7231889363602151653384) (lf 11745452199) (lf 11745452199)) (node (lf 16644735176) (lf 7305658333195195957270) (lf 16644735176) (lf 16644735176)) (node (lf 3162463) (lf 111063023288394) (lf 3162463) (lf 3162463))) (node (node (lf 7748434236364146507923) (lf 9371981919621785370682) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 140200686117039) (lf 7674521151578461880332) (lf 140200686117039) (lf 140200686117039)) (node (lf 57181383442500) (lf 6494019610548032061466) (lf 57181383442500) (lf 57181383442500)) (lf 981890281211904064)) (node (node (lf 87971467575444) (lf 126451354222668) (lf 87971467575444) (lf 87971467575444)) (node (lf 6912860231) (lf 891789699013197836) (lf 6912860231) (lf 6912860231)) (node (lf 62129856913457) (lf 6272640672762163413028) (lf 62129856913457) (lf 62129856913457)) (lf 1008892084880769052))) (node (node (node (lf 2483134469) (lf 109958679560236) (lf 2483134469) (lf 2483134469)) (node (lf 11879637157) (lf 6272568599774962565128) (lf 11879637157) (lf 11879637157)) (node (lf 62127843418185) (lf 7453340371076686266388) (lf 62127843418185) (lf 62127843418185)) (node (lf 3326235) (lf 7453340383171314171946) (lf 3326235) (lf 3326235))) (node (node (lf 1433745) (lf 116555749425206) (lf 1433745) (lf 1433745)) (node (lf 105564995960976) (lf 7231979435594699227144) (lf 105564995960976) (lf 105564995960976)) (node (lf 1826911) (lf 855785094336987158) (lf 1826911) (lf 1826911)) (node (lf 136348770959367) (lf 8781541996272953114686) (lf 136348770959367) (lf 136348770959367))) (node (node (lf 3691175955) (lf 9371900858127027437632) (lf 3691175955) (lf 3691175955)) (node (lf 106115691389105) (lf 7231844329804901122060) (lf 106115691389105) (lf 106115691389105)) (node (lf 135805189808295) (lf 8191264180520473935898) (lf 135805189808295) (lf 135805189808295)) (lf 6711509003)) (node (node (lf 10805829783) (lf 9150621005030519259220) (lf 10805829783) (lf 10805829783)) (node (lf 44535120453641) (lf 7674521155976508391444) (lf 44535120453641) (lf 44535120453641)) (node (lf 1859763) (lf 8191147092427720228900) (lf 1859763) (lf 1859763)) (lf 7379562406379015110684))) (node (node (node (lf 73735) (lf 1117012562409111596) (lf 73735) (lf 73735)) (node (lf 1400875) (lf 7305604282303086018568) (lf 1400875) (lf 1400875)) (node (lf 1728595) (lf 999880488116797460) (lf 1728595) (lf 1728595)) (node (lf 3260715) (lf 7453367408067613327408) (lf 3260715) (lf 3260715))) (node (node (lf 5435957261) (lf 1117019159478976566) (lf 5435957261) (lf 5435957261)) (node (lf 531454995955236886) (lf 7674755336560062316552) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 140202833862863) (lf 7453376400973216923670) (lf 140202833862863) (lf 140202833862863)) (node (lf 126453166161964) (lf 7674755370644922777670) (lf 126453166161964) (lf 126453166161964))) (node (node (lf 50031738724379) (lf 9372062987713613070400) (lf 50031738724379) (lf 50031738724379)) (node (lf 15235326147) (lf 6494001588452941152268) (lf 15235326147) (lf 15235326147)) (node (lf 66528037642313) (lf 7453277327278972731424) (lf 66528037642313) (lf 66528037642313)) (lf 1035947767908483083)) (node (node (lf 53330676293661) (lf 1144034160576168026) (lf 53330676293661) (lf 53330676293661)) (node (lf 14027399305) (lf 693635713455046676) (lf 14027399305) (lf 14027399305)) (node (lf 139654621749478) (lf 891802893152731172) (lf 139654621749478) (lf 139654621749478)) (lf 1008892084881031196)))) (node (node (node (node (lf 548871) (lf 1116978477548732444) (lf 548871) (lf 548871)) (node (lf 3422855203) (lf 5534653800828964536328) (lf 3422855203) (lf 3422855203)) (node (lf 1695823) (lf 8781388850795878055956) (lf 1695823) (lf 1695823)) (node (lf 3187075) (lf 855775195645329446) (lf 3187075) (lf 3187075))) (node (node (lf 1155211) (lf 1144016568389681206) (lf 1155211) (lf 1155211)) (node (lf 4228259887) (lf 7453223270889304653832) (lf 4228259887) (lf 4228259887)) (node (lf 117112082825364) (lf 8781370837496880168982) (lf 117112082825364) (lf 117112082825364)) (node (lf 3293511) (lf 909834889216999492) (lf 3293511) (lf 3293511))) (node (node (lf 1812111379) (lf 8265123232001670463546) (lf 1812111379) (lf 1812111379)) (node (lf 35738356244527) (lf 8191020978444014092300) (lf 35738356244527) (lf 35738356244527)) (node (lf 15101206689) (lf 7231844337501482516506) (lf 15101206689) (lf 15101206689)) (lf 136348770959414)) (node (node (lf 18143888236565) (lf 1144030862041055308) (lf 18143888236565) (lf 18143888236565)) (node (lf 109964384813188) (lf 936849886958714892) (lf 109964384813188) (lf 109964384813188)) (node (lf 13503584177088541343790) (lf 8191246169420499304480) (lf 13503584177088541343790) (lf 13503584177088541343790)) (lf 1117019160485757030))) (node (node (node (lf 1335435) (lf 1116994970222805036) (lf 1335435) (lf 1335435)) (node (lf 6778363941) (lf 6493920521460625080328) (lf 6778363941) (lf 6778363941)) (node (lf 14966972619) (lf 7453277320681902964756) (lf 14966972619) (lf 14966972619)) (node (lf 3326221) (lf 8781650069469870669862) (lf 3326221) (lf 3326221))) (node (node (lf 79174300680324) (lf 1035937872303685686) (lf 79174300680324) (lf 79174300680324)) (node (lf 16040452263) (lf 765686710423339016) (lf 16040452263) (lf 16040452263)) (node (lf 50033349713947) (lf 747680008495218710) (lf 50033349713947) (lf 50033349713947)) (node (lf 3211625) (lf 122058139566174) (lf 3211625) (lf 3211625))) (node (node (lf 5704491029) (lf 900825485301841984) (lf 5704491029) (lf 5704491029)) (node (lf 864796144299262110) (lf 6051225687487578062860) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1892455) (lf 882806692369694746) (lf 1892455) (lf 1892455)) (lf 109960491532360)) (node (node (lf 1302559) (lf 1144050653250650188) (lf 1302559) (lf 1302559)) (node (lf 127007486189767) (lf 936825695286984716) (lf 127007486189767) (lf 127007486189767)) (node (lf 62129789796400) (lf 828755800930730020) (lf 62129789796400) (lf 62129789796400)) (lf 837755296490635292))) (node (node (node (lf 9463472261) (lf 123151745384492) (lf 9463472261) (lf 9463472261)) (node (lf 11879637129) (lf 7231799291609604079624) (lf 11879637129) (lf 11879637129)) (node (lf 101553901283135817486237712) (lf 7453376399873705295892) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3277089) (lf 8191264189316566958122) (lf 3277089) (lf 3277089))) (node (node (lf 1695883) (lf 119853479051318) (lf 1695883) (lf 1695883)) (node (lf 417811) (lf 8191210127429340741640) (lf 417811) (lf 417811)) (node (lf 6510338127) (lf 936849887629803542) (lf 6510338127) (lf 6510338127)) (node (lf 954848892238331932) (lf 8191291221909447508030) (lf 954848892238331932) (lf 954848892238331932))) (node (node (lf 86871553228934) (lf 981890279399964736) (lf 86871553228934) (lf 86871553228934)) (node (lf 106115624272048) (lf 8191075021639542636556) (lf 106115624272048) (lf 106115624272048)) (node (lf 1108012517094375590) (lf 7305649331493499338784) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 9329049676)) (node (node (lf 12819095707) (lf 9372062998708729348180) (lf 12819095707) (lf 12819095707)) (node (lf 57729259970569) (lf 5903651739295679725588) (lf 57729259970569) (lf 57729259970569)) (node (lf 8523817079) (lf 891813892295540772) (lf 8523817079) (lf 8523817079)) (lf 864776897073512476))) (node (node (node (lf 1122439) (lf 1117015860944044076) (lf 1122439) (lf 1122439)) (node (lf 10994466657705893576714) (lf 693629116385280008) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 680003) (lf 7010456384819777716246) (lf 680003) (lf 680003)) (node (lf 3244337) (lf 7453376415266868084784) (lf 3244337) (lf 3244337))) (node (node (lf 3288604689) (lf 1144050653250650166) (lf 3288604689) (lf 3288604689)) (node (lf 34638576050203) (lf 8191291192222633558024) (lf 34638576050203) (lf 34638576050203)) (node (lf 1144037465621479630) (lf 8781541974282720559126) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 102263909990454) (lf 8191291226307494019142) (lf 102263909990454) (lf 102263909990454))) (node (node (lf 85232590831888008332066826) (lf 8043735289215570313288) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 14161633475) (lf 828755799320117260) (lf 14161633475) (lf 14161633475)) (node (lf 13282196226605860044872) (lf 855785095008075808) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 1117012563684425818)) (node (node (lf 106113677910173) (lf 1035951067114553440) (lf 106113677910173) (lf 106113677910173)) (node (lf 50032947060803) (lf 6493974571253223391252) (lf 50032947060803) (lf 50032947060803)) (node (lf 991350) (lf 8191291207615796346916) (lf 991350) (lf 991350)) (lf 954848889621086236)))) (node (node (node (node (lf 548899) (lf 1116978477548830748) (lf 548899) (lf 548899)) (node (lf 11476967587) (lf 6124949611188743929864) (lf 11476967587) (lf 11476967587)) (node (lf 7449747535) (lf 7305658332095684329492) (lf 7449747535) (lf 7449747535)) (node (lf 3293443) (lf 7453376409769309945894) (lf 3293443) (lf 3293443))) (node (node (lf 1155085) (lf 981890277923356726) (lf 1155085) (lf 1155085)) (node (lf 7449468971) (lf 7010510420318724866056) (lf 7449468971) (lf 7449468971)) (node (lf 64877494943766) (lf 7305649325995941199894) (lf 64877494943766) (lf 64877494943766)) (node (lf 3260747) (lf 1071964475802632260) (lf 3260747) (lf 3260747))) (node (node (lf 10403094675) (lf 1008908578629353530) (lf 10403094675) (lf 10403094675)) (node (lf 69823216705591) (lf 6051207673089068548108) (lf 69823216705591) (lf 69823216705591)) (node (lf 6778806339) (lf 720660609754202138) (lf 6778806339) (lf 6778806339)) (lf 1035930178205564986)) (node (node (lf 17594132414484) (lf 1117012562409111628) (lf 17594132414484) (lf 17594132414484)) (node (lf 1630279) (lf 7453340366678639755276) (lf 1630279) (lf 1630279)) (node (lf 16040911055) (lf 8191264183819008819232) (lf 16040911055) (lf 16040911055)) (lf 1144040758518464614))) (node (node (node (lf 1597603) (lf 981890277923356716) (lf 1597603) (lf 1597603)) (node (lf 10846928735012479320070) (lf 7453151213295266594824) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 16040845519) (lf 855785094202769428) (lf 16040845519) (lf 16040845519)) (node (lf 3260687) (lf 7453277332776530870314) (lf 3260687) (lf 3260687))) (node (node (lf 647185) (lf 116553870311478) (lf 647185) (lf 647185)) (node (lf 62126769446957) (lf 855785093397463048) (lf 62126769446957) (lf 62126769446957)) (node (lf 122610245066955) (lf 7453250300183650320406) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244399) (lf 7453367415764194721854) (lf 3244399) (lf 3244399))) (node (node (lf 117108525670533) (lf 105559827775552) (lf 117108525670533) (lf 117108525670533)) (node (lf 1144019871287591070) (lf 828747003226963980) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 61029808136231) (lf 101165405372442) (lf 61029808136231) (lf 61029808136231)) (lf 1008916276754251848)) (node (node (lf 6375612447) (lf 981901274516242516) (lf 6375612447) (lf 6375612447)) (node (lf 1035937878814244998) (lf 6051207677487115059220) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 974931) (lf 7674611236765148987428) (lf 974931) (lf 974931)) (lf 981870486713974812))) (node (node (node (lf 10000375941) (lf 139646433067052) (lf 10000375941) (lf 10000375941)) (node (lf 12416491657) (lf 8191029983444245594120) (lf 12416491657) (lf 12416491657)) (node (lf 123709085573321) (lf 8781541973183208931348) (lf 123709085573321) (lf 123709085573321)) (node (lf 3162407) (lf 855785096081817648) (lf 3162407) (lf 3162407))) (node (node (lf 1433759) (lf 123152013983798) (lf 1433759) (lf 1433759)) (node (lf 102266595197074) (lf 7674728314962298044424) (lf 102266595197074) (lf 102266595197074)) (node (lf 6376087631) (lf 7453340372176197894166) (lf 6376087631) (lf 6376087631)) (node (lf 1116978478823964700) (lf 7674737355146901635140) (lf 1116978478823964700) (lf 1116978478823964700))) (node (node (lf 2214780949) (lf 8486511185782886891584) (lf 2214780949) (lf 2214780949)) (node (lf 106115221553312) (lf 6493992581253686394892) (lf 106115221553312) (lf 106115221553312)) (node (lf 66527500755045) (lf 828753601639006240) (lf 66527500755045) (lf 66527500755045)) (lf 116554944118795)) (node (node (lf 14966841503) (lf 9150593986731289870426) (lf 14966841503) (lf 14966841503)) (node (lf 13490512069) (lf 6493947549655459119124) (lf 13490512069) (lf 13490512069)) (node (lf 1040503) (lf 7453340379872779288612) (lf 1040503) (lf 1040503)) (lf 9371810766343270563868))) (node (node (node (lf 1122313) (lf 126451354222636) (lf 1122313) (lf 1122313)) (node (lf 12550791339) (lf 828750301493461000) (lf 12550791339) (lf 12550791339)) (node (lf 14295916691) (lf 8191048005539336503318) (lf 14295916691) (lf 14295916691)) (node (lf 3211583) (lf 8191264192615101841456) (lf 3211583) (lf 3211583))) (node (node (lf 10805715085) (lf 8265006138411358617658) (lf 10805715085) (lf 10805715085)) (node (lf 32438948806682) (lf 5682263784414951669772) (lf 32438948806682) (lf 32438948806682)) (node (lf 1144037465621381278) (lf 8781559988681230073878) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 116557292929078) (lf 8781650087062056714310) (lf 116557292929078) (lf 116557292929078))) (node (node (lf 102815008792731) (lf 1008916274405441608) (lf 102815008792731) (lf 102815008792731)) (node (lf 55530505150531) (lf 765688909446594572) (lf 55530505150531) (lf 55530505150531)) (node (lf 1859787) (lf 936849888300892192) (lf 1859787) (lf 1859787)) (lf 1035951066443415563)) (node (node (lf 123705863938193) (lf 9372063005305799114848) (lf 123705863938193) (lf 123705863938193)) (node (lf 12175256455500754599946) (lf 7305631310497920057364) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 69826438225983) (lf 828759099599880230) (lf 69826438225983) (lf 69826438225983)) (lf 9371900838335818137628)))) (node (node (node (node (lf 1204357) (lf 5100716076) (lf 1204357) (lf 1204357)) (node (lf 12013854883) (lf 7010393326728413020168) (lf 12013854883) (lf 12013854883)) (node (lf 6375989319) (lf 8781397857995132813332) (lf 6375989319) (lf 6375989319)) (node (lf 3227913) (lf 7674755353052736733222) (lf 3227913) (lf 3227913))) (node (node (lf 42334217805837) (lf 105560632983606) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879702699) (lf 8191102041038283653128) (lf 11879702699) (lf 11879702699)) (node (lf 16711950537) (lf 8781388851895389683734) (lf 16711950537) (lf 16711950537)) (node (lf 3211601) (lf 108864000032838) (lf 3211601) (lf 3211601))) (node (node (lf 12013723795) (lf 102262098395194) (lf 12013723795) (lf 12013723795)) (node (lf 96114251522628260181950494) (lf 828744804203675660) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15504007331) (lf 7453223280784909303834) (lf 15504007331) (lf 15504007331)) (lf 900825483422728203)) (node (node (lf 88521223397517) (lf 1144037459110920268) (lf 88521223397517) (lf 88521223397517)) (node (lf 56630151028807) (lf 7674728317161321299980) (lf 56630151028807) (lf 56630151028807)) (node (lf 140203773452495) (lf 936836690403262496) (lf 140203773452495) (lf 140203773452495)) (lf 1144050653854679160))) (node (node (node (lf 1409359877) (lf 109956263641132) (lf 1409359877) (lf 1409359877)) (node (lf 11745419427) (lf 5682272789415183171592) (lf 11745419427) (lf 11745419427)) (node (lf 62127843434573) (lf 936849887495585812) (lf 62127843434573) (lf 62127843434573)) (node (lf 3195163) (lf 891813892698193962) (lf 3195163) (lf 3195163))) (node (node (lf 81605370723245044590002182) (lf 981901273039798326) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 91882494649641645491191824) (lf 936849886690279432) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 122060489244826) (lf 7453277321781414592534) (lf 122060489244826) (lf 122060489244826)) (node (lf 3252619) (lf 7453376422963449479230) (lf 3252619) (lf 3252619))) (node (node (lf 116558232961156) (lf 954868680830386240) (lf 116558232961156) (lf 116558232961156)) (node (lf 4362584112) (lf 7453178237092054122508) (lf 4362584112) (lf 4362584112)) (node (lf 127008828350631) (lf 7674728324857902694426) (lf 127008828350631) (lf 127008828350631)) (lf 1117002667811340360)) (node (node (lf 4228112407) (lf 9150593983432754987092) (lf 4228112407) (lf 4228112407)) (node (lf 44535120453701) (lf 828744804740546580) (lf 44535120453701) (lf 44535120453701)) (node (lf 2023651) (lf 7010555471708161441828) (lf 2023651) (lf 2023651)) (lf 7084387479601361141788))) (node (node (node (lf 13221666949) (lf 1117009263874179116) (lf 13221666949) (lf 13221666949)) (node (lf 96768164659336) (lf 6051225685288554807304) (lf 96768164659336) (lf 96768164659336)) (node (lf 114912791167120) (lf 8781559987581718446100) (lf 114912791167120) (lf 114912791167120)) (node (lf 3326247) (lf 7305766433879904206896) (lf 3326247) (lf 3326247))) (node (node (lf 1187857) (lf 1144037459110920246) (lf 1187857) (lf 1187857)) (node (lf 294932) (lf 7674737322161552801800) (lf 294932) (lf 294932)) (node (lf 105785658228184424664121374) (lf 7453367393773962166294) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 116557561364524) (lf 909834883848290372) (lf 116557561364524) (lf 116557561364524))) (node (node (lf 2147663892) (lf 1116998268758032448) (lf 2147663892) (lf 2147663892)) (node (lf 5033746499) (lf 7674584201973245181964) (lf 5033746499) (lf 5033746499)) (node (lf 66527500755017) (lf 747685506053357600) (lf 66527500755017) (lf 66527500755017)) (lf 1117009265149542484)) (node (node (lf 6509830175) (lf 1144034160576069722) (lf 6509830175) (lf 6509830175)) (node (lf 13490512009) (lf 7305604288900155785236) (lf 13490512009) (lf 13490512009)) (node (lf 974903) (lf 7674728330355460833316) (lf 974903) (lf 974903)) (lf 900805694092541980))) (node (node (node (lf 13490004101) (lf 900822184887795766) (lf 13490004101) (lf 13490004101)) (node (lf 26941055131661) (lf 7453205256490795139080) (lf 26941055131661) (lf 26941055131661)) (node (lf 1744981) (lf 828750302432985110) (lf 1744981) (lf 1744981)) (node (lf 3350935) (lf 936845486496284720) (lf 3350935) (lf 3350935))) (node (node (lf 11879456905) (lf 900822186766958650) (lf 11879456905) (lf 11879456905)) (node (lf 102816351084699) (lf 6272559594774731063308) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510329936) (lf 999881587628425238) (lf 6510329936) (lf 6510329936)) (node (lf 123154362794038) (lf 999913473465630800) (lf 123154362794038) (lf 123154362794038))) (node (node (lf 120409073885339) (lf 1117002666804543560) (lf 120409073885339) (lf 120409073885339)) (node (lf 55531042086981) (lf 7453277316283856453644) (lf 55531042086981) (lf 55531042086981)) (node (lf 15235375275) (lf 855771897110446112) (lf 15235375275) (lf 15235375275)) (lf 1144037459983581280)) (node (node (lf 1008894837821505680) (lf 136347495825508) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 981897982089117834) (lf 720657311219318804) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 140204310388959) (lf 891813892429758502) (lf 140204310388959) (lf 140204310388959)) (lf 9371927859933582409756))))) (node (node (node (node (node (lf 155653) (lf 9371954881531346681884) (lf 155653) (lf 155653)) (node (lf 1335331) (lf 9372063008604333998182) (lf 1335331) (lf 1335331)) (node (lf 43985633099844) (lf 7453223277486374420500) (lf 43985633099844) (lf 43985633099844)) (node (lf 140204243140798) (lf 1071957877524906022) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 221195) (lf 1035930175722176566) (lf 221195) (lf 221195)) (node (lf 1433647) (lf 6493992579054663139336) (lf 1433647) (lf 1433647)) (node (lf 14295916741) (lf 7674566193072293806102) (lf 14295916741) (lf 14295916741)) (node (lf 3162439) (lf 999903583229689918) (lf 3162439) (lf 3162439))) (node (node (lf 7674638256168252833928) (lf 1144016568389828666) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 855786745484361882) (lf 7305577262904345001996) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15101321425) (lf 6493974574551758274586) (lf 15101321425) (lf 15101321425)) (lf 7516635147)) (node (node (lf 8043618171440365453450) (lf 1144024264971518024) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 117111478853765) (lf 882806691430170636) (lf 117111478853765) (lf 117111478853765)) (node (lf 62129856897071) (lf 882793494874718240) (lf 62129856897071) (lf 62129856897071)) (lf 136348770959460))) (node (node (node (lf 1335431) (lf 7516635180) (lf 1335431) (lf 1335431)) (node (lf 1351717) (lf 5534689829625983565832) (lf 1351717) (lf 1351717)) (node (lf 14966989007) (lf 765693307493105684) (lf 14966989007) (lf 14966989007)) (node (lf 3244301) (lf 936839988938145830) (lf 3244301) (lf 3244301))) (node (node (lf 86321394720901) (lf 981894675969933366) (lf 86321394720901) (lf 86321394720901)) (node (lf 12819226795) (lf 7305676339897124077576) (lf 12819226795) (lf 12819226795)) (node (lf 16644833480) (lf 7453232285785140805654) (lf 16644833480) (lf 16644833480)) (node (lf 3277151) (lf 999913478834339920) (lf 3277151) (lf 3277151))) (node (node (lf 1220629) (lf 1116994970223247418) (lf 1220629) (lf 1220629)) (node (lf 140200686117023) (lf 675616916899020812) (lf 140200686117023) (lf 140200686117023)) (node (lf 57181383442468) (lf 7010528444612839030810) (lf 57181383442468) (lf 57181383442468)) (lf 1035933476472012864)) (node (node (lf 87971467575436) (lf 1117019159478976588) (lf 87971467575436) (lf 87971467575436)) (node (lf 98531217785703672605851654) (lf 7674755338759085572108) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129856716849) (lf 828753601907441700) (lf 62129856716849) (lf 62129856716849)) (lf 85768618213404))) (node (node (node (lf 4630618117) (lf 1117002666804314156) (lf 4630618117) (lf 4630618117)) (node (lf 12416508069) (lf 6493929528659879837704) (lf 12416508069) (lf 12416508069)) (node (lf 62128917192781) (lf 7674701299961603538964) (lf 62128917192781) (lf 62128917192781)) (node (lf 3178785) (lf 7453367404769078444074) (lf 3178785) (lf 3178785))) (node (node (lf 1695889) (lf 1117009263874179126) (lf 1695889) (lf 1695889)) (node (lf 1466419) (lf 7305766411889671651336) (lf 1466419) (lf 1466419)) (node (lf 6510338139) (lf 882806692101259286) (lf 6510338139) (lf 6510338139)) (node (lf 85771235459100) (lf 7674755366246876266558) (lf 85771235459100) (lf 85771235459100))) (node (node (lf 3691241495) (lf 8265123235300205346880) (lf 3691241495) (lf 3691241495)) (node (lf 106115691389089) (lf 7305631306099873546252) (lf 106115691389089) (lf 106115691389089)) (node (lf 1108016365720846534) (lf 909811794104107034) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 9328951372)) (node (node (lf 12819112095) (lf 9371981933915436531796) (lf 12819112095) (lf 12819112095)) (node (lf 57729259986953) (lf 8191029990041315360788) (lf 57729259986953) (lf 57729259986953)) (node (lf 1728691) (lf 792723701350400036) (lf 1728691) (lf 1728691)) (lf 7822284264148849655836))) (node (node (node (lf 188423) (lf 123152013983788) (lf 188423) (lf 188423)) (node (lf 32438747504683) (lf 7453178234893030866952) (lf 32438747504683) (lf 32438747504683)) (node (lf 696403) (lf 5903651740395191353366) (lf 696403) (lf 696403)) (node (lf 3309867) (lf 7674728336952530599984) (lf 3309867) (lf 3309867))) (node (node (lf 2214731785) (lf 1144040757645852726) (lf 2214731785) (lf 2214731785)) (node (lf 16711688377) (lf 8191264170624869285896) (lf 16711688377) (lf 16711688377)) (node (lf 140202833862815) (lf 7674737329858134196246) (lf 140202833862815) (lf 140202833862815)) (node (lf 7516553227) (lf 8191264204709729747014) (lf 7516553227) (lf 7516553227))) (node (node (lf 50031738740763) (lf 981894675969966152) (lf 50031738740763) (lf 50031738740763)) (node (lf 13624729795) (lf 828753600296828940) (lf 13624729795) (lf 13624729795)) (node (lf 13282196226605860044900) (lf 7674638256163890004000) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 1035947770391609434)) (node (node (lf 6509830161) (lf 9372063002007264231514) (lf 6509830161) (lf 6509830161)) (node (lf 936859236700815496) (lf 6051252713483388846100) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 2039929) (lf 7674755351953225105444) (lf 2039929) (lf 2039929)) (lf 85769423781916)))) (node (node (node (node (lf 286731) (lf 1035913683719208988) (lf 286731) (lf 286731)) (node (lf 6644080675) (lf 5682227753418909384712) (lf 6644080675) (lf 6644080675)) (node (lf 5436465227) (lf 6272640663966070390804) (lf 5436465227) (lf 5436465227)) (node (lf 3195139) (lf 8781505954281794551846) (lf 3195139) (lf 3195139))) (node (node (lf 1269899) (lf 900825483422728246) (lf 1269899) (lf 1269899)) (node (lf 7449485359) (lf 8191093033839028895752) (lf 7449485359) (lf 7449485359)) (node (lf 5570617367) (lf 6272631657866327261206) (lf 5570617367) (lf 5570617367)) (node (lf 3162443) (lf 936856486981271620) (lf 3162443) (lf 3162443))) (node (node (lf 1812127763) (lf 9150566947541339553850) (lf 1812127763) (lf 1812127763)) (node (lf 35738356244511) (lf 666609717644263436) (lf 35738356244511) (lf 35738356244511)) (node (lf 123709957996704) (lf 7305631313796454940698) (lf 123709957996704) (lf 123709957996704)) (lf 139647037456438)) (node (node (lf 18143888236557) (lf 1008926169741606988) (lf 18143888236557) (lf 18143888236557)) (node (lf 954873085387358340) (lf 999900281742016524) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 110621361578709332299202606) (lf 891800694129475616) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 1117019159478976523))) (node (node (node (lf 1597579) (lf 900825483422728236) (lf 1597579) (lf 1597579)) (node (lf 10773348923200854310916) (lf 828743704423596040) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 16040714443) (lf 7674638249566820237332) (lf 16040714443) (lf 16040714443)) (node (lf 3162383) (lf 828759099868315690) (lf 3162383) (lf 3162383))) (node (node (lf 85771571798154) (lf 109958679560246) (lf 85771571798154) (lf 85771571798154)) (node (lf 16040583343) (lf 7305703361494888349704) (lf 16040583343) (lf 16040583343)) (node (lf 51683154083914) (lf 8781397859094644441110) (lf 51683154083914) (lf 51683154083914)) (node (lf 3309929) (lf 1071978769453793374) (lf 3309929) (lf 3309929))) (node (node (lf 696341) (lf 9371846814931498893376) (lf 696341) (lf 696341)) (node (lf 1144019871287689390) (lf 6125012663782550487052) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 61029942616135) (lf 909828290133966874) (lf 61029942616135) (lf 61029942616135)) (lf 954873081225707592)) (node (node (lf 2214846491) (lf 8265123246295321624660) (lf 2214846491) (lf 2214846491)) (node (lf 127007486173379) (lf 8781587004781436207116) (lf 127007486173379) (lf 127007486173379)) (node (lf 62129789599792) (lf 7010528450110397169700) (lf 62129789599792) (lf 62129789599792)) (lf 864776894657511452))) (node (node (node (lf 10000343173) (lf 126450682921004) (lf 10000343173) (lf 10000343173)) (node (lf 12416508041) (lf 7305586267904576503816) (lf 12416508041) (lf 12416508041)) (node (lf 101553901350691461298487312) (lf 7674737328758622568468) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3326241) (lf 909820590197129258) (lf 3326241) (lf 3326241))) (node (node (lf 1302663) (lf 119854284357686) (lf 1302663) (lf 1302663)) (node (lf 3959873587) (lf 855758702970912776) (lf 3959873587) (lf 3959873587)) (node (lf 8523620447) (lf 999900282413105174) (lf 8523620447) (lf 8523620447)) (node (lf 981870490002604060) (lf 936853183077679166) (lf 981870490002604060) (lf 981870490002604060))) (node (node (lf 86871553228934) (lf 9150566950839874437184) (lf 86871553228934) (lf 86871553228934)) (node (lf 106115624272032) (lf 720652913172807692) (lf 106115624272032) (lf 106115624272032)) (node (lf 1108016365720617126) (lf 7453223284083444187168) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 136348770959436)) (node (node (lf 14966579355) (lf 1008926170010091610) (lf 14966579355) (lf 14966579355)) (node (lf 57729796874249) (lf 6051225691885624573972) (lf 57729796874249) (lf 57729796874249)) (node (lf 991351) (lf 909828290805055524) (lf 991351) (lf 991351)) (lf 8486367050803601473564))) (node (node (node (lf 1237127) (lf 1144037459110920236) (lf 1237127) (lf 1237127)) (node (lf 10994520702001000833034) (lf 6051252706886319079432) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 679955) (lf 7231817313704694988822) (lf 679955) (lf 679955)) (node (lf 3309873) (lf 7674737344151785357360) (lf 3309873) (lf 3309873))) (node (node (lf 5436088337) (lf 7379562422871689527354) (lf 5436088337) (lf 5436088337)) (node (lf 32439015923739) (lf 936823496263729160) (lf 32439015923739) (lf 32439015923739)) (node (lf 1008928926708908190) (lf 7674755344256643710998) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 105562176487478) (lf 936857581124190278) (lf 105562176487478) (lf 105562176487478))) (node (node (lf 85232590957989897477251082) (lf 954873078876897352) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 8338874188302428700867) (lf 7305676342096147333132) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1958115) (lf 882806692772347936) (lf 1958115) (lf 1958115)) (lf 1144034161448697946)) (node (node (lf 123705863954589) (lf 9371981940512506298464) (lf 123705863954589) (lf 123705863954589)) (node (lf 99739700883462732043010058) (lf 828750302298767380) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16712130745) (lf 936838889426518052) (lf 16712130745) (lf 16712130745)) (lf 8486457122796149047324)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9372062967922403770396) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12013838499) (lf 6272523563778688778248) (lf 12013838499) (lf 12013838499)) (node (lf 5302214727) (lf 7453232284685629177876) (lf 5302214727) (lf 5302214727)) (node (lf 3318163) (lf 7674737338654227218470) (lf 3318163) (lf 3318163))) (node (node (lf 24740957921293) (lf 1008911876090232886) (lf 24740957921293) (lf 24740957921293)) (node (lf 4228243495) (lf 7305658325498614562824) (lf 4228243495) (lf 4228243495)) (node (lf 15101239497) (lf 7453223278585886048278) (lf 15101239497) (lf 15101239497)) (node (lf 3293515) (lf 909835988728627270) (lf 3293515) (lf 3293515))) (node (node (lf 12013707411) (lf 9150593969139103825978) (lf 12013707411) (lf 12013707411)) (node (lf 96111964126363120197550110) (lf 6124994649384040972300) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6913024067) (lf 6272631660065350516762) (lf 6913024067) (lf 6913024067)) (lf 1116994971229945914)) (node (node (lf 15944663597068) (lf 1144034160575987788) (lf 15944663597068) (lf 15944663597068)) (node (lf 43435608825923) (lf 855760901994168332) (lf 43435608825923) (lf 43435608825923)) (node (lf 16040911023) (lf 909815092638990368) (lf 16040911023) (lf 16040911023)) (lf 136347495825419))) (node (node (node (lf 7158066364012550996100) (lf 1008911876090232876) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10847144907794593103878) (lf 7674512142180183867400) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1712209) (lf 882806691967041556) (lf 1712209) (lf 1712209)) (node (lf 3293455) (lf 7674638261661448142890) (lf 3293455) (lf 3293455))) (node (node (lf 385055) (lf 119852807847990) (lf 385055) (lf 385055)) (node (lf 62126769446929) (lf 882806691161735176) (lf 62126769446929) (lf 62126769446929)) (node (lf 122610245066907) (lf 8191120063133374562326) (lf 122610245066907) (lf 122610245066907)) (node (lf 3285391) (lf 7674728344649111994430) (lf 3285391) (lf 3285391))) (node (node (lf 85771907383428) (lf 1116998268757835840) (lf 85771907383428) (lf 85771907383428)) (node (lf 1144019321196232862) (lf 7010456379322219577356) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 4353927054535982596166) (lf 7453340374375221149722) (lf 4353927054535982596166) (lf 4353927054535982596166)) (lf 109957874253835)) (node (node (lf 2080595991) (lf 9150566961834990714964) (lf 2080595991) (lf 2080595991)) (node (lf 1035941177416278150) (lf 6124994653782087483412) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 811091) (lf 8191120070829955956772) (lf 811091) (lf 811091)) (lf 85769423601692))) (node (node (node (lf 11074117765) (lf 981901273039798316) (lf 11074117765) (lf 11074117765)) (node (lf 12416589961) (lf 675614717875765256) (lf 12416589961) (lf 12416589961)) (node (lf 123709085524113) (lf 7674755343157132083220) (lf 123709085524113) (lf 123709085524113)) (node (lf 3211559) (lf 909828291610361904) (lf 3211559) (lf 3211559))) (node (node (lf 1695903) (lf 1035951066443415606) (lf 1695903) (lf 1695903)) (node (lf 409636) (lf 8191237149027105013768) (lf 409636) (lf 409636)) (node (lf 8523604059) (lf 8191210135125922136086) (lf 8523604059) (lf 8523604059)) (node (lf 9328574508) (lf 8191246189211708604484) (lf 9328574508) (lf 9328574508))) (node (node (lf 1543675913) (lf 1008911877164236864) (lf 1543675913) (lf 1543675913)) (node (lf 1597507) (lf 828752500785184780) (lf 1597507) (lf 1597507)) (node (lf 57731273498697) (lf 7305658338692754096160) (lf 57731273498697) (lf 57731273498697)) (lf 1035944471588290644)) (node (node (lf 8191210140627843104918) (lf 9371954915616207143002) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 110514274869385) (lf 828747003763834900) (lf 110514274869385) (lf 110514274869385)) (node (lf 8523800631) (lf 8191210142822503530532) (lf 8523800631) (lf 8523800631)) (lf 7822320292945868685340))) (node (node (node (lf 4899020805) (lf 1117019159478976556) (lf 4899020805) (lf 4899020805)) (node (lf 12550758563) (lf 7010483398720960593928) (lf 12550758563) (lf 12550758563)) (node (lf 14698569923) (lf 6051252714582900473878) (lf 14698569923) (lf 14698569923)) (node (lf 3244351) (lf 909823888732012592) (lf 3244351) (lf 3244351))) (node (node (lf 11879456909) (lf 864793389747929146) (lf 11879456909) (lf 11879456909)) (node (lf 105015911276715) (lf 5903624713299868942348) (lf 105015911276715) (lf 105015911276715)) (node (lf 1144036915530023070) (lf 8191291199919214952470) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 116557561364534) (lf 8191291228506517274698) (lf 116557561364534) (lf 116557561364534))) (node (node (lf 120407194837147) (lf 1008916275210747976) (lf 120407194837147) (lf 120407194837147)) (node (lf 46734412161093) (lf 828759097855049740) (lf 46734412161093) (lf 46734412161093)) (node (lf 1663147) (lf 101165808025632) (lf 1663147) (lf 1663147)) (lf 1117015861950873696)) (node (node (lf 123708011454621) (lf 126451354222692) (lf 123708011454621) (lf 123708011454621)) (node (lf 13893198019) (lf 7453205263087864905748) (lf 13893198019) (lf 13893198019)) (node (lf 69826908110942) (lf 7453277330577507614758) (lf 69826908110942) (lf 69826908110942)) (lf 8265123215508996046876)))) (node (node (node (node (lf 1335429) (lf 116553870131244) (lf 1335429) (lf 1335429)) (node (lf 15235080355) (lf 7305541231908302716936) (lf 15235080355) (lf 15235080355)) (node (lf 7449731143) (lf 6494019607249497178132) (lf 7449731143) (lf 7449731143)) (node (lf 3293449) (lf 8191264187117543702566) (lf 3293449) (lf 3293449))) (node (node (lf 80999653353768227677749252) (lf 1116998268757737526) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879702695) (lf 8781397851398063046664) (lf 11879702695) (lf 11879702695)) (node (lf 136354475966664) (lf 6272640665065582018582) (lf 136354475966664) (lf 136354475966664)) (node (lf 3244369) (lf 1071965575314260038) (lf 3244369) (lf 3244369))) (node (node (lf 14161207443) (lf 1116994970223149114) (lf 14161207443) (lf 14161207443)) (node (lf 106115691405487) (lf 7231799293808627335180) (lf 106115691405487) (lf 106115691405487)) (node (lf 1859779) (lf 6272640667264605274138) (lf 1859779) (lf 1859779)) (lf 900825487919087680)) (node (node (lf 86322065875085) (lf 126450683117644) (lf 86322065875085) (lf 86322065875085)) (node (lf 6912811079) (lf 8191237151226128269324) (lf 6912811079) (lf 6912811079)) (node (lf 140203773452463) (lf 8781587015776552484896) (lf 140203773452463) (lf 140203773452463)) (lf 1144050654123114616))) (node (node (node (lf 2483101701) (lf 954873077803057196) (lf 2483101701) (lf 2483101701)) (node (lf 15503515811) (lf 5903633718300100444168) (lf 15503515811) (lf 15503515811)) (node (lf 62127843434569) (lf 999900282278887444) (lf 62127843434569) (lf 62127843434569)) (node (lf 3244315) (lf 909828291207708714) (lf 3244315) (lf 3244315))) (node (node (lf 1187979) (lf 1008922871206674486) (lf 1187979) (lf 1187979)) (node (lf 11216124835161333678096) (lf 999900281473581064) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 122060489179290) (lf 7674638250666331865110) (lf 122060489179290) (lf 122060489179290)) (node (lf 3187075) (lf 7674737351848366751806) (lf 3187075) (lf 3187075))) (node (node (lf 954848892909928580) (lf 8486457142587358347328) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4362584096) (lf 693631315408535564) (lf 4362584096) (lf 4362584096)) (node (lf 135805726941383) (lf 882790196339834906) (lf 135805726941383) (lf 135805726941383)) (lf 1117002666804314123)) (node (node (lf 6375596055) (lf 1117009263874310228) (lf 6375596055) (lf 6375596055)) (node (lf 57729259987013) (lf 7010438369321756573716) (lf 57729259987013) (lf 57729259987013)) (node (lf 2023635) (lf 7231916400593078714404) (lf 2023635) (lf 2023635)) (lf 7379535384781250838556))) (node (node (node (lf 13221798021) (lf 1144030862041055276) (lf 13221798021) (lf 13221798021)) (node (lf 101166211170440) (lf 6125012661583527231496) (lf 101166211170440) (lf 101166211170440)) (node (lf 123159329751184) (lf 8191291198819703324692) (lf 123159329751184) (lf 123159329751184)) (node (lf 3162411) (lf 7453340386469849055280) (lf 3162411) (lf 3162411))) (node (node (lf 1140957193) (lf 136347495727158) (lf 1140957193) (lf 1140957193)) (node (lf 34638307581975) (lf 8191246156226359771144) (lf 34638307581975) (lf 34638307581975)) (node (lf 123710025195727) (lf 7674728322658879438870) (lf 123710025195727) (lf 123710025195727)) (node (lf 119856096297004) (lf 8191291225207982391364) (lf 119856096297004) (lf 119856096297004))) (node (node (lf 2147663880) (lf 1144019866924908608) (lf 2147663880) (lf 2147663880)) (node (lf 13356277955) (lf 8191093036038052151308) (lf 13356277955) (lf 13356277955)) (node (lf 66528037642341) (lf 7305676353091263610912) (lf 66528037642341) (lf 66528037642341)) (lf 1144030862645379156)) (node (node (lf 53330676293663) (lf 1035947768579670106) (lf 53330676293663) (lf 53330676293663)) (node (lf 14027399365) (lf 7453178241490100633620) (lf 14027399365) (lf 14027399365)) (node (lf 17114800375) (lf 882795693897973796) (lf 17114800375) (lf 17114800375)) (lf 8486403079600620503068))) (node (node (node (lf 13490069641) (lf 102259682132022) (lf 13490069641) (lf 13490069641)) (node (lf 24741897609229) (lf 7674566185375712411656) (lf 24741897609229) (lf 24741897609229)) (node (lf 5704925252) (lf 7010483406417541988374) (lf 5704925252) (lf 5704925252)) (node (lf 3178821) (lf 882809992917844030) (lf 3178821) (lf 3178821))) (node (node (lf 14026940553) (lf 9150485882748046737466) (lf 14026940553) (lf 14026940553)) (node (lf 104466155454634) (lf 6493920523659648335884) (lf 104466155454634) (lf 104466155454634)) (node (lf 6510329888) (lf 1071939182069088278) (lf 6510329888) (lf 6510329888)) (node (lf 123154631229494) (lf 1071971067906293840) (lf 123154631229494) (lf 123154631229494))) (node (node (lf 120409073901723) (lf 1144024264971419720) (lf 120409073901723) (lf 120409073901723)) (node (lf 97926090784102505085681668) (lf 7674638245168773726220) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 130857051963562) (lf 7305793446681575456800) (lf 130857051963562) (lf 130857051963562)) (lf 126453166162020)) (node (node (lf 1008911880453079196) (lf 139646433362020) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 44535388921925) (lf 6125057704176870785044) (lf 44535388921925) (lf 44535388921925)) (node (lf 140204310257855) (lf 909828290939273254) (lf 140204310257855) (lf 140204310257855)) (lf 1008892085149630492))))) (node (node (node (node (node (lf 286725) (lf 1035913683048103964) (lf 286725) (lf 286725)) (node (lf 2617548835) (lf 1144050653250650224) (lf 2617548835) (lf 2617548835)) (node (lf 43985633099788) (lf 7674584206371291693076) (lf 43985633099788) (lf 43985633099788)) (node (lf 140203706269886) (lf 7305766428382346068006) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 352267) (lf 102262098051126) (lf 352267) (lf 352267)) (node (lf 3288719403) (lf 828752500516749320) (lf 3288719403) (lf 3288719403)) (node (lf 14295916693) (lf 8191075027137100775446) (lf 14295916693) (lf 14295916693)) (node (lf 3211591) (lf 104465953521726) (lf 3211591) (lf 3211591))) (node (node (lf 1204243) (lf 8486457139288823463994) (lf 1204243) (lf 1204243)) (node (lf 1564735) (lf 7453151215494289850380) (lf 1564735) (lf 1564735)) (node (lf 15101321377) (lf 828750302701420570) (lf 15101321377) (lf 15101321377)) (lf 9329049654)) (node (node (lf 8043618172539877081226) (lf 9372062992111659581512) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 116561655931074) (lf 891813890684928012) (lf 116561655931074) (lf 116561655931074)) (node (lf 69826572574799) (lf 7453376406470775062560) (lf 69826572574799) (lf 69826572574799)) (lf 126451354222603))) (node (node (node (lf 1597575) (lf 136347495350316) (lf 1597575) (lf 1597575)) (node (lf 3020202019) (lf 5682263782215928414216) (lf 3020202019) (lf 3020202019)) (node (lf 16040730831) (lf 7010555462912068419604) (lf 16040730831) (lf 16040730831)) (node (lf 3260685) (lf 8781587019075087368230) (lf 3260685) (lf 3260685))) (node (node (lf 702640716170477700) (lf 1008916274136809526) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 16040452267) (lf 7453250292487068925960) (lf 16040452267) (lf 16040452267)) (node (lf 1794139) (lf 7674593214670058078230) (lf 1794139) (lf 1794139)) (node (lf 3318163) (lf 114361558171728) (lf 3318163) (lf 3318163))) (node (node (lf 1946329107) (lf 9372062984415078187066) (lf 1946329107) (lf 1946329107)) (node (lf 140200551866543) (lf 8781325796003048243212) (lf 140200551866543) (lf 140200551866543)) (node (lf 55531914428452) (lf 7453250302382673575962) (lf 55531914428452) (lf 55531914428452)) (lf 1116998269764829248)) (node (node (lf 86321998758028) (lf 136347495825484) (lf 86321998758028) (lf 86321998758028)) (node (lf 113812943986883) (lf 8191264172823892541452) (lf 113812943986883) (lf 113812943986883)) (node (lf 62129454063665) (lf 7453232293481722200100) (lf 62129454063665) (lf 62129454063665)) (lf 85769423519772))) (node (node (node (lf 2483200005) (lf 1144024264971190316) (lf 2483200005) (lf 2483200005)) (node (lf 11208532105) (lf 828744803935240200) (lf 11208532105) (lf 11208532105)) (node (lf 62128917192777) (lf 7453367392674450538516) (lf 62128917192777) (lf 62128917192777)) (node (lf 3211553) (lf 7453376411968333201450) (lf 3211553) (lf 3211553))) (node (node (lf 1302667) (lf 1144030862041055286) (lf 1302667) (lf 1302667)) (node (lf 450611) (lf 7453340364479616499720) (lf 450611) (lf 450611)) (node (lf 53332690034767) (lf 891813891356016662) (lf 53332690034767) (lf 53332690034767)) (node (lf 85771235541020) (lf 8191264200311683235902) (lf 85771235541020) (lf 85771235541020))) (node (node (lf 253975) (lf 981890278594658368) (lf 253975) (lf 253975)) (node (lf 106115691323553) (lf 7453205258689818394636) (lf 106115691323553) (lf 106115691323553)) (node (lf 1108016365720846502) (lf 936833391868379162) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 126450682920971)) (node (node (lf 14966595743) (lf 1117009263874408532) (lf 14966595743) (lf 14966595743)) (node (lf 57729796874309) (lf 675621314945531924) (lf 57729796874309) (lf 57729796874309)) (node (lf 135255098540210) (lf 855785095276511268) (lf 135255098540210) (lf 135255098540210)) (lf 8043645193033766928412))) (node (node (node (lf 319495) (lf 1035951066443415596) (lf 319495) (lf 319495)) (node (lf 32438613270563) (lf 7674539163777948139528) (lf 32438613270563) (lf 32438613270563)) (node (lf 6107603027) (lf 6125012669280108625942) (lf 6107603027) (lf 6107603027)) (node (lf 3178801) (lf 8191237171017337569328) (lf 3178801) (lf 3178801))) (node (node (lf 3288473609) (lf 136347495825462) (lf 3288473609) (lf 3288473609)) (node (lf 16644571321) (lf 909801898499457032) (lf 16644571321) (lf 16644571321)) (node (lf 140202699612367) (lf 8191246163922941165590) (lf 140202699612367) (lf 140202699612367)) (node (lf 136348502523948) (lf 909835983359918150) (lf 136348502523948) (lf 136348502523948))) (node (node (lf 50031738707987) (lf 109957874286664) (lf 50031738707987) (lf 50031738707987)) (node (lf 14161600707) (lf 7453232280287582666764) (lf 14161600707) (lf 14161600707)) (node (lf 13282160193960349040712) (lf 792721502327144480) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 119856096477274)) (node (node (lf 6510092321) (lf 1117015860944076896) (lf 6510092321) (lf 6510092321)) (node (lf 1663051) (lf 6125039689778361270292) (lf 1663051) (lf 1663051)) (node (lf 8121139304) (lf 8191264186018032074788) (lf 8121139304) (lf 8121139304)) (lf 1116978477548535836)))) (node (node (node (node (lf 548875) (lf 9150620974244193681436) (lf 548875) (lf 548875)) (node (lf 2886000675) (lf 5903588682303826657288) (lf 2886000675) (lf 2886000675)) (node (lf 5436465223) (lf 6494001592850987663380) (lf 5436465223) (lf 5436465223)) (node (lf 3227907) (lf 7453367402570055188518) (lf 3227907) (lf 3227907))) (node (node (lf 1400971) (lf 105558217064502) (lf 1400971) (lf 1400971)) (node (lf 3154468903) (lf 6272640657369000624136) (lf 3154468903) (lf 3154468903)) (node (lf 6375923735) (lf 6493992586751244533782) (lf 6375923735) (lf 6375923735)) (node (lf 3195211) (lf 999906881764573252) (lf 3195211) (lf 3195211))) (node (node (lf 5570256915) (lf 1008908577824047162) (lf 5570256915) (lf 5570256915)) (node (lf 69823350956091) (lf 8781316788803793485836) (lf 69823350956091) (lf 69823350956091)) (node (lf 1859683) (lf 7453205266386399789082) (lf 1859683) (lf 1859683)) (lf 900822189384204346)) (node (node (lf 15944730714125) (lf 119853479051340) (lf 15944730714125) (lf 15944730714125)) (node (lf 116561454579844) (lf 101164465848332) (lf 116561454579844) (lf 116561454579844)) (node (lf 13503584176538181550126) (lf 8781541979780278698016) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 1117019160754192486))) (node (node (node (lf 1335443) (lf 105558217064492) (lf 1335443) (lf 1335443)) (node (lf 11074289796) (lf 7010429355525432049672) (lf 11074289796) (lf 11074289796)) (node (lf 14966972615) (lf 792714905257377812) (lf 14966972615) (lf 14966972615)) (node (lf 3211535) (lf 7010555475006696325162) (lf 3211535) (lf 3211535))) (node (node (lf 85771370446980) (lf 1117002666804314166) (lf 85771370446980) (lf 85771370446980)) (node (lf 1450033) (lf 7453277314084833198088) (lf 1450033) (lf 1450033)) (node (lf 51683154083866) (lf 6494019608349008805910) (lf 51683154083866) (lf 51683154083866)) (node (lf 3342697) (lf 130854232637544) (lf 3342697) (lf 3342697))) (node (node (lf 5704491029) (lf 954868679756578880) (lf 5704491029) (lf 5704491029)) (node (lf 1144019871287689374) (lf 6272586616372495335436) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 61029942616103) (lf 936849887898239002) (lf 61029942616103) (lf 61029942616103)) (lf 954873081494143048)) (node (node (lf 2214846487) (lf 981901273710936148) (lf 2214846487) (lf 2214846487)) (node (lf 927851487757353094) (lf 5682272796012252938260) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 62129386946608) (lf 7231889378995314442276) (lf 62129386946608) (lf 62129386946608)) (lf 900805692213346332))) (node (node (node (lf 11074084997) (lf 7516815404) (lf 11074084997) (lf 11074084997)) (node (lf 12416589989) (lf 7453160220494521352200) (lf 12416589989) (lf 12416589989)) (node (lf 101553901350691461298454544) (lf 8191246162823429537812) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3195173) (lf 8781559999676346351658) (lf 3195173) (lf 3195173))) (node (node (lf 1433735) (lf 1117012562409111606) (lf 1433735) (lf 1433735)) (node (lf 12550824099) (lf 7305793433487435923464) (lf 12550824099) (lf 12550824099)) (node (lf 6510338079) (lf 101165136936982) (lf 6510338079) (lf 6510338079)) (node (lf 85771235917852) (lf 999903577860980798) (lf 85771235917852) (lf 85771235917852))) (node (node (lf 10134634630) (lf 9371927879724791709760) (lf 10134634630) (lf 10134634630)) (node (lf 106115624206496) (lf 6125057699778824273932) (lf 106115624206496) (lf 106115624206496)) (node (lf 9076870067985174806694) (lf 7674584212968361459744) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 981901276328181844)) (node (node (lf 12819095703) (lf 8486511200076538052698) (lf 12819095703) (lf 12819095703)) (node (lf 468418346611163204) (lf 6125012668180596998164) (lf 468418346611163204) (lf 468418346611163204)) (node (lf 8121147447) (lf 936849888569327652) (lf 8121147447) (lf 8121147447)) (lf 864776897878818844))) (node (node (node (lf 1368199) (lf 126450683117612) (lf 1368199) (lf 1368199)) (node (lf 10994520700901422022666) (lf 6125039683181291503624) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 14698586323) (lf 7453178242589612261398) (lf 14698586323) (lf 14698586323)) (node (lf 3326257) (lf 891809490222497840) (lf 3326257) (lf 3326257))) (node (node (lf 5436219409) (lf 864793388137316410) (lf 5436219409) (lf 5436219409)) (node (lf 34088820293674) (lf 999873891047030792) (lf 34088820293674) (lf 34088820293674)) (node (lf 1144037465621479582) (lf 8191264178321450680342) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 109960223064118) (lf 8781587036667273412678) (lf 109960223064118) (lf 109960223064118))) (node (node (lf 85232590957989897410068490) (lf 981894677446475848) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1613893) (lf 7453250294686092181516) (lf 1613893) (lf 1613893)) (node (lf 1958091) (lf 891813892027105312) (lf 1958091) (lf 1958091)) (lf 123152013983755)) (node (node (lf 123708011454623) (lf 1117015860944175200) (lf 123708011454623) (lf 123708011454623)) (node (lf 12175202411205714526218) (lf 7010483405318030360596) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 16712122552) (lf 828755801064947750) (lf 16712122552) (lf 16712122552)) (lf 954848890426392604)))) (node (node (node (node (lf 1106053) (lf 105557411676204) (lf 1106053) (lf 1106053)) (node (lf 15235063971) (lf 6493884492663606050824) (lf 15235063971) (lf 15235063971)) (node (lf 6375989323) (lf 7674593213570546450452) (lf 6375989323) (lf 6375989323)) (node (lf 3178761) (lf 8191246172719034187814) (lf 3178761) (lf 3178761))) (node (node (lf 42334217707533) (lf 105559827677238) (lf 42334217707533) (lf 42334217707533)) (node (lf 7449468967) (lf 7453232278088559411208) (lf 7449468967) (lf 7449468967)) (node (lf 16711950549) (lf 7674584207470803320854) (lf 16711950549) (lf 16711950549)) (node (lf 3342667) (lf 936857586492899398) (lf 3342667) (lf 3342667))) (node (node (lf 14161191059) (lf 9371954898024021098554) (lf 14161191059) (lf 14161191059)) (node (lf 96114251527134608856825886) (lf 6272568601973985820684) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1892579) (lf 6493992588950267789338) (lf 1892579) (lf 1892579)) (lf 1116994971498381370)) (node (node (lf 17594132365324) (lf 123152013983820) (lf 17594132365324) (lf 17594132365324)) (node (lf 56629748359235) (lf 7305793435686459179020) (lf 56629748359235) (lf 56629748359235)) (node (lf 17114718415) (lf 8781559994178788212768) (lf 17114718415) (lf 17114718415)) (lf 136348770959472))) (node (node (node (lf 1089541) (lf 105559827677228) (lf 1089541) (lf 1089541)) (node (lf 10847144912193109417990) (lf 8191020976244990836744) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 44535523156041) (lf 891813891221798932) (lf 44535523156041) (lf 44535523156041)) (node (lf 3326223) (lf 792726999885283370) (lf 3326223) (lf 3326223))) (node (node (lf 647199) (lf 136347495530550) (lf 647199) (lf 647199)) (node (lf 11215908654132681342992) (lf 891813890416492552) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 122610245001371) (lf 828759098526138390) (lf 122610245001371) (lf 122610245001371)) (node (lf 3309935) (lf 8191237178713918963774) (lf 3309935) (lf 3309935))) (node (node (lf 954848892909928580) (lf 1144019866924712000) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1581121) (lf 7231817308207136849932) (lf 1581121) (lf 1581121)) (node (lf 131407143526599) (lf 8191210137324945391642) (lf 131407143526599) (lf 131407143526599)) (lf 1035937874518523976)) (node (node (lf 4228112411) (lf 9371927890719907987540) (lf 4228112411) (lf 4228112411)) (node (lf 1035941177349128326) (lf 6272568606372032331796) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 811059) (lf 765702103586127908) (lf 811059) (lf 811059)) (lf 1116978477548355612))) (node (node (node (lf 13221601413) (lf 1008922871206674476) (lf 13221601413) (lf 13221601413)) (node (lf 828759099600830600) (lf 8781325793804024987656) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 123159329751240) (lf 8191264177221939052564) (lf 123159329751240) (lf 123159329751240)) (node (lf 3227943) (lf 936849889374634032) (lf 3227943) (lf 3227943))) (node (node (lf 1695919) (lf 123152819290166) (lf 1695919) (lf 1695919)) (node (lf 409620) (lf 882780300735184904) (lf 409620) (lf 409620)) (node (lf 8523604047) (lf 855766399552307222) (lf 8523604047) (lf 8523604047)) (node (lf 5100634123) (lf 891820485338775620) (lf 5100634123) (lf 5100634123))) (node (node (lf 2214780937) (lf 9150593972437638709312) (lf 2214780937) (lf 2214780937)) (node (lf 4765294659) (lf 7010501415318493364236) (lf 4765294659) (lf 4765294659)) (node (lf 66528037642343) (lf 7453232291282698944544) (lf 66528037642343) (lf 66528037642343)) (lf 1117009263874179079)) (node (node (lf 1318945) (lf 1035947767908565082) (lf 1318945) (lf 1318945)) (node (lf 14027399367) (lf 7010456383720266088468) (lf 14027399367) (lf 14027399367)) (node (lf 974951) (lf 855774096133701668) (lf 974951) (lf 974951)) (lf 8043681221830785957916))) (node (node (node (lf 9740205138888510980100) (lf 136347495825452) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 837765199679471754) (lf 7231844327605877866504) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14698569875) (lf 6125039690877872898070) (lf 14698569875) (lf 14698569875)) (node (lf 3277119) (lf 8781560002974881234992) (lf 3277119) (lf 3277119))) (node (node (lf 14026940557) (lf 8486367067296275890234) (lf 14026940557) (lf 14026940557)) (node (lf 105015911276699) (lf 6051198665889813790732) (lf 105015911276699) (lf 105015911276699)) (node (lf 1843297) (lf 936831192845123606) (lf 1843297) (lf 1843297)) (node (lf 119855827861558) (lf 936859780147445834) (lf 119855827861558) (lf 119855827861558))) (node (node (lf 102814874558611) (lf 1035937872303915080) (lf 102814874558611) (lf 102814874558611)) (node (lf 55530505183301) (lf 7010555458514021908492) (lf 55530505183301) (lf 55530505183301)) (node (lf 16040878283) (lf 7453340377673756033056) (lf 16040878283) (lf 16040878283)) (lf 1117015862219309152)) (node (node (lf 123708011454609) (lf 1117019159478976612) (lf 123708011454609) (lf 123708011454609)) (node (lf 14698537163) (lf 7674566191972782178324) (lf 14698537163) (lf 14698537163)) (node (lf 69826908110910) (lf 855785095410728998) (lf 69826908110910) (lf 69826908110910)) (lf 981870488190664732)))) (node (node (node (node (lf 1597573) (lf 119852807667756) (lf 1597573) (lf 1597573)) (node (lf 12013887651) (lf 7453115184498247565320) (lf 12013887651) (lf 12013887651)) (node (lf 7449862223) (lf 7010528441314304147476) (lf 7449862223) (lf 7449862223)) (node (lf 3326217) (lf 909818391173873702) (lf 3326217) (lf 3326217))) (node (node (lf 81000833945388945089052676) (lf 1144019866924613686) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12819243183) (lf 6494019600652427411464) (lf 12819243183) (lf 12819243183)) (node (lf 15034122440) (lf 6494001593950499291158) (lf 15034122440) (lf 15034122440)) (node (lf 3260753) (lf 936859785516154954) (lf 3260753) (lf 3260753))) (node (node (lf 12013756563) (lf 1144016568390025274) (lf 12013756563) (lf 12013756563)) (node (lf 106115691405471) (lf 7305586270103599759372) (lf 106115691405471) (lf 106115691405471)) (node (lf 1859747) (lf 828753601236353050) (lf 1859747) (lf 1859747)) (lf 954868683179196480)) (node (node (lf 88521223348365) (lf 7517012044) (lf 88521223348365) (lf 88521223348365)) (node (lf 5302181955) (lf 882782499758440460) (lf 5302181955) (lf 5302181955)) (node (lf 1144045712428351662) (lf 999887085186564128) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 864776894657429532))) (node (node (node (lf 4630585349) (lf 1008916274136809516) (lf 4630585349) (lf 4630585349)) (node (lf 15503581351) (lf 6051207670890045292552) (lf 15503581351) (lf 15503581351)) (node (lf 62128917192783) (lf 101165002719252) (lf 62128917192783) (lf 62128917192783)) (node (lf 3277083) (lf 936849888971980842) (lf 3277083) (lf 3277083))) (node (node (lf 1187975) (lf 116554944118838) (lf 1187975) (lf 1187975)) (node (lf 12953460911) (lf 101164197412872) (lf 12953460911) (lf 12953460911)) (node (lf 120410617757850) (lf 792716004769005590) (lf 120410617757850) (lf 120410617757850)) (node (lf 3219847) (lf 8191246185913173721150) (lf 3219847) (lf 3219847))) (node (node (lf 116558702747780) (lf 954868681635692608) (lf 116558702747780) (lf 116558702747780)) (node (lf 35738289045536) (lf 6272613637970259607564) (lf 35738289045536) (lf 35738289045536)) (node (lf 135805726941351) (lf 7453376403172240179226) (lf 135805726941351) (lf 135805726941351)) (lf 1144024265575612488)) (node (node (lf 6375858207) (lf 1144030862041186388) (lf 6375858207) (lf 6375858207)) (node (lf 40136939708425) (lf 7305586274501646270484) (lf 40136939708425) (lf 40136939708425)) (node (lf 2023603) (lf 7453277329477995986980) (lf 2023603) (lf 2023603)) (lf 9150422815860589019164))) (node (node (node (lf 7231862348606289805445) (lf 119853479051308) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 101166882275464) (lf 828747002958528520) (lf 101166882275464) (lf 101166882275464)) (node (lf 1008921229322158224) (lf 936830093333495828) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3195179) (lf 855780693203468336) (lf 3195179) (lf 3195179))) (node (node (lf 2214731789) (lf 139646433263670) (lf 2214731789) (lf 2214731789)) (node (lf 531458844581576742) (lf 891787499989942280) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 140202833862875) (lf 8191237156723686408214) (lf 140202833862875) (lf 140202833862875)) (node (lf 123151745122315) (lf 936856481612562500) (lf 123151745122315) (lf 123151745122315))) (node (node (lf 2147647496) (lf 9371981922920320254016) (lf 2147647496) (lf 2147647496)) (node (lf 13624713411) (lf 738667311682322444) (lf 13624713411) (lf 13624713411)) (node (lf 62129454227529) (lf 7453250305681208459296) (lf 62129454227529) (lf 62129454227529)) (lf 1008926172627337306)) (node (node (lf 4362346525) (lf 9371981937213971415130) (lf 4362346525) (lf 4362346525)) (node (lf 114912455598217) (lf 7674539170375017906196) (lf 114912455598217) (lf 114912455598217)) (node (lf 16712130791) (lf 7453376408669798318116) (lf 16712130791) (lf 16712130791)) (lf 900805694897848348))) (node (node (node (lf 900799099506311300) (lf 981886979388424246) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 26941055082509) (lf 8191075019440519381000) (lf 26941055082509) (lf 26941055082509)) (node (lf 5704925204) (lf 7231844335302459260950) (lf 5704925204) (lf 5704925204)) (node (lf 3195205) (lf 891817192172601406) (lf 3195205) (lf 3195205))) (node (node (lf 11879587985) (lf 9371846811632964010042) (lf 11879587985) (lf 11879587985)) (node (lf 104466155454618) (lf 828743704692031500) (lf 104466155454618) (lf 104466155454618)) (node (lf 53332622835744) (lf 6051252716781923729434) (lf 53332622835744) (lf 53332622835744)) (node (lf 9328951350) (lf 1071978764487688286) (lf 9328951350) (lf 9328951350))) (node (node (lf 6862900449933387776138) (lf 1035937872975020104) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 97926681079912863791333380) (lf 792710507210866700) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1957999) (lf 7453367399271520305184) (lf 1957999) (lf 1957999)) (lf 7517011979)) (node (node (lf 8265006124671624773776) (lf 1144050653250650212) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 44535388921869) (lf 6272631656766815633428) (lf 44535388921869) (lf 44535388921869)) (node (lf 140203773386943) (lf 936849888703545382) (lf 140203773386943) (lf 140203773386943)) (lf 8486511165991677591580))))))
set_option maxRecDepth 524288 in
private def p30543 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3eac08681571abe071c28381fd04020624062816b09e618ec2f886bf0ce60c6231ccaa7143e09ec40b4437852a019c0db808506723eac0868ff9154e2dbc6af80e70072071c28381fd04020624080816b1c9218f431d86390d761afc35e861b0c5e188403b80bb086e027a7fcc29500ce06dc04282eb1ff13eae14a8067010a32cc59082eb1ede09ec7d5826ca0e341c483a8893119a0acc40f5081a102348416e8c6ea10302140db907d20ff37d46f88ca516ce0a2c175810d04f605bc1368feb9fd618fa83ec1b7010a019c14a82dd1976293c6598b2101ce0bac107803904f609c4330865f0cca1aec35f86a70c3618bc334862900ee02ec15c82b7013a077c1dc840b087a320c676907b8202116a83cc6a70cf141de14a8067036e402483b8f6e9ff33dbc0b78ff90cb141de32b86bb0ce941d626090738b7a1812838c4bd11262344187830110fd41be6fe906d85ba332234bc67b0d2d41ae35e8638a0d3020c070827f00860272833c6bb0d7e194432b8669045a08d4832c55105713f8e00a8fe30cb1418e018838ea0c314c47b8505f8386052a82ec1c301b1416e019838e9f8f3f1c13843df80a20f7a7b4c0bb0b4a3da282cc27f01c23db282bc067046941560778411017518ce31980baa0a7040c21180d8a0a3040c827c42501b11eee7d180a08f571eac18887baa09b081c119504b857e0362824c29f0669411e2d2844aa08b03dc0d4504385ba3dba820c6850c2d40fe0c481f8a07b0d6c1f94f899f1202ea81dc28f1edd40e60819034a06f1a1c347c6bf0d1d40d6047829b01b140ce07a80d8a063018c05d862d0d7a185c03b80071ee140be07f81faa05b0d240fc502b80de0a7406c47c386721f0a814c0390141409e7dd8660a04b039c20a9012a0471034031835b07860e92810c0e7083614c4809501f8d32112a31bc637017540762f9831aa03702ec31686bd0c2e01da80cc0c1018e02a280bc4f91e3940567dd869ca0270f14308c0630c21404613c82b6a01f18b405d4f699ed20af27b8cf710469401680280baa01b131446d500b80b204d2804c2eb0629401e19c82bc9f133e2411b50058c6619de35a86769efb005405d8f7d0c19400e3538664a00304447ffc06d03a20532340c6bb0d013ff60888fcc9ff719e47fcc6a70c813e8e7d180ba9fef18bc05d4f7f85d602ec7bf81689e3b02ec2278f1d0c593fd67dd862484d30bac1344ff388d213142574ff1810e09a27f7c30f06753fb605d84c703d13fae35a86629fd31a8433d862a9fcf02747f2c6650d4e18a27f1c6a70c253f86233847e9fbf172c2f44fdd8c6a02ea79dc2c905ad197632e8f3b056d3f6e1078fad9f5a3dba7ecc1f5069d3f5e2e98fd5899a17e27e9c1cb06693d9e0798f669fa3109c06c4fcf81e21a227e6c06d039e052a7e5c34501f207e27e4c2c905a93f1e05d8f7d0cbd3f1635e865c9f870cdc15e4fc1841e14cc11c4fbf81763e247b74fbd8d76195a7ddc6bb0c353ee627b81e89f6f04047dac50b04013ece06a83349f1f197c7c782b89f63013479a46238d7e188a7b5cf6b05713ebe0438067041e3e747d6c26b1f5719547d4c6bf0cbd3e267c486569f4f07d41a94fa580ce3e727d1c62d0d7a18827c3c0e104fe0ae2344c08b0096029a30ac04b009a069a305c6530cb2182c30a86170d163e1a318c6310175184605d862d0c62182c30886170d123e1e7c380769f431aec3444f9f8cb21a9c3454f9d841e08d27cdc1cf1f3301b40a84f97833e07e27cac0d9005205327c9c09d056e3e463118f8f8d7e19a27c6c0911f17108406c4f898d7618c2336c6150cd93e1e00483a49ecf022c0cf8f669f0b1ad431f4f759eea194a7c1c6bd0ca53e0635f863a8d0b1af43424f7f8c763df635f862e9ef70d1c1984183811a060a7bcc335053e0d4a7bbc11102953dd635e86169ee7185432c4f718cb202ec30a8634830f02340c34f6f841e08ca0c3c119030d3db615b8f6b81763da633386bd0c593d9e02980a69ecb03040618334865f122409d432d811a061a10ec32f01a60cb210dc21b043a171a675cceb194614bc6744f638bba3d8617285ee9ebf078427e4f5d82c6064a7adc46508fd3d6606b84f29eaf085c01a4f558baa17e27a9c1e706793d4623484ae9e9f05241704f4d8bba180a7a5c10106a53d262ed8f478292124a230c2a504ed115e22b80c508c13d162ea831105bd3d0e232847c9e8310bc7924f3f86420bfa4d2c1150269267e0888134933b26744cf85510aba26924cfc9a70aa6268a4cec9a1133e155c4ce4f3d8572194c79dc6bd0ccd3ce606080c509d93cde06280d503f50ebe03883ae9e6b01ac07c807e9e67032c0688034842f085410b85c69e6301c421483ae9e5f01ac08083e300fd3cb607c81c303f13cae21980d89e53045c23c4f27884a3c960e384ec9e4703e4351c06b07c201fa101c6bd0d4507f610180c103f93c86212845e9e3f03fc1614f1d8d7a1a6278dc2a10b3d3c5e048835f1e2d13be211807107a20d741d844eb89de03542754f19838e142421284f087bf01ac07e83df00fd3c5e21083fa9e2b108c1ec83ae9e27086413b4f118a823c12229c45308aa0362787c5cd0bd53c3609081809e17173c2f54f0988e211cc01a4f07856616ba177c2cd06120bba782c21905460902781c4c508d212b2780c2b30501) (ReplayFast.packedGroup 6 0x197c33286bf0d4e19a431482b7013a0cdc81f467984f609e45ac465980da070c0a84639810e06dc175863902d1134e07c8688873f0a2c6f88d2105d60e7c6ab833901d60bac1458dfd010e094c6d3820904f21974138439f810e01b40e1814b0052006c0888c15073e2d9c070827b0082063c1d1cfe704d90e7e07c80aa86e30dc41cf8e091cba390c6698e811a6a134c6bb81b5010a18d407583a28c6b09e41298dd28747083c144806700d609ac7d7865f0a561afc317866901760ae41d1840b1d760ed41ec8ec90b4e3b12269c08509a62e4c31a86539ba6094c740463585120214107827b04d6197c35f86690cc21aec32880e100863ebc15c822d0aa23b22269c0f9051201ac0258e8104a6134c6e9807f1d9203bc13c8ec51f5e0f642988eba89a7012c07c820f051201ac1298dd300fe3b2413c8faf0a6209ac75d865f07b21afc76286690b4e0ae21cfc39f1a5237d47198cbb010a06dc175810d052a083c16e82710c76197c33286bf0d4e19cc3209009063605a419b81df09aa06246b18e7301f2071c0fc439f8516134c7b786791a4e32cc5b78085036e043416e839f1b62094c71e439f81c2019c035820704fe010c11986590ca61a9c35e86350c2618a433380bb002a028415c8355073e10ec7238f151c9119e61458087041e19e46378b2105d609c4330865f0d761afc32886570cd2332413d80e1041e019c1298c9500863e7415c822d0aa233c233cc2dd041e021c033828b0cf22cec13d8fac8cf30b74107808700ce0a2c17586789edf0a2c6f88d21194a2d9c04381b705d6019408680e104f609b432f86650d7e1a9c31786690c8202ec0b48189031a063c6ab8c1501f23ec415b833703f2071c70e9055083618fe70d83d91c25134e145806b01e2012c31f80671ede349c6598085036e0b7403f84d31abe03ac71e825307c60f6c7268db11c92391c103840f20c1134e0258e3d09a603bc7978e4889a7043404280671ff6196435386350c8202ec2058fcf031205ac25384d31c96141c7924ffb80ce094c8268db09edf0a2c7fd8c6f05ba083c04380671ede195c35d866104d609e468d82531a593fee107808700ce0a2c17582710cc2197c33286bb0d7e1a9c32b86690c823fec0779043041e019c02580f1051601ac676807f19e20f6411a853119c53fee17581b700ce0a2c7b7906f05ba3fec1298c83192a0ce48084ffb9fb63f3a31fc63f1a413c9e2848f268c7f329408681b71be20bac043828b1f9e06240b4863f0d6a198c13882091f73369c21bc2531bf90dc61b88437158e334c0ab81551aee3d9c62146718a1607f231dc0850c7510de1b88437152e19c46524f198be213aa40bc4d509a6401418d467182ae05546ab85879ece305221bc3710116019c14a843705ba31bc65d8a4f196602140db80e705d6083c13886610cbe199435d86bf0d4e186c32b862f0c8e19a43398641046a02ec295840b0ce2129c40b8cef1e32320c19c9007062e0adc2c385f104f233cc64a859f00aa030c06980a709e206247dc4f19836e03cc0e38f19066e07e47edc0850312067c0b4810b17813c660e38295062e17c428384f0902f039c05d9055083633b467184ef19b600fc03b83cb19e119d6285845e8ce302140b7816d020e042c0c48bc100a604d221bc43714ca31bc0ab8d0f02aa3d9c5ee4437852a019c042881719662a9c0ab8d5f02aa3d9c61043a1838e141c0fd437186e210dc25383a10ce237d46f88a971a422d9c145808705d6018c07381b7007209ec136865f0cca1afc353862f0cd219cc31480bb205202740c4818d1aae19d470e8f19066e18b278cc28b062e0aec2f8843b1e32386a33ac0e700c60a2c33a467185ba41f463743a186e219c41b88437010a06dc1d08df51be22a5c6528b6705160bac073803904f609b432f86650d7e1a9c339862920120c6c04e815709aa0cdc0c48d571c3a18b628381fc874306dc0428067052a18b45578e3319762dec175820f021a037401c82710cc2197c35d86bf0c1e195c3178015047202ec1aa83a10a56102c73583b780e20eda316c29500ce0214316881785d6083c33cc2710cc21aec32b8f6e8c5b0a540db8085094e32cc5538b6f02ae039c6af8679102e38f401c8e4b0c5a18142ee82e69f570f5c22f462d81ce13540db829502ae357c0338085072a1c342858e4920aa10443168f890d7a123c29586171c8e01dc1dc83c907660d747224679852a06dc04284a7066e19e47258817838e141c40b84ec8cf30a5403381b7010a135418c86790d4e18d433ac4d301750e5626a900c86e3382472e8d351c862b1c6698b9300ce0a24042820f01ce06d4086803904f609ac7d786610cbe199429586bb0d7e1a9c307861b0c5e19a4314801500ee02ec15c80a106e20e5421e8eb31d7613bc7624437a10210dc338cd211a522cec6938067052a020c13d8fda886f420404281b720fe06dc0428295086e38cc65d82eb041e043431dc16f0c733fac1384437852a019c0db8085086e0cdc31c80e720ee3eac5b781570072357c0aa863b102e3fe42f883190cea19c435d86bd0c36195c3338077046e0af42ac8e4c9ff3141c43fc1c709e5205e033840b085e10cc7c48e470a66393a31dc301097a3cec43f4639836e02145538a4f05d640240868ffb02dd10de14a81b7010a41c421b863920ee)) (q (ReplayFast.packedGroup 6 0x9e4104804706e209ac3308fa90ca219a411682b90a4203bc707ce0f07be386a803c18f1f5d40161448ffb81c2010c13f8f929c8f040422c439987720ed200ac06704663dcc30e8fdd081601dc00a83b907320d547234fcb877212927e0c5070a16392c2088e489c8f0ebc723467384e23ea43394faf821618e27cecf9f0749205e0df8816846b0a1c11a4f9381063e4a7c4c08320b11eee04187ba9ee3019c7b84f4180ce3e22798c08920493c8e14490208c1701a43054639852218e2134c08704d13c4e14590068d7f022481e46bd80d23f0235dc07120a51ae604190288d6f0a3c7d7407780c601da0b4c08502d108ce03382328143020c050426f810e09ba135c08704d505ae042816a82df02140b743a580d20e9204ec08301390fbe04483ee82db02140b6423980ce08e211bc067046d0fb604483ec87e302241f8409f8106027a051c08301451ad6222840484e3021c13843f381120fca136c08704d9183e35d860e8ca31aec32846b18d7a403a304c6bd0c111abe35e86b08d1b1af4346467b8cf61ae2356c67b0d5d1a8633d86a08d0719ec34146a78d4e1ada352c6a70d5919fe35a86a48c971ad4325460d8d7e1832327c6bf0cfd184e35f864e802b184c00a460f8c1e0052306c60d0029182630480149e230bac0db829106293c36033903a9e0b06b48024e5d80ae40624d2c1c51f95118604784608ccb141c7a0465f80b226921fdc09107f502be04580ae8157022c055465d80de3c42120c06f048109de04782768ca7023c78943b180e20ec203fc06b00fd02b604580ac829b01b40a6463f811a3c320c0c08d030105fe046817e830b02340c243b380e20eca1dac071076918d61b28f308c5f014479143a380de3c121cfc04b033e267a1b8c5a30b4e388470d82ad1fa1053e035840b01b20ab47108413083a18fa05dc371029e382472e8d351c860a24042820f0cb235dc07580bb172609ec0c6826b0cca1a9c314809d0072010c3298ac6817719646bb80bb158e056432b8c42846b197413540bb809603c472e86591aee03ac69a81ad1c86083c042828900ce01b403f8f9903a23b1c05d862f0d7e197c13586351d0102ee05d905508363b141ec8eba82a317642dc414f86e2054411a814f1a5237d47198b7b010a06dc14a82eb041e09c433286a70c820e7c2699008829f0a2c32c814f1a422cec6938d0f010609ec1078ffa829f0e8c0a78f9d154d053e145806d041e3f9c0a743a3810a0a2c6f88a971aae2d9c17580e7031a00e413d83a2a01b070c7bbc06d1eed08d61b882351a5237d47198085036e0bac14a820f04e219943538641029640266b190050cae30aa802c0850216062c0b4414b80da070c0a5801b020e029a11ac15106e208d455386591f3b357c0ac865718411a2628e80348caf044430dc06d029d08d60a883710d1201b4804823514ca343c0ac900517b908d6036861b200a08d230dc28b010e083c17582710cbe1afc31786610d76195c30d860f036e019c0858639031629ec073803b01763e7400a8077081614ac1aa839707720ec46c342358516021c10782eb04e2197c35f86730cd218bc33086bb0cae06dc033806d14662fd4073833901763e748038317081614ac2c185f118b6167c06180d3046a052a804c06d152e355c0ac8c15200b04440a7499f81e602a604580a8814f03cc05346898cb20dc211ac10700360a2c053c08b0c720624053415186e208d46948df51c6602140db82eb052a083c13886650d4e19040a88b7b073e134c6b180df031a267c13e8dbf04a63952269c06d20bd0e7e0428107022205a40c78c2a82a338cc14a8085041e0bac138865f0d7e18bc33086bb0cae06dc1cf8d63009603c4033806d00fe3e7473a85311cd60f6473880ed0176104473981d102a10e7e03681c309a6052c0c481070c7108d61b8828b073e08d46938085036e19646af80eb06721a245b7818d2012401471e5009806e013c6d8827f1f2540165b78d27010a019c03690090222052c06081d100fe094c7258db1200a4162804cb6f184201046af8d27031a03ac0428f9304fe094c6d846899a4e06dc1458e3d009603c46af80eb1a4e0214033806d00fe094c6d88e4d040e1a24088814b03a2392c8028f710a620f6c72350058822106c72483d91c8d1a2607881a30d11131e033866120ce197a11ac28b010e083c32c8235098e2cec687827b1ff709ac32f86bf0cd20ada263c20f0516131c5c48d7101c209ec0c6899e9fdb09ec5c44fe7820e044431c8f6f9ede06340c58b069edf2d1c0c78bf4898f083c263827b04f2379e1298b58898f0a2c04382eb04e2197c35f8669056e2d1c070899f031e131c0268bf4933f021c17582710cca1a9c3148639000a027215bc28b056d131e0c48b47031e267c5fa4235898e34b410780870516094c68d8279046a09aa263c20f010e019c14581b705d609c432f86650d7e1a9c31786470c823dbc31c816d020e379c145806d1ae203ac19c81e9029602ec0e884c71d41379e32f86bf0c8e18bc107808700ce0a2c0368235029609e412981d11a9a379c07583391fd93dbe07881890d110ade0758339056d08d632f86bf0cd2198435d8657009603c4033828b00da01fc11a8f6f01de03ac6c88fad9b2a0f642988d869edf0a2c15b82b90672365429885a71b0e0f646c84f1584d6) (ReplayFast.packedGroup 6 0x9b4055801b00a63f340ac8157178141fe143808704f200f41358f8f0cc23ea47dd8ff7087a01da83ec15902ae3e6c5e050719f8602ec0598a651a1e07147b38bdd1f320554637504d809603c48264f3d851214bc2d18f3d20ad41361f1807ea08714c435b501f829e348273bc52f0a6239dc81e8e6a9f87012c07880aa974f1ac480f4ae9855a167a136c0b3029e02ec1368fc30186030407880f715c63ff4527810d00a603ac0d6820f00ce0a1c043904d1fba1ac4801866d0c8a09c4174904306560cdc70782bd031216940f48ae909f22e9a826cffd149e04340d6820f050e10442098ae515d217fc821c33505d20c0c7f582d1031204d27e1c0bb029e02cc80c826c9bd3102c208840f08262b9456c8ae903a601c46f4426d84da03040788a3302a641fa5d3c5ff15c90bb63368fc320cd09b6107828704da09ac13c82ed174d2ea6842832a85db094c176426d84da2e9e51981531f36293a136c307009601fc129826d05db30140a98f9b192909b614386611f7a3e9410782330bb2198c7c280eb04f23e3c13681531e0a0bb4170451586ba0eda059c14f041e021c05d83070166039c28a904d0a2a02cc0a780bb1752030c08080e7041e0a1c5d38e9f171209ec01c826b1f1e19848018fbb0c5201dc22186b8974f41c4073820f050e021c18383451ffa410c0e2820f00ce2e9459081b5021a404404382710cc63ea47c28ff702d210440c4862d174d41c6107828720fa2e2413d90711f8a09aa83ec1c5041e0a1c1a2906720e22c1c0aa8f99164141c630b862101ce09ec01c86b9013a3e3c03b818f08863152833c20f1f8a40a6138901185d20caa5d4c5150166053c05d8ba9038a039c10782871e2a2e240e2820f00ce021c1a28ffd04022c840da850b0a0e2e945d384111fba3dcc7d6c14904652ea60a7820f016602ec0e28f150a2a2ea45c44f1581ce0a1c043827b00723c525d4c1c5068a069c0fc45158166039c0a780bb0a2a40445fa90290186030407b8d911ffa320c08681b5041e019c14380871c1e0624833827105d20cd4195833717523f743368fad0579419e3318fa91f0a3fdc0b4841108260ba46c98d970bfe0cd2814c515017602cc8088bf52033014c055501182aa3e6c6414fed8a560eda7f5c1691fd609c27d6c5a71b2937966c88ba9882610446cb85ff1b251456059814f0176145407980e7060e41c48088dcc842f085c1174515a0fa14525cccfbb00ed19e60da8ff70822141c62b4515838a03cc1a281f9033e083c14385150c2e3f141358279180a05545d44515838a03cc1a281f9033e080428580e7060e19e4085803b02aa01dc5cc851504f22ea67cc8c948a2b083c0338287010e1adc1358f8f0cc215647de860f046614541cb85d90b4a14d25ccd0711bc919e6073820f180a315413c803d0d6e3e3c03b852b0b4a0ee41e483c318b6311c625843106ba0ec2059c14f041e021c05d8307016619e45a3827b01c2406233ccfad01de038450f8ba507be2e645c4820f050e094c33c8b5904d601243308651045a14845d44fad841e021c1838fad2086287a7d6c30701f23eb4814804f00fe419c74f83d91fda420c35b50679fda083c7c785a71d453eb607c820f050e0c1c12989a50cf2062413590030c52377c01b809d20e22d626efcddf00fd02ce0a7828720ce29ec078804b00fe0ee47d680b301de36441ef83d91afe36546c383571f3b14c47ce8fa49f5b35c4078820f04a635346ca82790d6e3e3c7d685a71b21419e05d908101de419c5718ab901e607141a28fb4a10b0ab430050839d4614c474a508181760c1c833907120fa2a2a83fcf99149d41f602a907581e602aa838c33d073d419e079804b0155418610780871d3e3a8c66481b507b63a54298905f881e3dc282cc53120ab0d5c1d24fad80963eb403f505381ae0caa826cb47208709ec80c4ddf841e19e47c7828704d61adc6ef84371752131c2d38049174a0f7c5cc503d855a40ee21880d8a053083c19e8087073e08d413d8b589f1f0a1c7c7826aa04f17fc27950258bfe0ab41995021805e08ba6f4c2ad01b1377e6f485a70a6237941ec8dde84db31642d3853118aa0f64625414f84da355c05d814f152e056460a8ffd02ae32927dcc0f701553e4e1e68e1e9c1f014c057414f84da355c07582870176053c5b3827b031a10dc7dc466984f60a1c0438f93000e08d221bc04304120dc604e8fe504d5053e6ab804b01e203ac0d6807f06e230540a78dfc873f021c13c82090469053e078808b050e021c1298ffd1b4e387c6528279041201941358fa90cd23fdc15c814f0b4e074c70d8e1d07b2106c709437181d637f414382531b4e387c13c8209008e09ac3308fa90ca219a411682b90a42383a136c0bb06e22d9c0e283072042369c1368c15086e0e7c54b426d84da37f2707c5a71c1d09b61838b672042369c070827b038a0a1c1a28ffd04a6329454b81b50072409406181011c36387c19582e9079a09b48138076a04b00e403280e104f60a1c04381f90402062404e86250c4218a47dd86b10cda01dc15c843d0a16386a810c0e104f6075c043820920330cf411a436386c60d842e3501180aa02aa807c1b90d610dc61b88a970176161c0e2839f82aa3e64652437181760e7c60a83711bf94026328866086e301ac079808b038a0a1c1298da71c3e))) (q (q (ReplayFast.packedGroup 6 0x2b942089026994b06ac0e281c7158e42dc5724c15972610dc6e94b678c7242340858437160d161e57182551d3d09b61368a970b0e355c0ac8157182a195c652436986d20d9c2e3458784da2a5c0598d2101d2037470d8b670b0e03fc0aa8dfd194a0d246d3c1c31f6934866fe80b304da2a5c85a8c1501fe0d247b38b671a42386c70e81891b4e38247c9c1c51f69369e14884371b4d38761a486709a4309b454b80b31a42018c85a8c151ece2d9c1a480ff1c3a07140fc81891b4e00e413e809d0c4a3eec7c980769c3b3d9c5b3834901fe38246d381b70522082421b8fc7031210440fc81c71c3942de2088fc6a16b055432c8ca49eff021c1488f7e9f8f021c14882eb1f8d42ce7d48270a1633dd482b50afa01a2c8272ed06f1d0135fe04583cb078a35fc6c38e5d0d753c560c48f148297083c0a550ad8a4230aa855c3d707693e5e0e28f96a153037c5c450a79712037c6b850a59ae203b474f4e73841e0bac13886611f7a403473950a39d02083c84050a184aa427e5638faf14654276519818b14f5426e1ed807ea133095471e509788221ac284ac1c50655424e03681cf01b142461e68cf0a11f19646375081a1022e22816c1c3205942365ac90071809422659090071781421e1078b89201a42068038c389fd7293c55c8ffd20be28cc174810b1fd541960c68437049e2a2a82fc1cf053e0d0c195505d835a06d46415051838a0cac269902982360c0a813c28f041e021c0338fdd200640a280fc1b91d4140461079009836a3cae0868f15a0223faa74ace7514c939de1a48d2c9ceb09546964e7384aa39c68378f0c9cd73a041078e638c72042c61c4e55851e09546e68ea31d1614840248c2a9c9f01b482e4e4d836e06b46bb4e33866e0d24788900d20dd37d60e9832a9b4f093c6d34de985d606dc0b44dbf868e358e0e281f884db09b46fe4d29853e074c8284cbb83a60dc2615c20904d64024116426d84aa02ce13680b31ca92abe0a68031075d02ce13680b31c790e5e219839688770a2429785a30b110dc61568f2a829f10bc1da40bb8a2e152a059c26d1a5a053c1078289017609ec13590030c520384043806704da02cc0d6818d203e3f741b880a3008a2ae474583df1d3e10ec7c740bb84da34b41368b89016609b405d8fc3157205640ab8aaf18712dee1ae8ae9885e0eba557cffd19911016107808707b60f8c8418e9520be3a7a1cbc5ff15d109b605d826d080a37d471983971ac62dec8408aae96f72dec6fa828f1a52358c0c680df086e094c6df443784fa10da1cbce33041e34a4042828f16f607141a28de9155e037401c8e4d18563ff465d81b5021a0e5c0c4837104fa36fc02c908d1cc639d414783cb00ee185c7c190671f4a032406780c31ced0e5e0e2820f051e019c0fe81f90a16141c06180c51ce239cc83384110c2e18c47b880770c1e14ac1dc839706aa0ec47354e4d838a05547cc8cba86e300e406e83709bd30d140e28e33051e2dec07c8253134a08046df818904fa10dc071850b1ce1101613680bb029e0a2472784051a4e2cec1078de917ba3ff46378e4d02ae2992726c0eb1a4e083c1448b3b04f609ac1298d1b0086131c6a24de981d606440208f14880b10146f4815902ae30847fe8cb29bd30a241078de90072407a6f4c159160e3ff40ab8b209bbf108c83f440581d610145b78aa7031a094c6ef80431b61379e201809e9bbf0a241298e4d1b62081c13f809d0c4a18a43288fbd0cda08b48329056880b06b404280eb0512019c1078de7006e00146ef8405204d377e6f38037041e06b404280eb03ae0a2403381531bbe287c519827b008a09ac5688fa909123fdc09d802900620e241ee81051bd22b8a6efc005006e083c0d6808501d60a2403384059bbe09ec0c6804504d63ea47fb80eb04f6083c144826b200618a40518f8f087610126f3c20f0512407c50f8de71f362c826f3c289041e407c0a98b07009a04346efcde7041e06b40758289044a0e7c19b81df1fd6377c1749071818603041955027943e293c0208ffd1465407e075818d1e2b09ec1b84e4f829e0a2413680bb1c9e349c59d8d0f041e09ec07081c504d619848018fbb0c52407c532803900ee1ae47c784431e2a04046a0501f84a6269468d8189086d393e0a7828900ce09b405d80b316de357c07081c5203e2a9c8438345038a02140da8fb716de00e47248e4f0d62185c83880769c9f07142058fc10826104472790271c95421e7cc8cb2a03f03841448253134a36c40c4820704fe010c04e86250c5219447de866d045a415c15c85511c99053e690814f1be109b605d8fc304da2abc80f90811ac5421621183aea10305640ab8c2b1ffa32ea80fc2ed1ece32ec0aa8c2a84db3f0c05d826d154e407c6108ffd19663d9c0ab8d5ea0fb12fc27a5071879a393280fd01f02b2357a80fc2ed02aa32ca176c1c51f3109b67e180bb20e242141769071017609b483e80531f710bb684080f31f8602ec8439085210203cc843901f01760bb4136507f86ba0eba176c1ad01b6083c033908900a63ff40ab8ced20fe32548468cdb007e33c406d80c101860a1c1e685a705da01da846c489204204ea845c03307154226060815902ae3e645e042ed8c2e0bb430e50878166343a840cfc3017641c4840908594ca05645ee8ffd02ae31ba840d0710176) (ReplayFast.packedGroup 6 0xa3c17582710cc619dc2058c83021a0b7431d831b094e17c427a4b679aee055c6694b21851e083c03382eb1f8e09c420586631f0a19dc788831705ba17c464184f5094e05bc0b684bf020e06240c6846f026e014c59046798ce62d9c7cd8673051e083c033867905d609c43308fbb1886034c0e88c570216056401d90070c7236545a381891afe01da62bc20f051e19e417582710cc23ef472680671f8e102c7518fa507ae14ac1da4c439c9a19e47e3840b05d6040c339806d18ae05648038b471886022c6c980d9083e0a846cb4c579c9a19e47e3840b05d619cc6218ea307ae2aba621c5051ffe13b40838c15894e18ea5b3c067041e0a3c3398f9b0ce6393433c8fc7182a07445b38159185736442088d92982b102c339806d182a05648038d91168e104c04580f51b2e0a8406c4c15881619cc0368c5516ce104c62d8fff054200a48198fe696cf305462a4679988605646bb46738ce6320c0ac8bc08ce705540ab8bf4886f1014136828f016619cc33c8bdd1856350473b843701fe03540e281c3038e34d46378d4316ce106c285845f07ae34fa615c67917ba0a3c73b8c2b1a6a071421b4c2b9cee0a3c6158437886e34b2615c1c71a8610445b381c318dd2d9e1478067010e06ec16e8fbe886f03fc0fc8189033e093c59d84371a3519e60aa908e8ce702cc13684050cf219cc5b380ff1d92034c1614673851e083c1a3867296cf02cc13684050cf20a3c1078b67038a30ac62b8f771991315e07f8347038a07e40c4829f201130ae33c81c5068e0a7c14780ff03f206240cf8ffd2022315a5b3c0ff18562d9c67981ab0386071c64a8e8099e707e40c48e81041e18e4083810d029a33225b3c28f041e019c0438b670356070c0e38c951d8a3b1c2088fdd200609ac7b38b93049e09f46e94c95851e083c03382eb1f8e09c43308fbd1c6639d25b3c0ff051e07e40c4819f16ce0a3c1078639021a403462bcb21086e093c64a4c3999da104c6794c2b851e083c339c3490ce63a0233cc0ff18ae398c0e18679053e0d1c0fc820106663aec0d3467998ae398c0e18c2b0cf203fc147820f00ce3a0417581b71f8e09c420586631f0a029c61c8e732101029e10780a72101315e33c80ff06923e4c1a48ec9041e06ac0e181c718ae042c0aa8cd30c72142c0c481fc98af0a3c1078067010e310c5e08e1d18ad3b2607f8fb49d47310c62b8c4b036e106c7e34c3981fe034c7da467981fe0a3c33c8c39053e0d1c0e2820106663aec5c4803920ce185c03b8e9f079a3a8a75dce63053e022c849840b09c6407c14f90269cc730ac6644c398cf2083c74090810cf23a0407f80a71872034c75d4c398cf23a04053820f01fe07e40c48e62814f083c14782eb04e2198c33b81b7066e0c548368c3903860534085801b014d30ae0aa8c388cf303fc1a48679038a080414f828f05da30ac6768bc10076419c30b909100ed30ae0e281b502aa31542839027182b104462b4679851e083c0338c2b0cf2310c5c9818f16cf093c60a4679869203fc17582711f5219e4844902d0312093c5b34679810e05545458c55031219e40fe4c2b869203fc615801b1d92310c0aa84d319a53b26147820f05d606dc75d827101a6198433181f91f7a3e14719814b1fb53aee147820f00ce0bac0db8fc704e2102c33086631f7a3e147198e730386071c73acced082233ba739c08b03f203640368fda9c670b747864c2b81fe02aa545c10d02aa18e4621440584da0a3c10780b3185610145328a7b1ce2299455c828f151603d47194a8b851e2a2c0558e33a0ca287a545c05300b2287c7198a8a9ce329ec0d68a33213a054c7f5909e9cab2d1c6a68d951b0e09f48214ca5851e083c8418e811f4a0bac8598654880b02cc12a8d2d016609b407d8ca504aa013403f828f080938ce0c68436994b39d412880fb051e09546528f6f1ce13296147804b00fe10166b881ad080930ae136828f041e02cc07f8c2b194a34845328e331caa39ca735c29f05853956147820f00ce021c0d581c50386071c5638a4f15ca38761758e09821a0b7440b863a9a4309b405982511f620f7c690819f1a8a3acc70d8e551a3609f459d4d4581fe34e614f834705853486128828f1ece36fc59d8d1b1a723514021827d2159329607f820f194a29946908189213e0d1c7c94d219c3a2ae2652ce7501fe32940c482551cd60a7c1a381c50402069c035808b0096114c03f4ca581fe09547044c2b816603fc136828f041e019c6908c2b14ca2b8c6528e331ce707e40c4819f143e10dc545824f157138ce1a38ac70ce70bac3398e32985709b414780b304a23ec47398d1b1a8a3d9c59d804304fa30ac35b85210a6234e41ea8d3e9ce702cc12a825104da0a3c6df8189033e39c65c484371b99386e1478e729b7f3ec412a825101fe3d9c70d8dbf1d65386e147820f05d6386c13883370cc23cb47de8e709d670a3c5c98dd31d92010c13e8c2b0d6e14842988eb307aa3aea70dd08720de41da690c0b304da348455c80b304da348469680b304da348470d81a7016609b46908e1b031203fc147808b009601fc83081c3211a0a7c1a383332126080420584e3203e409a846ce6b04d9386e07f8e099f9e36fc8514d219a42355e12a8a649a430d242c380ff041e019c12a8ca503f208040c4909f053e3e6c52781b50a0e)) (q (ReplayFast.packedGroup 6 0x10cc2cf439186ca0ec21c3c387003e0e4262bc2c705a91e4626484fc896312c42e58790985716dc2914c1588de122a5fac2c706220b825eec1f506992e9618382fe8bd705ec25d45cb8b9617aa5a3c1e70a0529ee23784b88ec716f425c46c183e607b406c44b1968e1dcc258876309be29ec25e84b90b7a181430081cb055a2d1c3b986c10102022404180870b2e03642b88b6f01ee19842864a7b968e1dcc26f8a7b0ade1802258c085011211a42584b93860e0cf25b3c5cd0aba17a25a3c78716771d1c545c0890106205a53dc5dd0f1a287e2e485ea902f111420345fd8bfa0bfa33cc1d7069919ce15282f91fa5198e033868b1f423dcc318800d20ad198604580f301b118ee1ae83d3075d02a602b80a88c7318ec0da86388c7718ec63581bd1a6d18ee0dd81b7037e31ca31cc1b9036e335225ac35b078a10de1d2904100ed09b621781c104da12d40f984ec880b071c080904e87b3064404e431b807e039c18bc3cb00ed0c5614583391fba41e418a42ed839204640bf426d896a18fa0eac5a10a5a1622059c17f0306048425c40a784f208247c740158166029c6f89099154e00546af815902ae308432b8cb28297035c22d40159c7a4264553814b002a03747b38b6e802b052c00a900d1965005684c8aa71a4e052c7b38b6f00720d2407f8085036a04340ea80151cd6390a00ac29500290756103824f1b61005616e8014829742645538c2102aa32cc69380ff0692070c10085071c9606e42858e49205a3f04610803b034e03a407f8d27010a019c1768e43052a1ac430b807707923914087c0570155029e059826d021e036c0ea80e501d203740538b471ae2083c80c8d0f0ce62fd40a58d771f9a40a482f414b821604a431c40a782960c5c6968317014e3d9c5c440a7862e398c0e18d391d02029c7da431786920c5c59d8f6717ba05546d38c6e862f0d2410783171ece42bc086850b040207f40e281890c722e4a18bc20f1b4e142c10081fd038a06245458bc11f5e334a0a5cba5029633b40aa8f6718a9052e6a0828f05da052c76241d581663a540ea810f04da02cc18b831b080a2ae408780db04da02cc128804d00fe0f6421b90a91ca910de08780db009a02aa202c0db04aa29ec06f9019143d0c6e147820f1ce209541f180db00fe012c853431783aa043c05990a5080a09540768ae283ab043c18b81d514ca3d9c6908b3b01c635020eac31703aa0c6c6908ab8863702cc136831703aa19e40e28f77086d0c5e0ea8d2d03aa043c06d826d01660c5c285831b068e161e0e2820086372ae4797804b21450c5e0598437062e0d1c14f9050862f043c0ea881703aa2ae47e78189211907560598d5703aa4034059810f04da07540e18f9b062d075621b810f0162036c136828f041e02cc1a481d51a42293c086831b053e071478a81f8863704341078ac7063618e40e3903e83ab0d24285820103fa07140ea4437821e02cc21b80ed0b0d10de0598c15086e043c06d826d01662d9c05880db04aa0d245278ae3021a038c50f819f1f2e0e8418d44378166305408780b101b609b4147820f016610dc31d829f068e33240e281f903123caa31dcab901b6205c025807f07b6329221bc0b1086e19840858c2b038a071c12a831b851e083c5638ae505d60b74138863b0cc619dc26a831a985710dc08583490162036c147820f062e07e414f8f14982b10146b84b678cf20d1c0e281f9033e205e74f80e3171119e655c82511b7e3ec40cf8e1b1d65198612a8a4e886f0954519440584aa29ea18bc0db041e0d240fc81d583124282087c405086e043c687815917ba055c32b8c6e821f10dc202826d016619e408781d51ffa0a7c0818c2b053e040c60a8d7083ab02cc1368405086e043c33c83170cc2195c0ea46619eee3934081820f00ce2d9c7e3840b0cc2055c677841b19c60f5c22d466185d60a3c1078067010e320c7048d92862f10dc72680b304da10140878679062e07445b38661102d30e605d859e8cc3055c0e8820f051e0bac13886611f7a10946788fa50a5614c48558ce28d13147c34443179eee1094726828f041e2d9c17582710cc63e1433b88170a0a30e42f8831703be05b4621c4a709d930e62828b21884a13ca40bc20f051e0bac13886630cee320c08682dd0c760c6c25385051e31043e1478067021e0a7c40b80c10356073c0e98b211857055c6648c1586860b0a590c0871b2230ac6b886311f76093c6a68d95007a0f3403b4817821e19e440b8f77053e417460a8157199239d45904c15853e30ac60a48178cf24004087829f051e083c82e88171872055c5908cc898730a7c60acd7116430d0c8134817853e205c0ab8cc918720d0c2ff8332902f102c82e829f190637940868d7106860cc427a82e91829043e33c8657021d0e661cc841108363b8a1cccef5081e3b92087c679021e0354726828f041e019c5b381d505d63f1c26182710cc23eec7de881702ae33b42078ce31f4a0e64295803f076e0d7466d4399851e3e9403b852b073114f629b853d0b8d205e107828f05d609c433186771b22320c207810d05ba18ec18d85d308d21242087cf771c9a0a3c1078067010e2d9c1758fc7021e39d4086815705ba18ec40b8d92821f083c1478b6705d609c43318f851c9a019c7e384c31642310c0ef863902da043c2564c43841e) (ReplayFast.packedGroup 6 0x8841f585ee802b2f5c37a8099165e059400a86c5012200a400c808d092e04dc36d8465025605247a48baf1782130c25484bd0db900561108b2f17ae005401680190d9e125c24d86cb0d920e340a48379198900561108b11165e2f5c13384a702c602340148019092e126c09b8bd50a16141c69880bd003201fc048802d011e023400a838d02921db2133c22116222cbc24b826687d7032c0648091011e16ec2ef85dd1799099e5eb808b0052006409b82670e9e1d0404d812b02922bc2133cbd70192031c048808d168212f419a85071659059e0958f5a82cb026459786f51e1e088437486d3011602343a6809b02ca2ccc3b541658f0a1d3406480c7011600b400c8bbd16821d6c1c783350f3a0dec1898b9081333c3c3af8221163a1d345de876b0dd21b0c048808b01020064047802b011a1e14117822b1a322d546e68dab02ca059c04c809704ca099c1f54b3382c62cca58ecb1d019602f422e4b6b84fe2daa58ec2211e1e1d7c3bb87970e9a1d6c0168019088a1e141c7837b1d191db6045808d163a1d0439584a9147631c41e48c6c8ebf08843b684c317d22f4c3af4be98122023425e4b1d97d22c8c1fe8b1c97d30ffc2008cdc8edb088437a876d17a717742f7476d84422f5c06580c9018e0cd4279876c9623032401582410ef7177c2f7476d811e02346988e8505d6052465a475f8ef61d7c266876c8ef7131426a877a8dfb052466646f9888a13ea37ac2210122023458886fd17a61be45de86f517d2130c25e4be98116023423284fd03ae11fc09281a10d8e062c5ea4bd38dfa022c0468bd30d8e06940eb8be5898a13f25e9c1631fe61bf2588c22117a62cbc363816316221b525e9c221019603240638091011a1be45a084bd066a390c1a64b11811602345888b32979f058c7f94bcd8b3e15f259ac4c91a6108861728bcf04423c2c36a4b2d967e2cd41758b2c96570b1c5954bb7858e0b5a598c08b011a069a110c2e5179e0884375cf0b0dd52cbe045808d1c952cae09482d6844308846818f3a85e71634166c6a71fb908865eb8019005608841a48345059a0bcc5958029003204d404582eb02522c0413d8c2685e70d141a48029003204d4045808f05e604a457d8b1181361bc2179c029003204d4045808f011a0bcc6dd812915f609fc5db8c1f17fe0b741228c0c85e72cbc6348d231a4a0b7413f8d1d048a3452166c6c7059a2c44179801900562cae598822f16552c460a48bcd05d62c425e6c0bd0122023c0468cb3074212f465a84a90d992c460458019011e00ac11786cf04562d5c6d6422184421b3c3b0c22b1f9108860148019026a2f5c045808d167e08845e68bd31622054c59442218052006409a8b3f0192031c04582eb04420cd41a1876116822fa23b0c1630052006409a808b005604a4117876104562f940c68af687d70fa41f58f7c97a709ec13e81911a0a093c67f4bcd81160234579827b04fa2f4c1278bcc965b022c0468b2d166936ee045808f16d2063c60e4b7784fa09e45bb4be98196031c048808f011a12fc25e85c109e615f42ff834e9663022c046827d04f22cc25abcb5704f636ea5a0c091011a137c25e4b3f811e2d0459f818d031e2fa259fcb410116023c57d818b167d392e0fa81a49b4736b464682dd1b45340e045808d024a069a5dec091011a340a5dbcbb71c960d145de4e4d825204b43654e4b975e2bc40c68bb0976f2edc1758bae9c930b3468bc5db1e9d2f3e38b8bcf1a2e1b4c0b1876b0e16024404684bd097e130c2318f489a2f1c2c1668d09811602340d3812505ad2f46045808d03492f3e045808d179e1b4c68386e917a22cac11587849657022c047808d1656345413d8d169a0f0064015822e9a0711bc25f4bd1869206925e7c6e9179e062404580290032023c046813502522bcc5e6827d17a12f3e0c4808b00520064047808d049e04d40948af317a609ec5e84b2d965a0b745d78c6503222c42596c08b011a34045e7819116592d06045808f011a2cbc681819117a112d620a84b4966b022c0468b35044308845f7818f16812cd659a8d0897ab022c0468d07166606445ea4bd78052031c0a64b3597ae064459a422183160634580421f843e08842e34e45810e0a1c7ee4e438a0e13ca71ec10308b938ce03382070c11387604484170d61386e14a81bf0c61382602987869be317442fb4de581fe374e0e280d89b7f12ec78b4db181fe369e0e380d89b2f1224285849e9b2710c41da4d918536084c13b4d7f838a0a7c1a3832a9aef0d241a28e5a9ae3013c03f4d5f8ac215744bf4d578aae156c2a989789a9b0ffc1fe8b029a870acc19d4d4187f615f269fc10101e62c2269bc2791fe134d601c83ff013d34b625483ec9a4309ec6904d2780b204ea690c09d1fca3fc268dc5a112fd343e7c28627013d33ce0da810d02d132960218ca499e340542254cef811e0a9406c4ced823e0cb2671c60d0c31336e104827d1fe1334e143820904f209aa664c41d0a5a0e92652c3ff04fe028415ccf91057132562d282bc98e70724637c11902990e46214839098d7072c17c82a506552cee17c84608f1b026c204478781ea02aa33cc3070cf11dce28885b88e8f1444292413f822605fa09cc13f003604e239cc2a5066512c63c384b116761dca258c4b10f1a02240418747080e110c24d873898b7)))) (q (q (q (ReplayFast.packedGroup 6 0x142c6e64c8b9a422fbc0388c8b1a47348c7694c8b877237340388bef1a4201b466c850b191539ce0ab8ce09a430f141df832f17de01b42478ce097df2fbc0358d21065e01b42478e71944a0f145e34e63878228e2690c07100d628f45f78c4d1a4228c229ac5810a6928f61dc8a3c9cab083c7b84e2b851e336a714c22b05b534162978c6c95a70a3c7d24a3d81a202fc22d439b8512081c13f87bb01420e6c3128fbd20ad182e1958ac4865f28f4305807100d60cbc569850515ba2bbc1de8bef15a92b4e305832f1a0a2b4c71483bb00d62fbc56b4e298c160cbc6828ad300d62bb2569c06b07820ef45f78ad29a0b0cbc305807100d62b6c68283c717de2b3a682c32f00d601c456f432f947a0cbc1df83cb079201c468285051de13416038806d1dd633942838d04865f182c1978a3c9a470f3476b4cdf804e005c1c64bef891238a2197c023002e0cbc038806d17de0f0c76a8cd90a0e322a5f7cbef1dba337428381571b012fbe282850b19be055c6c1460b80e201ac3058a3117de3134690c3cd18a12fbe3058071189e0ee406880bf17dd182e1dc80d1017e182c1e183c518be318c5f7c50508bd182e0358a3707722fbc03585050c1628d268cc3bd15a5153634786548a9315342dd85489a0306bc6804d0d998a055c6b64b39967234340c78b44967306440c58b389917055c6be4c7d80e201b468c8c8097df14042524a59840e32ca51ec5011f9528a681b83ec941f0d6c1f646e78dce08ac3c147558eaa28a4504818d144d1d563aa8a0f031e29623aac1910316283238fc22b0a511bf606680bf04023452305c07100d628e41e08a308a0338ac30581490a02126437745018c16052437e81550a0210d4038806b093e0f941b78a3d0de5182e37e8e2b019a1d5405f82010a0210d4038806b0c1634840ac849907ca1c7c1b78a3d88ca1202305c0e901a20334038806f00da321c6448c8118ee13cc20785310c1610dc51e9056886f004c0038436947b0a5c14a8c8b0bfe31f237ece2b019a1d5405f820100da01ac37e8a3d1a42126438f84651a46176c24946fd829238ac0668755017e0804068807100de01ac01180171caa29fc5408a6f14f21bf427985310dde1c0424c854d0de604ec0968bee9cab1d546914e2b819a1d5405f82010a0239547158e5b0292348a72dc07100da01ac52a83c114993956038806d079a0f0c6748e4382ae3632715c07100d62a041e08a789a2b01b40358e2a9833174c2fc47559caa126417285ef0b92177c37e8d151832390c380875508ca3d1a72ace5505ca140403585ef0dfa34541e183c115dd3956377814900da3d841728ccd0dfb034406686fc9c9717442c085f49c8714c475546fd8bba13ca280c0d1019a140427986fc9c57385c7158a2d00da01ac523c153148d38ae0368e1700d629ca714c023002e04ea70bce1702ae05645dd4e1797da055463d4dbb94a2054c51a46fd819a02fc70b8dad0dfa385c0358dbb1b9a2baa6ddce2905ca36ea714c07102ae367c6c583c502921bba70bc6fd1d4a373606880bf08bd36ee038806d19f6339c64383c51a4136b617282009a4b2af4666815518791bf6066850101a213cc0368dad1a4a1dec37e87009a4b140406680d109e6126403580bf00da008c00b8d2514a60b941008c8702b204ec5e24d258292349260cc06f00da01ac0118017153632a40aa813b183136b606880cf00e201bc295859f1a6334c47148e170a5a38aa698cd311de214bc7794d318a6214cc77f4d2589f61bea68ac0711d3128be1888f548e4b05ec0d145018a0234542ee8f6100e201bc0358023002e348c6988dad02761c7c6928a2f025a1c9451b85ff0a9936b606880bf00da01ac24c814908be2942698c06f00da01ac0a48a409a4b01c40358023002e04ec38f812d146214c451c4a2f80da01ac011801702761c7c0968a2505ba28ba691c6fb03ce1bb2280cd15019a02fc2ee8f61040203440358a7d08be12642804d158bba3d8468a8d230a03349428087509a4b008c00b813b019a02fc100807100de04b45f98bfb17ce14c4392854d17df01bc0368bf917622f9c2ff8bef05ba13f437d4d238046005c68a813b017e0344036845d1a39348639981e70e3134760ab815917851c963b8872503ce140268ac0bf0bba3d84068849908be345268cc15517e5345606680bf040201b468c8d150e661c6437781e70292321268cc06d19ee055c6cd4d15819a02fc100807100da0f146728d0582ae3622681c321069d1c7e3a881e70e3d33fe0968f5a996b15e42bd854499670a247b84c718c16415a636c20718d30a5c82b4c2b8892309e5cc869c983f012c078807e981b10c41d84bd58a2e15f25e6c0d5018a08025e0c5931723145c2a24b1d86be0fea320c10b031e05aa0b4c2eb04f619040b4800500222c72320c6411f0a400c3138269000e0272599c4a902dd2cb60df829920392c761438d20962301940de8fdc84730a3c11c47eb80b612241c7476d823a05322c4c67b0b110b3616685888ebf1b04286475b825204b43f5474f80da3e523a0c5e10c011bd62ae8fde8b6b0de424085b50a4d1bae2d9847e8dbb071467746cb834a40640d146c98a22148a361cc2b05ad099e00d906282cb015c05741638bc216443014099a16201da00ac01501321bac38b41379c822e3c13d8e588133) (ReplayFast.packedGroup 6 0x429e22385a90afe429c80650518566350c18390511e99436e7a684331d8d0e9e1d3836ca07701c481d50d9806611e25c9c1e709fa130c5c98ec6a1af05ec84950d586d20eda869c1a3034a4346029813aa13b427425f50cf8b7a17ba866c0d508b1432e08e861aa193178430150c782020804862c0d508b9430e0f38fe6a1830074017813a9dff111477f50bfa0ea42f602b81a69e9311a42628f48a17711045a350b9936e42de16390aea16b0bfc859c73901820714365473986061ce417f50b1856616aa857c12d05ad42b614d82fca157031427950a9824a068a853c4c309f542962618604a0eb068c83a81a6a147014412d45cf8baa17da16fc2c70b9e0b7a39dc0611e1e1cea850c08d0042424284fd08905f917a62e785e8a13b10ac279509980d601c405f80d108ba0f92849d08305fe07140d1509185fe0c040479088a11f02340478300a11b02f4063820117a1422616782d10069421e190834ca107068c0d380f3040142061838604a0ef13b42198602a0df035c276506d86421812833c445098a13ea4b7c445088225ba832c4cd09f53bfe22088429d43133477f4b8d9d423a3c2008b8ca0c707c41a7506189aa3bfa82fc54b0a8e417621883aea0a315fc2d541e38566078c1a05011806a0b3c74c4f5f899a3d7a789c27f05b514d61ce85348ba317442c090108db33c4c36c504f852e3dc20cac09b0329410e16282d6832b04a40ca504180b60e2a81fc0eb14b140de237903380ba0164245502d86220cea814c6a70d1511fe096847ea04b315c467501f858a0bf2240c37b090140762df85c30a8940662478b0a8db30c8436c50158d4a1a2a808c4cd0be905f60be832920e612ea0a8c2c702a13f562ea83111fa940362ee8600a01308ac16a50078456315a7f8c31111b93fae232837b08f93f9e26684fc8db31b643024fe180c21cca7edc5d309aa17e27e5c1e10f953f1e06a83329f83044c09a439b81c20e6a7dfc0610e751c66030871886630a940e583309f6b04b47f04faf8baa0c442fb4fa58062007c09d454f8bc2153a7cbc3070bed3c4e1908f129f2b16842814c698a2231a27c9c5110aa2148a7c8c5df0a893e3e0778ba69eff034c1004f4f861e3f5a7a1c3791e853cb62c08df09e57070406c4f15844a0b6a396c0610e593c4e2bc86069d8f1774302413d822604f20ffc1c103fd30ae0748c2a82d30a2c0b44b77836e3dfa11ac087046914d62e8853496af2ddc5ab4c9581de325270dc0671c35365e1ee8d9683ab10740ea466981c219a274ac4351d8d0dc604583709cef010c73b4ae180ce2b8268cc3c51a312cce0dc8b329abf154c6af4de781c6379a6f2c29f1bc90f6602083d884d30a441344e5b81d63c4a545c4150d7d1af614986bc8eff103474a4747839a396a33bc0410ced1b962a887468d73074c812465381ba1ae2203c2a30ca50a0e203877f0dca08ac141476f80aa08ba141c083010e0a0c37247538a6631c239ec17b09791cd60bd84bb0b8a0c0a36fc433054e036236bc42f0c75101e36b840715161b7a36cc5bf05f9101e2038cff0106021c36c8f150ea5101e36b80890106125424b8735080e1dbc39e85cd0bd11dbe2af855d0e791cd604480830e6a101e22184068dbf020c04386df1e2a1dba78ec12505b53c660fa850c8e8705ec75946d78e861b5c04380831e2b08ac1414eff8ba617d277ac5df1ec13b8e2e1854a9dab03dc05642b784f20ada638c43718e108e61078238923315742ab89189d93157c2ac856313ed3b1e1e18c7c9d8b15442af855d130125de4bd8d5712ed0dc603580f106e13aee103829504653ace23784ba9d47073409f4e998b8e0d8c28dc51b00693a561ac83fd07d93a1618183349d0301241e3852106fd396e21584b709e1390e108824099170a2c07785a71e3931a616385b8947b14cc6344061947a0182596c4a9149d0186036806b165a018472d8a508ca31894328822c80c30184596806d07860f1467b4b2d80c2322c1df83c3078a390c76f806107723a046458061078a0efc72185051659322e03083b919163a0674084a49917390c030806b191614142478ad5077a2bba740c48f0a0139d632a90569c870ee40138017071536b62828c429aef12dc0c04b2d891e3b82197c155198d01861dc832f00c22cb473a815500e201b46bb4d2385660d0263ecd2307920f2c7764b2d865e2cb40928c7d00c135de67283cd19d12cb60308159065d19de0c8867695c3021c107860c8cef037c04f406180d601c47218adb1b5a0cbc0368a4d02122adc0a48153028e29e42838add082201bc038806b152a033c05f8e8100c20a2414a8aad1aee0b0a030ce8500de01c40358a95019e018401286330c623e1433b8fbd1e1a2a9413b82e90aea15c456c8ae116662cb453182f915893a16038806b010e0224552857515b13a0605f807100d6005c07180ab1439390e6d6806b00e201b4526832f0a16390a6d6c06b00e20cbc55b806b00e201b452683b9019a02fc25281531b5a29e2721c15314f12fbe038806b19162fbc5674c8b9a322b5c1dd8aec97df2b6c1e38ade865f322c5f7807100d60cbc5678adf00d601c41e38a3d15b534661e08d18865f0cbc5f78c8b091e01b40358a4b077a2952690c157198d322e64583cb079234841dc807100da33a47768e751c8539de13f80a09ceb)) (q (ReplayFast.packedGroup 6 0x2d8420781af011229621eccafd15ee0e7c57d426f8182030c2ff833505d20cdc1cb852b176606440a983d904de32748028cae87b332343348c8e84df082413e826f1fca0f625d9c08317fa30845d9839f04fa1adc6074c2198460ffc6104bfd97fa2ffc60e8c2504fe206a5fec08317660e7c13e881b185d2ece5d98bfd180e301460081af1967083c2068cb2a2bf00c41c5515d83ae1a8c07e850d090a03ec1a785ff21fe15bc25f4363806600c41698362a1e31a8c07d81d706a542960a98afe9edb021c14382791ed91a8e02886a28fff1a0c31547cd8ffe079c3e650998fba157c406508181f2070c100505ba106070c0d15047809a04ea80dc0f904013e2e7cc861b0182006c03f4f7b88520d941db4e758a5e31b432d86ad0acd198e33183a5001e004c7b84ae195c239d22f3c4df097516c62f385b10a493d1e1558e429037206c796cf0f10a1214e02e905b045d2136206844a905f0174117481b905e212485b881a8ebb1774170875d092520be4178497109520be40d884d0bda0b9441781e71faa214c67ecf53060e43c4302484d8bde177c4268cff1092126441d8559109d1f2621583fa8deb1f2437a8cfd100620043ff8f2d055e16043fe85510b553cb6172834b060e3cb267ec6f50ffe33f44004dcd81f207ea37ac7c910023bd440186f50ff933f62ab8fde99bf3c3c4014c8780ba44a25dcc5330a5e3a6a5d8c1c1011a04047c5479b81de411a3c5c1c51ef51e0e031901a8ed30ff474046ed821606b40b546e787c603f42828f2081a305640ab8bb8804f1bb406886e70292009c28084c30c0a0c1c2ed82c705c11d7618390a48def039c03b46e7894a009c787909906de1e0c37b86e70a4d1bde038806f0a1e14442a5878a8ddb1bb4261875c8ddb018406880270df6008c012875d098a1bb4300906d0dde1bdc169876909321bce67f86f28ed3128423784b90aee171a376c6ed0df63d4c068802721011d762808f0f0e11034678780d08e2b1a041bf46d1844a0972068c6fb00c2034428084cd1762126467f875c81a31da40a480d1019a13cc37d879b09421c5436847698ed21c225f7c15502b2321a3b4c6fb0e1a140238ac5d31fae0c4c38a87431e8e1da22fec17b0b8a0bfa2f1c5bf0b7a05ec2fe85ea804f287c013412f825e2eda178c2c905e112462328490804f178c2508027002e14042ee8bef071e42625f7c6fb00e201ac5d88dcd19be2fbc63e8e951a32338e1df8ede8bc71bec03085e30a02177424c8bb1899a1cfa368c6fb019a02fc0368023002e1b4409a81fb03c204a45d845e38e12052437d806f00da178c2f0878b19c645748af8cfd1959457e037806d0a5a14cc655515d80e201bc0368cea99fb01b4299853119f9338e2f0878b0e1205242de85fb19c613143b4915b8ade12e2671c07100de01b46548ce70a6233ea2f1c6fb0b9201c4037879b19c6178c2a48fe18afe17d2671c4cd0f351c36266870c976b04bc16b4775891e38023b8c15502a62a023a8ca910a662ada37dc6fb1e1e1dd2399cce300ed1bee037806d0046005c3998fe10df612643a8813b025a2ed237dc1490df51cce37d81490ee2018424c87328ee3008c00b8751027604b4038806f00da2f1c5df85310ee2177c05d4fe3840e3f8c75d4c95851a325271dc4c31c750dc60e983709cef038473b43d981be0f621cdc0690735131e14484c6862b06c418a4f139e260d028acc5dd0c020ab47635157809a01fa8aac5e10b3a180a8a9c05b071145460808fd0a29f07dc8a4433f85660cfa8a6c34b22970a846d85149864a0c8c06c51478646180c1508fd8a28b137c286514389923d528a0c08d012212fa89fc5bd0b7e048a850c0c701920ccc850416981c205a2522c15902a6291289ec0c709e544ee29f85c6a27307d40d45123a112448a89bc0fd04bd44d623784730659448e8918034a267030c7bf513183820cb2897c05b027544b601a8177212129ce6e88b8f04fa3902523ce1714e6291c5164e2d811a023c1814b6b9c5a2dac6d54e939cfa3a3c2f98e92a2530244894511182f24442866c0c12199379e0228de6a257072c196512986be00d271dc41707310dae1b583fa9c7338e455083bf1c75442e2e285c3221543fe06090fe82e305c40d181c302452fd62ea8bf4a24f11a423289b4a24b05d425d5123826205dc8495121861e21ea88fc11d0b8d44761e083cd156d446e02b8fb8a2330aac1205115a22a420a4d6c4cd09aa26b24d4c985088226a288bc115022e171a88ac1c70345444e16482c71101444623b84ba92cb111c4b78964a20700a4881510f82f612fa886c0c301820cca12bc2a904ad442e1b69088a2130d741d9510784be35c412c4a018aaa28027a3c4d51e8d441614f83329e8f11a47a35103803204ec5985101845621da4eec55513b943fe06284f4a1fb0c4479650fb89c6181a87cc093035143de46e8125176d146e2e0847120bd146628c851aa1eb05ec17f50e5a1ca3fca879c22b174943c626184fc974b0b6c16a81250b6e2e9424550ef866643b615682a90a913fa67f48448a1d71a3431050a982c242a22dac12d0b69266e26a899aa1d3232418889d493bb3bd44ee50e784561b92872c161034516ce2d984aea1c7079c870c4450a05437e1838d42974b0dbc293496b8b8a2e92452c8a5216e25aa86ec2e50699) (ReplayFast.packedGroup 6 0x12e2402c4b71e4916de2db82d48deb1bd44024bf3840e2f8e144905697c31a1433e4bdb8426321a5ecc02d076d2f261ff8c2a8fe304b43f84bc7937a270e4e385511385203e40785511025076607781d8978b175418985f6977f380c66782dd1d0d2ece19090db1d8e3d348a69086975f0f6c1d74bada22e00d25ccc5910a2e17842a34b8186420d2a5bec22b0b612de62c8854496e300748454b6f8866452a5b6c59120192d8e031806500d229325b0c4f903d1144e02a8fb886e709fc00980090caa188c3098e77045a144c1b98522822f044c08b84ba96b339fc2988df696870a5411b4b3f8a62198a47bcf9f15a522664af88f7062622623a9c41d0ea52cde13e840110352cb606e8076962b06c407686368beb108c1da45b3899216cc2fa4a5ba2921812522ca451c3e3b9c2998ef8948b2914709852d1c412916298852f1dd128ce519818f03162d0a519cb370322342a3ebc7d7160928ae5ec818d17e11f5e5f9818d17b51b865fd8b0d031a2f8a367c191031e344a328c78504561ba2324c6cf0dc209f459f4647808609fc3288e76808f1224023444d805e04d21f4c02d071509be154825a84cb445c09a4227821a05aa10fc21f04ed011e3eb80df008e09bc0a98a2b044e141436b810901be024c0eb833709ee29445268a47081e09940d881ad149228ec1a1808d020a29141f48a4f07fe19dc31586a10892113403085a51976295a1f4c42b096e2c72132c04101be07a43238f810c46027c1ff8a4f08562c7425384b70c8228ea113c485092a1f5c06f804704de024c89c804109ee0cdc0a98a2b03ae020c2868ddf044e294c5268a47036601a420d81e90c8e19147c0862304061ac404e826514760fa43248a431466292414c828b14ae03442138b589467072c17c80b28c930a4413d8a49068603421f4c1b308423c5c5ac84a7148a136c145827b0be229243398a4284cb294c0b086ed1b7e2cb2113c49503ae14346ef84850fae037c023826f008213dc19b8a2b010631cc6df8227035a07a432386451f02188c3768f05013e02741f4860f00d20994358460f95ba12a456c43e987d22b9420d8ad884cb0ba414282650c1e2aa42548aa68c1f09dc017861a844f037c0238c730fae28ac020826f01060cdc27b8a6914c629940d9806906b607a432486470c4602745bc860f040a089c4178a5a945705643ebc26f0fae125424b8a33162a075c28686d7021228aa58ac0df008e09bc0eb87d7092a125c519850d0dae2c52519c0932272289e78787e092ff10ac58e47d78a0a1f5c0d681b316c631cc5f047d781be011c1378093227225fc3eb8039066e13dc0f48b990c911f5e2828a37092a12146ef8a31091e28946398a271d6636fc51987d692ff037c0238b6118e614144bf8b6f12fe0f1463983b91bbe2d6e5ad8bc692ff31cc1dc8ddf12fd2d861dc8ddf01be011c049913904de0cdc27b8b61035a07a4322820316e214147598c4f092e3c5c625841716d92dc619b80df04de13dc0238b61035a07a43238f8116fa39c4086816b094e3c5c2828b7096fb0cdc06f826f09ee011c5b081ad03d2191c7c085051d663c5c5b8816b16f3041c30d4b7196e20f1451b8a33895228ca5b8cc63095231625b6c4a90ff2172c26d4b618772377c5b04b63836606bc5e24b5b98c6123c6284b27894e0602137cb5b01be011c1378b2709120ee46ef8b6318e606445b6897f92fe28c25b6cb6d16df28942478a3696db0f145b4c157178d2d8e0c6819116c3289c5ed83c517c52d6e282826e96b3040c22d4b538a6231c25a8c2950d610f461e88dde964f12547878b26969f030406a845a964f125c593426f892a125c787826f164f211404d896884df037c02381d70a1a1b5c244818d032209bc6398a2b162b28c47318a349457055c68e83c3177d25fe0ab8bbe8cdf006c8af426f97b62f7c1e18a26821307447cc40d181a2291451540b5975e055c5134047892a3e2c0eb86a301fa125407884892272143436b80fb066e13dc878824d04a6011c2a48109016a09bc33781af197e32f465c8c9f0a620f0468d466f810619bc6168c01185e303c614840f040e14c4827466f8322054c0f48cbf1972323c64f86490a623ef4636426f9982054c61840b5816a09bc03382890cde2c544bf8c52962b06440a99005193525fe6308c0b081e3e22337c28900ce020c337841d03b23e2464b8153180d19be14480670cde06440a99005192519be6018c4d08263e22137c26f0cde304c0a98ca28cdf0a340418069083a3e240ec8da884df32b40a98c1a83b30a347b440b58a9202dc0d7897f016a32542d2866f04de1a840ec844f078232aa137c549177e33ac0c8880c816b06bc05a8c9704de2f0a4bfc1af016a326c5e4826f83223fea0ecc5330b4a076440641098a92042458a8289169e09bc0d78b23164e2c942d283c10a6625fa58acaf902a62c52137c26f081e10745d64b4f963e054c582426f84de2c340a98b2484df14c4258866314b20f045ad410996322de45be8b8116fe2d8c0d7840f078214b414b8662808f075c35180fd00a212548788253049a03c4244850d0dae03ec19b915d069e17fc87f8673096e09bc1cb852b07160d541ec804716262d645a88b5b16a62d3c0d780891965011e0238b6116322da45b1810904120a3c5704b61873e2dc45b68b1716de))) (q (q (ReplayFast.packedGroup 6 0x31c01080bd012200b404782c3060642442e283330bfe130439186cd0ece0acc1f5460b84fa09ec60045d58022032c01685d509360eba2eac6870e1602d42bf85910f3a182c38585d51f2e1c1a343c01101962f62305cfaf0e5102d6048808f17a9004600880b50e16182c59586d28c17004405a860a8c9335ac0ab8cc28c730554619460b8e160b1c68440b58c72182c32480c70052053405e8019011a04d40fc8073016a05540ac8c64816b02d45e5460b8c1619265e88639005a006406380bd0402125c7db849b0712190467f872e8c830f1463e460b8c72031c05e81f90c1518e606480c7011e02347b087070b7e1774742460b8196032406380bd0c7239343a78bbd09320bbc048815502b22fbc6418c810952182a31cc019005204d4048808b011a19040a18f6f0c720f14324871d093233fc39046498192022c01581df15ea037401c84b50a5614c41208be68c832edc3634639818e00a4172814d1c2d182e1e2873087d7077c0948bea85df032c0638bbd092e13b20a1cb390fad025636a8095142209e450b409584f609f45424011802202543c2814318161e3a0a1c0c70052053404a870b0122022c047808d0a560fac30582510496095404b8e5d0e0e0c14394871706120bbc73f8cc3170637dc6e3835b02861bfa305c09507d61e5c385808b011e1ba48478717002a1ca418482b31c5e394c1298b5687d70324063808b011e02343078e85012e093412582470dd219446d58db904f62d52134c0c9018e005419540978b7e3b8a04ac0c7017a022c0148019011a02542ee8bd300fe3d84129849b09320f8c1f0901b208e06847268269012e2edc3784269811602340d08091180a311c2908649160d025e0458d4d012d05b657b85211605025e045808f012d02561f585ef1ec2032c06480c7017a022c0148019011a094c126807f017630e424d849907c60f8480d90470342393404a8bb70e050256048808b011e291404a8d4d012f301c6118b09166e312204ac7450aa21d2a040cf130dd10046008860b010202542988793012e14c438185d50122023c046857d0b82170c8a083030eca1c4c26a83130bf1025e06480cb0b3d025606480cb0b3e0324015824101222a5c20a808b1426023452e808f151e01a40638a9d0a5a15f42e186e30e923a1404a809b012e2ddc5494081819200ac1208091011e17c4040816d151e2a5c54e841506b614b4149858f0efa1acc7d087890abe0e920b6c5f1018e0244014808f0a621df4381814d02da05245218a4f14ae0a3c20a835b0b1e40a46644081810214c43be85310e06031c0488029011e05340b681491486293c20a835b11ee0e920b6c55f0f1102560468a5d018e00a40868094810300a406380c9005609040408095829a2902040c0c9005609040488a9706b610540458a13011a29740478a8f00d2032c063810d036a123c54d85ff15260bac04084ed094e05bc321869707e502062828507153229bc071818d16ed0046307816d012a0204008860b018e006401590ef1dea1944117848f151905b630780110192031c048808f011a12fc2e28e84810314ac3058091011600b400c808117ae282c5278095094e2ef40b6838f149505b61ad8415077a100451483a4812b183c50e408197ae14ac3058091011600b400c808d1476282c5298a4f0952106c0dc835b01020fb434886931f423e141d2864107720ef45128a4b09120e32040ca530122293c0468a3b095202045f4876a81030244527808b141600b400c840114960e2c24c838e8023183c30580690122022c040808f011a2a0c5eb8a1b0e1e18e43438a3b1416290c5298a4f0952106c1ad83f3052212a417586950d261a5c8018f850c6e2ccc0b68095002209a2387cbd71436032c0638a1d177a1c3c50684f3011e0244553808b142a00b400c849b071a14143958aa2941b28745de8091011600b400c808d05d628345328a8909360e342828a610e573464395470f943a032c06384f3177a02440168019011e023424d838d097e14142e28d19060a1c3a343cbd7143614ac0458029011e02342478a2114d22aa4175829114921a1c7d48f8119b633cc5468189031e402c51b4a4981222b941ad8415005a00641d283b9077a0e2c56a4a1b943629242478aca94370244563808b143600b400c8a890936125c1c685051a322b0c395c4010e552a26065913c95072a0c307879d0e16088439483110e162f5c0a48a489507183c3ce870b15061c1c3944a8386222aca383d08f00290886047808d0602088237fc28f041e010c57046d5942a2a0c13f8a9e8c1f178428b8b788c171bfc305860f0daa17845c885ff0e0d1b5630786d52282287606580c709e91b5606480c7011e02342de85c517221b542ff8e848dab0234531808f154a2b1418286d48c1f023453180910c1d1c1e0468a63011e2a94010802d00322b1484886d585d61c5a305c5df0bde3bd436a852b011e2a9400c802b152a2b4c32a8fa90c1608bc544460b811e2a94107808d14c6022c50e80c9018e09f4715826905d2182a36ac0c700520534526808f154a09241228aad151209e40a486d48dff300c06380290dfe031c0148551029a303c38346ff829a1bfc607c1491499302e2a887968c1f12f4307876a9807031c014814d149a052438142cb806600c416941278596049c16b4bfd885a) (ReplayFast.packedGroup 6 0x2bec1d1865d08be14ac58283b908361842537c66b1f7601dc1dc90cc949f03ac07386c595ea15945044667839e074c80c8af089df18ec58242bd88221e0a149ca69161a06ac06a80c105262be414b852f057a2bc40ab8af50382071c0e28af316162c0404282dd1e8203a4584848f0a163eac58242bd852e06ac0e18af501ca293c362429380c601cc0d584ef052628a45788b010392070c5798af5010a03943588aff0cce0af2534c41d082610645828b0914cb2c1c52ec3d70c69293e1dc83c507960f345828b031bbe2c22277c4ef038a2bd40ab8a49874a2822277c3a5141213bc0428af3038229160ab8af489df282458082990356055c57f8af5049209140e38afd161a2bdc58580e70b4600f420f85f316221e0c35383c507960f342c68b0516062c2429584ee94772bf451bc24915fd0af61248afd0672168c15e4a29838a28a2149c0d501820334504829305322bec58086dd1453073c512caf51443055c5784a158c762c0a21dc07100220364677828505520a7c57d8af915fa083c50a90570cb619ec21d44d1852e102c2178423085216345858b09160e0f34074874509a2113a50ec0e90f05285e2a0877d88620eda3b5c0ff1c9d1b9e206835907dd159e58183570acd1a2e125876b15f915960b683a5849a2bfa0b6c16d074a285c58243a58dce2c2c3178b0302da2be4586801101f201ac29883bd06ae106c1d2868b1f423dcc34e8ad315f60a9c2b28af10386393c8a8842d16122c1c3be8afd01de1e2e2d386c68acb1b9c80c416d8c5e2c3c5108b03161a2be4297878b15ee05b450e8c6d07720f1c32d8b090d5a142c2b285e509491e2e58680f9009e35c479783db16121e2c5824a21961a168c3c44a1d95ee05b473a4a1b87720f2c1d8835d1605285e1ed8f35003e417250ac0110a6214bc582903d161d284e2d28f8e9423053408d911e941b055c5044a0b86861ae24aec15703b9247e24781dc91ef104480b48f583a617fc2bc907c91331d2457b489780d603ec06c488583620a2c3584883810e0a44318484d881e10342088413160a2c1c5858b0f01223dec5b7873115f91f5e144828f15fa40e457d46e780d603e431781c70a0e2c0c80d87d70dce2c145848357081e0eec58680110f1610cc06c8285054e0aac57d8f9d15f11f5e1ed814f1dea12923cec3c116191e5e1d287938a622c32389c1bd03721c4c578478f81d201da3c5c62f16060d5c587800f0b422bf412885668f132bf43bec25515fd1dde07785a7089d1db629890568ed7003c58645678a5a2c0c0b683bd199240542b34767810e39523b2cafb18d62bca3a9c0ef052e0f0c3a9474f84f21ada3a5c011161916262d1852f05120b3400690570b12196a166c28900ce0b32362c52f01321b123a4c25315fd1abe584852b05120264818840f082610445828b0f16161cc457a815715e2074435740998006003404c4731838e10bc0388b0d0022165439880d88e8b022420690308e632c3407c8a090a822be429581c70e622c043578af10dae0b745818b431eea0c6a398c42f0e5f17fc7fc472b881a1ca631a8b068d5f05343b6811b0a7907760a68af083ab17c4279400f8e52325429683c1051a103c00783a50d161a9c0ea400f801e169414680ef0782103c03481d50cf61abc31b8699089e077426784fc8e530a3433386af03a91c8657e828d01de0f0c3a98af90e421c8e1228afe8e432bf4586852d078616940778af7007a01dc30e86a50e3b3c3c2b54717883a15dc587471398e62bca388c89912460c24472470f91be2574184891e8e171c2c44b831311e91c2e188830f11051c1e44c8311061e2212381ce4304c11bfe44a831311e51bc6378827d04f22c62378cb1304f6323a371cd0d15691b6e6a68c488dab1b5462a840116111b5620183fd160d1b4e0748c270d8d1b3602e838e8d8f0ff442646c5852e40c2359c12d0fd91a56410822b11a51a4e23384ac8d0f0c3c18888808bab0efc6c244f1823e05fa264c0fd22ad1306188912087d7014403f430587860eec56b42d982a629320b3c15918990326120825a81030244047808d060a171425f40119e1e0042010c345044100462ea801100421dac5de84a0804300442ea8777018e02f4045808d07d61b4c01080c90e5208040f381a11652049404040c980220fac3698021094e17543bb80cb018e02345e880c9211e0d14190879d09e22cd2064c01107d61b4c38b82c91662049416c80110ca1008600883eb0da62f4400883eb018e02f42ea82010042129c3bb80cb0116006401581670f3a13c426480c9098219441178b5c81931c5c0648019011e00ac3c58651045e36d41758dd489830cdc00c808f005619441178db50cd2370a010c6d30eee00840168019011a4244846870b060e0c848a1879c87d7129c00885d50eee032c06380bd011600a400c808d031207840fd81670f3a13c42648b4b1a22063c09a8bf882cf00443c287970aa21e3c2c880b480230044065802d076e0044065802d075e3bd424c81670baa0fac1648cff0e21059e00885df0baa00b40148167094e02d429b849908f2171c16283eb818e02f4100808b011a0064014813b0342393416b416787d6175406380bd011600a400c808d0932080409d81a10db6059c36243eb8baa031c05e80b50402022c0468499003200a409d81a10192)) (q (ReplayFast.packedGroup 6 0x1e5c295853915e206d404280b1160a02e457f824d20262822091d13f203a15142e081228d8f0a7c1528afd15f6293c3b343a5874a2be22c6c53915e2008c014816d1a52040c580902b05ba2be2058c53915e2052429c8af100ca02e401880b1081610bc214842308622c2c5838b09161e06f404480e90c6e1a842c683b307720f4c5818b0d0b421b1a2c6c0b1085e2c2c29c8af1081606f42118b0901d202e42148b070112019431b86a11fba1a9c2188b0f018a006c29583ab00fe282458683cd0b42113c266858c816300c405883ae83ab1bdc003823281630ee429c8af1006205b451d8b01145202c405b81bd035e06d45858af515e6047c0908a0d15f20edc0ea853d1a7e10ee21d8b0e83ab23dc57e80b9006205b41db852b0a7a08dc587865b0b4a1a8433d844f0b1a13dc0ea4a0d85522832514ca3b16020ee429c8af10172008c01483db1412055c31d83d715ea2c0c5848b0d1bca00fc074884d145128ee1dc853915e202e401181bb07b628240ab863b07ae2bd45818b09161a213401f80e911ee28a657e85a70e0a1e0a512c0991e8123de29c8af100ca02e40188a25053a0a7c14d8af916022bec0dd808711ee18c40748b0907ae0eba512c53915e2008c014816d0e51285e1e68b0c941b00a4011816d01b214e45788031037a06bc0da8b0b15ea2bcc136811f1419285651b8af8941b04741db48f79f7a3fb411c48f58c7a3ef410787d785ba08ca21dc43b16191e76583852b1ef51afe2058431086610b45828b0b160e12a435f4797804600a40b680db01d203642138b088c9f14bc586453982da3e6208ec53b0a86171a05cc02f050a02e429c8b0f0482193c578811b023a0a3a327c029050a008c0b68539161e00bc05c82410b2603642c8864f160a1e5c0b6848f161613cc2838505146e04123cbc565049a429457a4769961234fc07e867f941a2bd2327c0b90c9e14e4587464f8062285a29cc0b9051a28ea230c241051f14e489d40b995f20a3c57d82951602118417c867f052e2c3c0b680b916160fc62ff88f508ee13d205ccaf9051e2bec14b8b0f0af22c1c14a8b0108c20be457982e90cfe008c3278b090172041c2548b330c861a5c1f983f106b613bc6a6446195f20a54580828f15f600bc230467f95f20a54580828502da19fc19a8297161e10b45838431160a0d6c2198b0b0046193c584828f15f60a5458080b9020e0ba417c8af3166618f47d0879d0f2d19fe14b8597161d193e14b8b0f02da109c3eb44d1836623da015c52f052e415c32d86a10cf61342012c02f02da07742958025047a2be2012c64f005600940b6867f010e022457d8b07053610a4394c89701b22824362c0ff148919fe14b841301d208147b8464f805600940de81af03762c2c57a8b01085e37921c8c2890aca2bd40758431035e019c1ed864f0a560ec41c8814f06aa0d745838b0b160638746a6867d1d022c32327c28901d6081c82b86551ee6193c33f8b0b08222c4404487288cff10c431a86d7075e2c1c58183550ed22c32331c2a11fa1184657d8293810e09e47b5416d8c2205b41498b090cc62c1406a83c9142905b61498b0902da1044585867f144a282233fc293161205b42068b070cc62c141ed863482db05b4308ca090cc62c1406a80c107b60ebc15ec01f00fd05b60b68af5057a021457981c914410af61498b0901d2184415e8af9035628a4818416d85262c240748611057a2be40d5816d038207145048af31602021414a903081d303a407686c48c2314ac3318b050c2228241ed8663160a03541da46118a56198c58281ab01aa297430883b107220d745838b03011219fa52ec2bd15f228a614a8a29160118462958663160a06ac1e98b03007e1e0c04486108cff00fc3c14663857a2be43318af1039e2c0414a82931612070c57a80ed14ba28241e1840f18e214cc58782931612198c57881c315ea03b420781c915e602140d582bd15f2019c0e78b01052a074458584f914ba28241e186330cfe0354069852b0b3e17c426d84a709522c1c3c18b1d007e2c0a52ec66315e23e2c1498b09081e198c57881c915e602140d582bd15f2019c0e18af501da073c58082950c623e84532466385262c2420782bd15f2019c0d58a5d15ea03b42478b0b03a607345808af3052a0b7404286311f423ef40ab8a090cc629961dc83e1161a41645814663857a2be40608d710cc529760e3901885270a4c50483e3169d199e16e8eba8cc73aec57b4293961a0a4c0728af503862bc40e38b0b091e2c1406a80c107ae19d2149ca65057a2be40d58293160a14c41e28663052a199c5804293857a2be453281ab14ba2c1c04483d705262c3c5148b0114de2bc482e80310c3529be14a82dd1e8214ac6c94a65944a2c2c20d8b05082e2992524c579160d28960e881c7144918467bd8b06857b06ac3088af50aca07040e381c514122bcc5858b01052602145878aff049209145868afd15ee039c145803d150a0f3415e4611949206ac0ab829301ca2bc45878aff039e07240e8824504922c045798b0b161a2bdc57e828b010a00f43088a6f150b2c245428b05078a106c3c14a858a822a0e1eb85f494df018c1e68411191518460ab8af115fe091457b803d03922bcc042824915fa073c580828b03a22c2c1498b0f01ca06ac06a80c109ee13e45848a6f056e) (ReplayFast.packedGroup 6 0x15ac22785e509ee12921d2c3a51429153615b8a09007a02c40b684b5160e10ac48f8b0a874b0e4458782b7141205b414b802b206a2bec11c8ad31f06185c1d28b05083a0f621d2c2b71412286c15b8a0900ee00fc28a8b0280570a5c00882b7141205b406b840b074a0f6458286bb085e10a45848b0b160e16841e68745005606e40df820f15e62c0457d82f91b22081c57b43d9878a31c21d2c2b704710e4600882b7141205b405c82a116120364074840b086210b42198b05160e2c2c81180891f4212d401e8af704862be42cb82b7141202c40b68e1b16022574199834715e90ade3c48749161a0f64587801100d60e4458480fd02da0adc21180d915ee0e9458685a3050a293c2b28af50a5e081c82b8f3d1f7a09e43358afb1cb60a9458043d9961a00440358391161203f40b682b70846036452782af0aca2bd415382ad16020ce43a483d8856f0e4458480fd161a00442b28af500d605b4582854d0ace2c3c21380d905560a9c1568af915f62c045698fbd0cd60adc44c4567960a0e445848b0d0b461d241ef85668a9b03f4586801100d605b4298852d15f22c3c1558fd087230e94058816d03ba0a245278b0d0aca2bd40d78391160a103c1e08b3e8723159457a81af161a293c1ed872b15fe16241298b0f07222bda276c3670915118620783bb20a9086657e85a7149e0904108821915ee029c57d43f1879a018c044828d0816284c3c18d4d006e0d7479943978dae285c5818f7b007e2c1c5868a3715fa169c36943199f061a1451e801319910c5621a8a4f0d5d08e650481ff81ca2bd45278afd01d22c240b68aff02470d247db40b98206198a058c0b1160a048c579811f024202e420e841b082a103c5878b0b160e2c242bb85c70bf614143a340b986322be41f88b0b01622c140b680b901d2293c1cb8b0915fa035c282858d05420a6c2768b0f15f614cc11c854d0d1502e60588b050a722bc418c8af907e22c2c0918af3004600a405c81af03762bd458085650a0e1afc5048b0f03fe1014584875315fa36c41a38bcc83ff141c06180d71ff23c94191817903fd02e618c8af9062a2c040588b050f260c6457c812315e602e4017876707e72cec57d431581622c1429c8af106322be416e83f3161e0c543c980b906323d0457c43f387e60c6457c80b1160a02e42998f4101622c1418c8af90a6615fc1f88b0b02462bcc011802902da021c04484b115f62c1c21584b701b243fc2bd854e87e70c6457c83f11616048c57980b1160a05b406b83f3010e022457d8b07054e12dc58784f50af614cc2a784b087e70c6457c853915e2019405c86311f7a0fcc58782a71e1a2bea1f9c0b1160a02e4299823686330fc458583f305462bec04380b9053a2bf4527853915e201941548b01037618dc34b868b1fba41e406b816d08c22bd419c81bb09ea17c40a483188d17048c57980b1160a129c25b8a8b160d11861f982a315f6021c05c829d15fa293c29c8af100ca0aa458081bb0c6e1a5c06b83f11616048c57980b1160a141c35e8f25160e129c54543f382462bcc090811f005e11841f9868b141202c45828a370e4111862308b0e8d1702c43458b048d7f10cc39746bd885620121f9c3f1161614e45788023005205b458484250f2d0e5e011802902da036c07480d9084a2c2218ac0870112292457d416f891e2c12091c0b1160a14e457890190d7e0e5c091853902c244fc0588b0502de105458387170a9505be35e8b0f062a2c042ff80290d7e2bf4363802302da293c1f980d90a722bc40da808500ca02e40838ff71f020cd4174816f094e43fa18ac6bf15fa048c57c853915e20b7418a46bf8d7a2c3c29c8af1004600a40b682a10e520fce35e8b0f0a722bc405883f316090e5e35e8b0f0a722bc40588b05072e0fce219901887e302c45828539091e2bc21cbc0b1160a14e4578816d02c21af45878afd0d8e0e5c0918af905ba2c0480c8029004600c400d85ff066a42241f88302872f2bf418a8b010d7a2c3c29c8af101622c14247839716150c563638a4f0d7a2c3c29c8af1036a02140588b0500ca02e4011802902da1bdc7fb8fdd062a1a3c83c848f15f62c2c35f80d90af22c1c1ad83f3094e43fc27685f10a0e0c6419c8af48def02c4582853915e2008c014816d11ed1b1e52786bd161e048c57c853915e206d40588b050172041c0b680d7055a0a9c5808afb05ba0bac47a831502de106c2538b0b0b3213d235ec12315f214e457881b501622c1405c8533083a1bdc35e8afd149e28a416e86c716011af637b80d701622c140918af90a722bc40da810702da0a6c14f8afb16020bac16e848f0d7a28a4585865501d23e045848dad02dd1bde37b853915e20524514c0b1160a107429c8af1036a02e4042812315f214cc7a046f781622c1429c8af1004600a40b680db01d2036458484252031048e01781230dee293c57e8a0d853a090237bc1230dee14e457881b5010a02c458280b9141a2c3c57f824d161a28242969012941b048c01791188def02c4582802f083a4464587462d8bfe43fa091c12316190c560588b050a722bc404281b5020e02e42478b0b00ca3f7483c8ff71f0237a41758f1103120c5419b862d15e9048e0b080b1160a14e45788023005205b409182ab0dee23de205840f0f2f1da406c46f78a7202c40b081230556))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3fc57e828b16020a34587853915e20034582848f0d7e2c2a006c003050e2bec1468b0f0512197457c4003801e02fc001800d109a34fa006c53915e20adc33f40038a722bc40158b0b02de00ac001800d15f20094007853915e20adc504815715ea03fc57e8aff068a44341228af71a7e036c03182e7201a2c3432e85a70c2100ae001800d15f20094007853915e20adc504815715ea03fc57e8aff018605b41a2832b048a2bdc69f80db00c6141c35c81fd161e16941498afb05ea1c8486b86651609009615b8a090a722bc457f800f018605b40ab8af5068a0cac07f8d3f036a06f45798b0b05ee1ae401280a7161d00960078d3f0a722bc40de8b0b036a2bcc15b8a09072e09b408e400d8a722bc40128af7040e00ac30b8f8304662bfc001800f01b60adc504806302ae051457a86b1068a0032015c02515ee0adc504803d0a722bc400780c502ae2bd469f821901d213bc58140258a722bc400780bf056e2824058815715ea34fc012861704322c0c0158fbd00ea021c0448afb17b62c1a03ac2b71412003c06d8063028e18c2015c00f0a722bc415b8a0902ae2bd469f80250c2e0864581805d1f5a0adc50482191606003c05f80bd01620814003803501d20d74582402580060adc504853915e22bfc0ab8af5068a003c06d80631f0600343588145036a08cc7868af3040a0fca006c087010a1d92001c53915e2003c15b8a0900061b1457e4003801e036c15b8a0900c614e45788b010376000c3188fbd0d62185c062802b1606003457c82dd1e820754012852b00ea03a428a8b04801b14e45788b0103760adc5048063001e036c00186b10c2e00ac581800d006e00f457b8211001e030c05f80bd056e282405882410a5600d4894835d160e2c147988b0c801b14e45788b0103760adc5048063001e036c00186b10c2e02c40b6895d15ea026469f4003960214e4578800f017e02c40438089001a2bec583800315ee084c6438b030056185c7c187d70e462be2015c00f056e2824058816d043234fc0154003855e0adc112825b001e02dc57a8d3f056e28240438afb0006036c1d1852b161a169c1e680770c3a1a942b58f0b0e0902de15b8a090a72288204cc2b71412003c06d8a1700ed009629c8af10ed2003e0ee8b05001e00942178713161500960ee8b05001e14e457881bb160202dc0b681b515e6023403881bd161632ec21d400f83fe2c2405b81dd160a00940078af905120adc5048a4f03b22c0c01f83c90f060264044879c83b3076457d808f016e07745828071004a003c57c8289056e2824527806302da0d74107863101122c1c21480d9054e2c3c11c852b01320ee431a4239801e2be432784b0841f07745828239075e08e40ff8b09016e07745828025001e2be4527843108522c3c58385a501120ecc29582cc83b307fc58480b703ba2c14012800f15f20a2415b8a09149e018c0b68087041e1d9c72286310a56400c3538fbb04322c0c1ae8239181a0ec458780d70b4a0764138858b066e0c3c8138b0084730adc50481ff16123eec10c8b0303ba0f4c5824219807e0f243c741ff83ba2c14211845b03ba0f5c58240b78a722bc420581dd160a0adc50480b71616104458483d702ae19d457a40b794d22c3c29c8af103ba2c1401282b70dae2c0c05b8b0907ae19fc3988d92816f0adc50480b703ba2c14012800f15f210341e48b07062a3dea0eec0b102da086405b814d03fd0516058816d028a077210cc2b714120094527800f15f20a243c983d91619051e058816d028e07720ffc025001e2be414482b71412293c57882190a562c341ec8f3108362c1c585867f03fe2c2428486bd034e0e8210ccaf1004a003c57c8289149e08645878533083a12c40a48f4084332bc40ff8b09004a003c57c8289056e282458684270a6212c47988f23160e2c2c33f85090af22bec5698f830c2e0c6c58183dd08b107fe012800f15f20a2415b8a09149e0f0c207879318e1029e3908b04801f003c1518afb05562c3c0128a4f161a168c39180a715ed003e037816d001e2c247c68b07043207fc5824219801e2c24037816d084608620ffc00f161201bc0b681ff1616109410cc74b01b107fe0078b0900de2c3401282b7141205b400880d9084e2c3c296828d0e263cc2007c06f004a0abc0b68b0d0022036410c82b714122c340128a4f016205b40078b050a8210bc2148b0f16162c1c11e814d03fe0fc2007c025001e164c58741ff837a2bc2091c03f07921b4a012c02515f903a61e1878e804b0094586402b92ba2bd2012ca15004a00440b6852f0a622c3c58282a12075009615b8a09004a01b4037807115e207fc57c8b05078a00ac38082dd16022bfc1278af7007a01dc30b831901d22c3a015caff004a00ac038806f0a922c140368af101d3282c80c402b856e28240378af900e22c140ff80b102da2c0414a83d9081e257457f8b0902462bd2012c391161e004415b8a0902da0e940128af90a920a5c015903501b22bec11c829f010e2b4c5808fbd01d214e457881bb05ba29a451240e9856e28241e58b030dae29a470d8b0a804b0e941c88b0f00220adc504816d20560094582824315ee07fc2a6402588160a7400880b102da1aec1d683ab161203a401b80251e6503a615b8a09053a00440b686bb16120f342d080e90f1e187430f86a50d42) (ReplayFast.packedGroup 6 0x1b02202c0170809036600b80d888a7005c2294035802e00d24aec0171e111cde67f873712d924b680388ae8ec71d8c1b948a382523cea059c0b309791d6600b80d5169e1d7a39fcf0f12f51cee785887a8e6f20f41158c5711451cb6115853e8e4f1b944c04725805e436238cc5170b2215f2386cee11db612a469e40af815e0594029848a8bfb17f4887470992e6229c803883e8dfb137c2e085bb097215dc1b946f38e7a15d439a46ef84561f6a36cc3fb0b8d1a26168813487f7005c344437389be18020c1d06d0b7a1b6425c40bf8b221d02038d131035101860e0819903f1009e17c81828047040c81540178046018417280270046125c496801680db15745be40238e76008c1b986f280473c2c39d8709058e0dcc8578758802f1cb403080bf00e201b401180170276009c68a812d03ea0e84067406b821a01aa066c4a707f501ae253816a80c301842f282e700d5018637e8fbf019a1cb403090b70ddd1bf6035892d05cd1bee7688e0d0a623b0a280c5710c0d01be283872480d701c4036806b0046005c037847b0276291c37e8507025a033e5dd8c37091e30f2037cf0f019e01bc3ac8373892a009a067c06f0e75033624b802680df1c6406780cd017e01bc036806b17a60ccc393849b0df61404386820103ce15ec1b982dd18f51c9e06780cd17a60ccc38c8bd300e201bc03086ef0e7e0c4439385ef0bbe2d6439b472780de01b45df47198e323c3c393892d8936009a3cec5c50f3a247e13a830280b7016c85e463f88de18fa47fc5c705f6087a2b3c321211e159a22cd14908b10c161828aed19c63bb2182ce95060a2b7a47ec1091f363b1a47bc12120e923d61ff865291333aac74d884d891e333a402c9250abe23f23ffc08d1e551fc66cd815318bd1f5e3eb8b8b01de2dd23ebc0e101c6395a13cc27916a90cd630083348fa70d741ea80c5075d0dfe201804507760d5c2308be106fd1f0607787c086d712cc215836a8f8303b46b042a3854636523dccf0909151eae23489388f3b11dc23a8034889f104c2d2844e8f37030406184df0656181a3cbc797035a06d463b47979a02319a3c9c50508ad18e631c8ab28f1703bc1e3878a8dbf023c36f478f810a403a3c4c2070ed91c4e0e582f709e11c0638987010f811da626a89e88ecf0c8417e476580d601345d6474987ee1d221cfc0e1073d15ce2e08573097d182e30580028ea72814503855113fd1d2e43a88770aa221c23a4c4dd09791d1e3018b6f0c0918c604382870c611d162df85c30a8d1cc606280d503f11cbe2de86008e57130447f46cf8d9e2d340c58b3c87d300641f4472983ce33f2391c12d02521fca390c1251e751c5e01481348e271eac380c7010e261f4a08ec21b05a60472389c3130f591c3e1dc80768e1704a43f84705999e32442908cc48e030c3c18487b88def2fec3b88c88852b0a546b285a31b390a562d385a11ad10a4614a82911bdd1bc6385870e8ddb046c7e646d38ba6176c47546c7888e110c4c646118a2e1842362c2950fad0c161e08304836f104c3cd4169836e05a235fc415141d1a2e1eb868a8d7b10bc7fc46bb82060092359c03916591a5e0c586ec805b00b434b429d87c613220e4c1990539061e0e481868d5f157c4ee46a781c2329234bc019214105f6274817c89db0d74276468b884641ea33fc70304bd19d602c8f568cc70a243b6464f8842116a15cc0e105720272179c1bf0be60bca324c5bb0b860a4a28cc13302621462321c3091c9116a62c085a88c6f0b040f883528c1b0c4c7eb43738c922aca093c20700ce010c041865506e6188c306812720d118462c884070af90fce1f986f1162d16be07f82008b1b0b2c1b4458b82920b8a2c4c1e1052f052414b422384ea088a214c05b091210a22bdcd531942055c548456b8552090222cc4590c09159e190845920d9159622285ae8ac30c4c415455b881e112a2a6c04506fa1ffc04f453f8b6e149229ccc091aa2054c64c428f8a7e0a3c10d82d28a13157c2ae898689eb06942ff81d3055a10cc277c4f502f60cd2270c129025a1f12258c5e109c6166c3004459869a0d2c5b78602887705fc0c281cd097110a67d2838c87e7024c3788c8d04fe32ba1f8c09304f62daa1ecc369075d0ec61548df483ab075413f827b1a92368c19c888e874b04a4359439781e602b21c8c5e10c090db65d4860486330c24189892c862b0a5450e42eb882e34b2166c1a500a6068a15bc05900aa069a0c0c11303010a8e5a684011b090a7608981c103010a5e094815a85270da41d9427192ca25bc4c8400d801a3b2411c85610ab627d211ccec9047227ea136c4e1224908e67648a0081bf011406f818d1a1e05aa119ce871c820bac699420f8062007c09a41ff825a04a43f741dd90ee21ac222885083b302442158da683ab075413d827d1b7a100c6e041d583aa09fc71884031c6907566d784031b6500ae0158b7f16be09e45b9416f8252204a0b6cccb1876055455d4147899a273a0a2c9d1099a278a074c1c11b9902de2a885a881630f7424540a787520db204cc411037e1ac2044c2ad1ba501d6026909a8013104407183ff095205ac3218f850d2e189c1f68009013d00ae0158e3704fa3712015c27f04f636da012c2a10585003e0769096801b25dc6af8ec51305000e29c8af1056e28245228003001e)) (q (ReplayFast.packedGroup 6 0x23ba43ec87d061e223a580c0fd0cfd2bfe5668d7b02ae335a57ec17b08ea0fe425f4afb81ae3f1a57ccbcd1ff12bde297852d1c0d2bd648b89590612236a506c0c3018a167a3a9c261141a09720a3c1470ea527f60a488e693f3034c06082c2828f27f42ab855d13f105160a3814495e713042a4451d8a3a15f24efc3e104bd23ee84e84ba8ed30dec4e341478ed2051c2a884cd11f5051e0a384c513bd1da657985510ed12bce0a389ec95e3109c71e4ae799c20eec67446398c72330a424c37706f22122570c4a915cd1bde37b815916d11b6e5708a548dab1b5436d8c4695cb36147398ad6948b074c52247718ee22952570ccf707923382556c63515592b1e50e878301ba2e2a562c63520ba15f255acab50a5e14c474e4ab59bf614b47024aad9b2615f2320c0c301a607ea182c64106092aa6122905e9533276426a89fe92eb25d454c4127840e049c5f14aa7891e3a7254ccabf1d4e0f0c74d414595320512552c14f1b264032551c14911b92a7e7cd81090c092a764f981e110292a6e0a488d8828b27c426a8144953313140a24a9781ae3eca22ec10108b92a5674e8e050a623aba549cf371c8d289e4ba8a26951f334466585a5196d2a3615586028f57260c2e3446588ca1eaa3a0c4df0e812a2e0f088349513077c3e74a4f98e6291a4cbc61b148d1f7e223899682e3186c7cc811b02e11f3e3e781e710011f2e3e581df1f962542040c0810fbd14262f2850884d30c84134444f81de113a369c5cd0da5284e0768a12930716fc4c140278396009a4bec19312f9075618381d4862b00f418a4a3b80ce3f8a399c0630e650e6e021839a898f081c2634a29878a2d4a1f8c2af07e122160758884801f06cc007400983720022509c1b316c11ff68478a128f971f2c0f387fc944f3a4474d83bb1d4d260e2e289830bcd28961598fee923707d489c8113034923de2e3911711ed154e49085531235285e26186f89083030442049fd93fa154c5014a0f82922fd24eecf991f36070c1a64887858e221a388c2e704bd1c1e3838710926f0b9c33f414789aa051a482c937061224123efc98721e90bce20f82f28fbb1f742ab87de93b722ac2ab88ac9307137c4c14985a1fe14324c1c7130c0919063208d19159e0f1c56d4975a23a2aec1e28e9691f713144ed48ed81a641ba457c05500b206a2453c0c301ae1172451ce3d1e961172446c1df0f9921ee26289ec9087006c05547698ed22732420c1eb02ea1b2a3dec0c121551ebe02b81a88f431fac1f2473f89e6073425f472b9996055c55d405d80ba428a384c42307b11bbe88890d28b9713741fb84b88b3b16742cd80d88b2b04c401a4099851602622c9d0071085005e166801680df01bc3a1456789aa3d52284c5670b9614222b3cfdf032622c42f48509832625f428489848983164c2ca80d88633130444684c1063223b2260c72b06121304458421fa00e21020a8c51102a1064e0c98b2b0e121cfc10f85670f7a3f2437787a08acf177417285668e6f111466541938e6e1c2410f87af114e0784094819302c2228c43d90431e7d1cde39b84970e7f260c39f88fb16ce2cac45748fb843e289a0a5c0c30295213684a8606905b125c0fe43fb909a3aaa10fc709043e0c848478a250e12087c190908f0e6e23ec4168d030352069409881330912121c0b983fb12ea16fc17e84a50ae243ec51449758642423c83686030b8e16442b7814f13b923ee190908f105a340c07a87870d96043c09981730916285c2de88a18b2e180a416c1f509491d6658d8c9104fa32c210fc7091ec6087a39dc3470e8d0ff639d875907fe0ff45c247599d16100c5c4473b97163a7c2008e8c8b630a1c6f7426984d2283a165d12b065a1394302407180e2069a10fc4a50e121cdc10f85bd0bc20b2c092800d105a16c45278f3b0e7517fe19681a4859707d489c848b2236043c78c9145018603040628a3a843f1d6409881331142121c59783fb228e087c2e382cb0bfd228626f83730ade29ea2ffcb2f07f607d445084e309ca350467685ff034a1e1c7ec48a183ea3c643028fb922560692416cf3b11f51d6659791470eb2138c26f882c8eb318043ac85970ebd20b62728a3a8e131c244958727905a401c44647098e4e1c244ba8b9312591c263938a890e12438c41d900711412a26393892d172625ca393c727125b260c39f8b67125a21124c1cf0f13052a161b1838a8e4f125c39b45b18b621c9c4c14a6f84ba0964534c0fb00fd2996639905a94bb0b2c1ec4a5b84b2225c12e4a3b966228ec36091350345293e1158844949335d455f8157199d1d7e3af86c1208a0362522c0c7147b034c3ac4a3b8916141c0d481a300ae457c1964a2585ca289251bc32120ee41b2514d08f0f3b0b0450b418389be060a14bc1df052d005e00b879c8f73005c3dc46df802e1b7a3ffc0170ffd116600b84588acf005c2b34675802e19d23a3c0170e8d289600b8bb28a33005c28c41d9802e07623afc0170ebd288600b8f8c9437005c64340b9802e02e2044c0170111285e00b904a942b005c52d4a13802e427a507c0172291282e00b914e9413005c8a84a05802e2ec2500c01716dd27d600b912c93bb005c88549cf802e448a4c3c0172111260600b901092ef005c74c46dd802e1b724b7c0171b61259600b8de48cc3005c33046c1802e) (ReplayFast.packedGroup 6 0x2ec60608b82889f020c0348b911bfe10445d980db051a113c34c86b10f1e2ea60de8bb096f3169c701477781ea03c412f40279c021ddc0138dfd16f22d9407a8ba896f338043bb80271bfa2de454880fb175337cc1468287175238125bccb911bfe10445bc8df301fe354c3bf815918212de65d980770d3a1f4e7dd86b28eff01cc060877e804f2e446ff841101822eec34e869b1f761a3c31180271be603d407f80fb16ca354c1ff867716f11dfe7bb857a804f2ecc5c88dff05160a1c6fb8def17922d940138df90d661f4c54840278efe379c25384a90312009c68f4bc981e203cc5488d5302b215ec7fe8c1097772ecc5c88dff01b611241ff8b6501ea0fbc6f94777972237fc70084111766002c5b280f101ea03cc6f983ef1522018c5c88dff0822036c34c878f0af61a366398d1e80ef2ecc5c883ef1bfd002e5c88dff1c0210445d980db018a020c0058ca100ca06f43588bba80172e446ff8e0108222ecc06d80c5018602f40058d5301f21dac5488df3007201dc30f86a107df1ddc701407d952200e45c88dff08222ecc5e4400b81062e446ff8e0108222f54346800f001601f46fe83ff07dd01f60318a9100fa18d25eacbb3172237fc06d80c517771a64224840317752f2e0328ca0977b30445d68dfc97672e446ff80c51766380c1e38bbb8c7637e25d9cb911bfe37ec1e08e029763347c6398ca0975b06240c68d1f022635da5d4c5791bdd2e4607e810304bd2e262bd8159200230425bccb790af52e1633b8c109707354c5488b7f8af62df60ac8b799eee30425b9c5dd201a37d4301420196be08025b7c5df094527de78981968b5b098c80f44ff860e181430184c30afe13fc19c85ac91c7130c7a8487590ea238c80389f696d3131427e81d721c92c1e24b8386954f3ab45538cd095eb3c3c38547d5825a04a43ea47c9896e1f2220ec18f02160214034841d051a18cc7c280cd02d510061ac840105d643ac04f4ae7891244ba1cdc28904fe020c034840f1ed6110c1cd46db8db62bd45738cf695eb0ef41e08cdc8db733a467283c719b1182e0a483b90c160af488483b30bea00c430d86da8c1733a432c86571f163634628815915bd0e36242838c812b02543058af4889b0074226437186e213d255ec5a1089525e678788e69233129c27548ad817224622c9c9790b2622b255cc22b103101c62de8497179a2ae423885c50b82121424c905f07b2151415585bd092e2f342e283d903fa11cc23781a700e20704504901b060a064c2b883329573125c063c0c7017a0802544c019160d15862b08826832b240c3df8195105522360d481a50226411a3e6c7cd111a07844a947cf8f9e07845448954839f177408481cf1d8d146628c848a94bf2ae455e84a914bd2d665ac83bd079629e2109c213045d297652e83ae946712240d441cf839e28ca318c0e10c6128a607382891451156e1dd855a96c30bdc6764b5f838a071c7634b5d979a28347bf859e8b4b0f6438485a496b335f41e28a7696af2f347234b55853e3d325a9cbf714fa055464242bd876a0ecc06282bc92cf2e1c50c83bf170918060a78d930c01210e4218dc89003109c80647b987c21ee23f1c02f003608ba20dcdfb083638022c0c1ff0e4616041d245a5885e143214ac2951b3636842d28d668fb31f643f188008fe31fc467b47df8fbe11144b34b4b829e3dec1d983670971124e26284928c17000c305827f183913b610784ec96873ddc53248fb82521ea202dc13300b6122a1d3c3f5074e1ff21fac133070a122a1d3c3f507060e9a0e8cc7303a223ea59fc38706092cf64d5837b139523ee23788fa80b301641174b3b8982151a59ccff50d652cde7bc834c966b3d948314b33875e42142178f18960b07645824b31885e10c430346ef83a6072c3774b2d9e7642a4178401782f6005c2f547fd8ffa27d2594c2ff05a2434a51ec1cd147917fe48d85ff06592c3676085331c151ff613a87fc955b0c1c0b148ab80b2408409a48878592221a417cb71105d088e16782228f5711bc37e87aa843f087c45549858a2208ac29245358a2214d22b9c573222d147e2f08b0c8447147c11141d5855e0752179c29905e5134607684d0911b0cdc44640df835a037a1cbc1f70741059659785cb155902b60b28ed5072e383c0568c151309210e54383bf1b9517fe42185fe923707d436545ff83ea246c2ff41d183a23aca58dcb4f02fd2c6618c839d0e0d2c5e577815719f52c4e06090c4961f0c141f281928e4b1c9410d4b0d8a2e171c05f836b0e312c2e21384250c0d184615b90748a9f16642cb80d880ab01543c3442b864645521d5c5910a2e0eac21586110a9d2c262ed85d711c526ee4dd837b13312c1e05e807e92eb25d40c947df88861f7a3b4c769134d2c1621686008fc7111c22187e2946704241b64a2b946628ac0014a8d9a3a36ea538c2410ad62a32068c0d117d629c40aa8c7895eb182c5ff4919886614323d1c1e70f450ec62f085910a2e151c2c885e1017e0ec430145539232154a280c50105f91e8e0ef87a28dff09145cc468795ea1a1c37f4b03a1d2251241bc09b106d2ab613680d891df16f4245433385fa0ccc17e81cb0605223e1d186498c922ab23b8c1031cd642b416143f3877e33a204ac3f302aa025237bc6f70ee228e243ec01d0ea50c4e43e83130622))) (q (q (ReplayFast.packedGroup 6 0x10c01c800f1b4a2a441288df30562028a005c041182200146a9800b018206240c6802680ef2e446ff840300ee37e2020cb911bfe01ac70080051aa613e42088bb301b601040c880fb1bf201dc7f4809e80ef002c5c88dff018a0ffc58e8dfc800b01dc60880f9152200140aa8115194101de005806b1c02072468f81b9000a01dc10a80c1018603143308b65010603e4548803901fe37cc5c88dff00d638042088bb3158e0a2c1438df71bde0bd413b40778182030c062866116ca020c07c8a91007203fc6f98b911bfe01ac7008411176636943598ac704fe186414682870c4638146f788f50af237f2005c06b000a171425384bb0182002c5b280f101e62e0a005c0050016062408f80c102fe0bec6f780870e2637dc148806b1c0206fc03b8a9101f2354c0c8807d182101de5c88dff00d638042088bb300722872005cb911bfe01ac70080051766036c03b8b650106002c6a980f901fe2a446f980630072041408a8ca10302089c68f8119024602746fb80990c4106063e9863c824703e454880050e2606640aa8c10822b046c269410580d638040dc8ba8801701dc5b28b911bfe01ac7008411000a2ecc06d84f9001637dc3768ca101f604146fc40fb88063fa46f3400b80d638045c88dff03ae01dc5b280050182002c50983391be603ec2bd811b0299002e0358e0103662e446ff84f9010610445d980db0c8a193410186a109b611242f983ff1c0a37f42bc829100161ac40348dfa80ef2e446ff806b1c02104400280db01e203d40798a911be6354c03180770dda37dc19c828b142619143c7868c80ef03cc078857a80d7045409180771aa6001406080f116ca01ac0c681911a3e3044278807d809a1a22035c07d1bf22e446ff80f116ca100c07d8df30246001403b8d5303022ecc6f386210c5641ac35081b71c0a07a437687130c5a32840358d1e83d303ec6f98123000a01dc6a985c30b7e03046fb83510672284465081b182921eb2091c077024604540c3c0f1034905ae1ed8dfa824704540c4807d1bf2001403b8d530302170c2df8bb3172237fc06d80c101f603c46f98b65008a100c6f381190c4e18a4315864b0cda1a840db8e0506e237dc19c828b03d20aec21f8a1117961eea03ec00500ee354c0c08bb3172237fc06d816b152203ec07880511be62d9404186d707c237ec034840f030e06c403e8c110342010408c809d0c42048c3588df7051a13d470241b180ee354c0b58a9100a203c45b2818707c203ec0028bb303621bb40828ca0836337cc6a98df706a21f0a0c3c189031a064468f8c11091204f20c0c1b1035e37dc3768ca082d701cc08acbb100ef00142e185bf018a030407c8a9100ee37e45088ca102aa3fe42838c1109122f4c25040778182030c062866116ca03e454880bd12de37cc00285c30b7e17145088ca102aa141c6088f39022a01dc13f827b1b4a37bc10a86750cbe2bf413b4077972237fc2018076823300142e185bf0b8a030c13d88ff1bdd0416002810501f204646a94105800a2a440aa81048233054c082cc1100fb045457340278302347a002c027172237fc06d81051bf601a4207818716ca01f407d80f91be6354c0028df90806011408c8df71c06169c2ad869d0d363e84347862308c209ac55a84a70c59046607c8d5301f637cc0418bb3172237fc06d828b03622de45d3400580fa03e46a980fb1be6061c5b28083172237fc0828dfb081e01a401380db018a01441f0800507fe37f41af897f0f920e242538d1f091206b46088697083a3e1470286330af216c2002c07d07c2061c5b281051bf6009c5d9819301f2354c5c88dff081e2ecc06d80c10f7a43fc27b84a708921a6c7c0868f0c4609ac35f8677000a37f460884b7175a400468f879702d501f60c38b65172237fc0828dfb081e009c06280c3017a2a4408c8d5312de37cc03e818715222d945d987d3004e061c5b28b911bfe100c6fc80bd018a030c08c8d5312de37cc5d9869d05d611144ef859285d72e446ff81051bf6103c5d983ee8233075c08c426b81b6030433b809f0d7e2ef20c3c02701e203cc08c4123860e0ce444283510e3504666a98b8915210416082877716c9041606280271c061b5c6fc8bb3172237fc06d8403020a37cc07f80fb152204640c38e05024643542fd8f1a830f104c55e41239bf22e446ff8403004e2ecc06d853d06d637f4206844909ee16443de41199aa61a6c311877f1709041601386d71bf22e446ff8403012603147018bb3055e169c2c983db1522041403e85071e4a048c2098dfd1c0a3dec259853c80fb2ecc5c88dff01b6380c35985a719e1009e0138b911bfe380427c8d5301f203fc12f407797662ce432940279c02009c6fd877716ca01dc6a980f9023201f46fe411981f22a4401c844f172237fc2088bb3185603fc6f980f91522020c0348b911bfe10445d980db0182100c2bc8df91bde0a1c08c8fa920063fdc58881b9194231bc68f411984f60a1c034826b19a608146d28a1b0fa618c40dc81bd1a3e04646504077810601a45c88dff176601dc2688b7d152203ec5bc8df280ef113c5c88dff08222df454880fb1be60a2c1438df71bde01dc34d868f0af237f41ad83ff05d60fb42478d1f094e328417c818696fb01cc0eb80c116fd113e702844f1be603fc6a980fb152203042478b7d1941) (ReplayFast.packedGroup 6 0x4f40f0849902e23d243db417182e23c745b4417f97a212541908d0305821b2c0b98a370f3a16f42dd83a682e312647a480dc827b126424a886b027a23620b5c803165623620b2c12913ed057e3fc8b2b119d037606e8826827b125424c900713cd04ae1b19040824711bc25d8c15206e3f0208cc55f0a69045608a8417083e3ba208acee508323bca085c7d5073a0e92082c2d914f103ee1ce860a81e30c7c1a740e9905621e4187883881bf2edc46e40dd84562372051c1f703de10ac25880d88143195c865848a813b195c8658170813322e422288e88117307c8ab81a0810f06941668fb8810b074c2774083866a17fc03ec5bd02c901de7e1888c80eb307c446406b8aaa157c470405380a6044c0ce813480d300cc00f822e80c31d44560404b90ae22f480389b8801731cc084800a80831b0401dc4df06e60ab430240138026000201cce251dfa14cc77640279c4e14c4777401397722a52007c73f09d5002e86584ba801309fc14685a3057100160268134800300246ff80051aa60004285800b03f60e840e18e011942003c1eb848f1bf5003e0028d53000200246ff850b001643340fd400b831200146a980091bfe142c0058b65004e2a4400981991a3e365c6fc800f07720f5c3598e0304be37ec30b83570d0a33245788e04801f002c5b28027152200e406e80091bfe0004790845f1c0210840074013800a354c01380131521009e0048dff000a354c1ef83e3053a142c252850b093e23bc2f7400b808200246ff84570016009c02a825c804f00246ff80051aa6009c0cf8c1100162a443458dfb07ba37e41ab8e030772055465081090836066c68f8061038600ec042810b011637cc07387330f0610dc1428a09156901060028d530012142c6ff4027801237fc0028d530002009c28581fa804f002c54880051aa6070c65081550081002e004904d1bfd00260058009000a354c0138fcf00d22a42013c0271bf600140258d5280d33d9c4cf8c11003605540a68ca08097070c65081c70ee9002e00480051aa6067c608804b001501860dc81091c01012e004804b000a1e1c6a9819b033e184412c40278012009c1ed8c1e804f00240028d53004e01067b38c10804f00146a9800b80162a42009cc110017055432c8ca08013002c6fc800901aa18ec0028d530012071c7008dfb0082123c6504009801637e40098041194201945b280e3000a354c0008027152205546088d391bee01a40fc85af00c206242838d1f1c0204340044069800200146a9800b1bf2004c0208ca1004e2a440aa8c111a7212240348bdd027101a600980051aa601046508001001637e40138a9102aa304469c8df7037601945b280e303f606240cc8d1f021a01a47008009882200245bb8dfd0aea37ba034c0e30106000436b8dfb081e2ddc6f7829b0dbe07647028dfd05323e8c69a4041800a19646a9402582222b9a009c00b1bf2097c002862f1aa5002e00583c71c05002e5b28403008a004c012800b008202446fe835906fa11ec0148019027601aa020c2af1522018c201804501c600146a98069043230ac30c8fbb09ee188c6f38653031240bc6a281ab1bee220c36882808017004c5488b650d06002a012c013152237cc5b287d308061894348869d0ca606dc13d8e051bde15e43738dfc80272d942018045004a006400d804f009a36946088e030a4201d40208df31cee191c31280130e290106020816a80eb380c2908403008a00146a98001220e01a403a8681025a0e0203ac40301c600146a986250d3a379c2248189031e13dc0748d1e808300146a9839306fe2ad45008e01091e134c6504025800a380c000807f00822d941288da5004a347c039840300ea1a04740835702d501d63128de7031e057a034c413082238145008e00804b380c00880051aa600040e080690816104c3ce80251c0901a60028d530382380c2908403008a038c03480fb1bce13dc312902f0d0206641c0806b825a3042034c0051aa60704000818903f613dc24a8449027a1a74608868102560e02020ce0316ca100c02280e31be609642d380691a3e01ac020844a80d7103c20684111bf637f470083650f9101a62d380110806038c0028d53000201a43c581b708a2112c6fe8e0509ee102c20880891c0237dc0ec8641054e06240b48dee80d3100c02280e300831a6c31180a104f6084c6f740058002001454880411942054c6088075004e013414e8dfb1bf237fc1ab83bb081e03b4701806b1a3e043403e8b65031a100c07d8de700d2037c03b84f90c561a4c6f986a10f1501f60028fc3152101de0208ca102a630440028a91009a00040138df9053a37fc03a8dfb06ae0eec076806b1a3e04340428e0300ca09446d280491d0219f4342860908c2082c10685d7091a16e2035c113026a04ec0c4819d08f62d94034c4030a99010663980051522195c08480010c36006c03f83db1bf601a41f18dff081e03b470183b9006200a401780271bf2347c608810b031606b470084f901f62d940208f9b1bed0106042830719162ddc6f98def05363f3c4fa8276804f0f840288a6f04a2441a007c4011bf9002e30f86b2800b01cc0eb81591822195c2bd4001818200140008b6501e22e0a000c06b1c0200146a98b911bfe13e42088bb301b6020c03b84490d361a6434f86230c96002c509809f0002)) (q (ReplayFast.packedGroup 6 0x5742a88aa282bb0494094812d01623c3c4fe8145801a06fc0e48875028a17640e184950f2a0ee44f781cf1e9227840c08925058e3f2427e8503099e132c0ae8d17062a0b8a0e7cc151e9227820e1c8750aa2070c4f390e11339051646e88750aa2239a09ec9e1098a3c0c7a884ab092502c609681bf025204940a981591e1e00340eb8495039202c46398f9921960684060810f091502c60eb8875001a04f42378c1501620f4c1f08a5116c6293452380ed081e14b429882e714ae290419b824907463d1c0688a43147e169c7b681db13dd04f600688750022073c09e807b07c20f6c1f187b9028a092c11d824d1c8632dc66587050b4e27ea0a2c4eb028a339c2988ca8839f04f4275814514a50726407880a8387003424a81bf9e1e2f1a0ddc55d10e906e61508b54836307840d841b796be3eda0dac199027106b6653853319c9067e5af901a833b1e8c545879e832b31fc53b815517e106462db8526831f3c3c413418d9e1e1ba20c1c287041234da064c311205a0cf415a80c882e32d640b8418182f642fa0bfc361071904fe00282ca8237046c30d412f836a089a091c5cd161104760e58b608203150c08e40cf9152033c080850912f625f424b84cd12e5033e0678117858e345a067c96d020214244bd80cf12560b1c1838bb50fb6045c0918972822f13344be410182022cac3ed4101820225cc067892b0a1225ec08b830702470b945ee41179eaa25f2080c4f70b261f7c27d40cf91520b1c4be83111a2e22a2064c2c71f5e28bc62b8f45083e06cc52c40b391aa27b418889528107115c67b407d82aa33da01dc50b16ad008e85b804a801700ec889800b093201aa005c03b11f2243c011807d0015008e77a8023001501f6488849911f21554488888101f623e2035d0af009500ee7878914804722040a488f31102008c5fa891680472f4c24c88f900761bfc011403b8abe244a011c00b1dea220401181cf0292326411588288047220448b8687043a052466b81d10ace242a005cf430095001626f80bf0016001424d84df00fa451401d84971682020c37e8b4f22b2036407e819301ee17745088aa50ebe008c3ad806b0ded008e1c3800316b62d64035802303be20dc49940238046201a035c55f0aaa01ac4e0812f101901060119099100d008e2aa85591011002e03e8023007600148a28b4109be0b9c020800b0556128c0598c1501720f7c381404180fa0b9c00291450076137c02080b300170f8c0058a4681670304251864f14f5010603e82e7004600148a28083168202e4020913701b101062cc8023800a451404184df201a0dcc30385bd0972179c0e5802301860c9c22d83e30081008e26f860700fa0dcc2de85e7201a0b9c25c8b41000a451404181cb004600ec2298a5b0ebe128c41781228047008c1548b011441020e26f8421084e1d8a01dc4df000a451408b803b010604e424a8b1b1d65020e01d808308de04e2041c6fd0076260c04185dd0b8d020e04184df007600148a28b4102fa02e42cc8453053a045c57384a3026a048c00e80c88107137c03e803b130600148a2829d201a0dcc30385bd0bce072c09f83270ee224da01dc005228a0a7426f803b0b7a17742f184b904da010603e84df0ade181c3cd832b1cd60aa4388403b89be0dcc8ad84df0c0a01f401d81cb02f60db201dc4df0c0a01f43799071007600148a284df097a288423786ef0c0900165a084df010600140f981990bce12f42de803b160a0102002c4df019e16f425c8f7b010602cc08b800500fa142c1738139092a25d2067c0830f5604e2059c49702710226096885a81072d0426f80830c0a181c2de85e70382153c04184df0c0a16f42f38c7309723dec763807d03e6040407c82e712ea125457a80ce8107020c04480c3020203e4059849709362a9459f81928113071403e8b4109be05fc04482ad085a0604195417f838a020c0bf82a9064e137c806807d05ce0dcc2de85e718e612e47bd82590026226411288751f92154a0bfc4df06e616f42f3807d168205fc06c408380fa2d0407f80831afe07144b2818306e6178c0fc4183838a01f426f842d03031cf40fc408381fe137c30286070b7a0a8425c842d010505fe06b873102f62132059c07d126d020e5a084df0ffe022483985e680fb2d0426f808300fa07bc50581f701b21664303407d89be02fc8a280b308aa01f40c184df018203f421a800b1ec6128c759813f182a0dbc37b817f1aae06042b1880d13461e3443941818fba2cac4ed417f90ea05fc2ac87e1108a1e344b4417f90ee269c3c688128167020c8a280b3092a116a059cb41010609a426f8a150b7a179c0b08ec700fa060c787870b1e76065203ed14509be02cc7ec86050c0e0a84081807c816706248a2808309be0cdc5a0832504d20c8c3af8455020603f407b8ffd085202cc0bf900d0e822d2c0c0418b829222220c0c575032600340c08ab1144619a455541818302055c1f98ae4830317546c6417f8ade02ce8a2808304d2115426f81031f4e29ec17284a28107137c0c180d7018a03540bf914508422c2c2138083016505fe06a84df030607d41fb80b282e336346c283bf150104f624c813d092a274c0b881e10ff2079c4a681d70932218c0c08fc902fe24320c0c499045627620b8c499027a278424a89d321c2264a09ec13d17ca) (ReplayFast.packedGroup 6 0x1ca407d4137856e08ba091c2cf123d02de86f8162816b33fc05a80050bba17842e48f0f10ea449c4628c69137902d650f85dd016a231445b85dd1fd6237205ac5dd016a012c4cc8feb13cd02d616390b70bba26f44c485dd0bc221d44e189c7088a14443ab85c9016e16142c1877321c21be429286c90aca11b423584cf009208a407582d8814733fc4de404f8e4a29c2010c0211dea00842f085910c060d1405a873b017e10ac20280a31e1e013c0f881370246239c59588128247075c32c8a8f03162a6a027c5e10b22180c19080b5017e11641d584a48043075c02782e51e1e05ac0fa802111ce236487088b68043013c1728f0f10ea00844d389a121ce2142010c04f05ca3c3c0a4887502d607d41a281c9004207ac2a786070cb20d2409184e708ba04f465e8cf9035a168c67b41ad93f6401c43b413d83ba07a480389fa8247013c1728f0f029221d4091816b03ea0d140e4802103d6153c30186070b76196479288ed1e4e2cc414383a3035a07740f4813d13dd07a622290e713cd06b60d68cf882d707240278345004205ac0f7854f0a0e181a0b5c16b009d072602781f103ee05ae1728f0f03ae04dc0b5818b83164384473418b8b1243844094137916e26642c487e6816308ac48e404f9e1e2f4c43a83370162062c5c08e59039207a412f8fc3009e2e3c117821301c208147208137046907a61128211080e1dbc09b88710dca21da0e4ce5904c209646e88fc3080e2e3c1cf8e40831702c45e98f0f05820afc1a3818b1ba2194439d80dd0b7a16fc0e483a304821d9c00e802f050a02ac1198a731055072632c8bbe831702c403482431a0e0d1c15f8f0f17a621d41418e9b0026165c500876b07f502c67878bd310ea003413c8347031601a41218251000214c40e480d503de2c4c1db80b107ca1fac61b41c9858200442a7879d16622ad20c5c27905823c3c5e9874b031602ac7e1887c831700441a382bf05822f4c4ce8f0f10ea062c1d1800104ba14c40e480130c0e2cc44b741c997a600344ce80111e1e153c2bc81eb03de2c4c1fe81c907aa07a20c5c0110e7616ec2df83471e1e08e40eb85f10ece0a1c2cb8a010a9e1dac0f58759039202c40c5809b1eba000c3ff81391d660a82143c60703b215f2142c7ff050a44c213ccf0f17a61d2c5c0832b04c209647e1840716d60a1c13c8b7486572f4c0588f1480fb1dbc02c8002807301f45764027804e00e213dc1f5165e3f6411084e304f508861a7834d04421e720bec17d0df50c965e68e4e86472b7467381571b150c7e0e2910485972b9c4cb4027804e14bc2968e1483673ebc517841f06220b1c19d833d18ae3d1407581b3059505f657b8b0c81f724fc18f893d02fa24a42ac80fb11210c7e18f88910292177c2f7817d0a2e046c49f89291276157c418822b193201a4554417d863e01b624d806d12862244025802302fa18347eb87c511e20c1c0bd90f50bfa0c042e282d104e617ac86987bd03b101b624d806d127d0c7e7878940862f176c0a4875c80db127c1dc806d11e220c47e4822b127501b62f2806c82fb176c0a4893908ca124a036c941125e24a403687c50936012c0f090e080db24a44a0892f0be205f4036849b20ce012a0bec9410bba24bc002817b009605f484190e103ae15cc869428396620eda033c28300cd032614180c8862b0a0c81f42f385060bca175c28311090b8e1418b1485bf0a0c51d42d985063df2165c28314b10aee1418e3285730a0c31942b585061ac2158c2831ed50ab6219887e817302e42a440838be2020a136c1cb039a3b1a0e9cf630521020e156826d01060a84148855f05620ad415083790abe0a442ee83b91f26148c430850f0b222db47c88f4d03a610bc5e98547155e199436b824d15c90ad615083790abe1c7a158d05110a909b604182ad0542157c136893910660de438f42ad8542020c7a189b284db33fc136408385420ab42af80830542429c14840838542125c14885dd153e0ab42af88c902920ee43638082855b125c15082b112961abc15642b193a20a8485d8990855b23340a4829111fa125c4e882a10772115c1388cf685430a440368f0f13c2164c24d85dd1ec227442ee8729129501b6148806d05420a9a036c291055a01b446585e90aae275c5cc8231155a0b7a156cb6710bd0a9e43189d904564092150c2a1054e17747b082ad08ca11fc49c42ad89362e4c02590b711910a9e45282a18932064a148c8d11e1e27941488971093242e2148c29113ca3c2c4684291852226dc85b88d085230a4424b89d507720b944f1844711a205242c487fb013a0a6e22b8cca8523278c24b89d5129e079c4ea90e113290a1e5b583f104fa36e201fc03f062d0a162738bfd0c0d0a0688982d484f7181c05c850c84db26bc78789b51dea26c4873885481e305cc07881a31c120692135c1611ea108ee78c81f5069e040c24a8b0b08b5089e4ff800513cd08660988987123e00d210ac12d0095083619090c8841713241ef848a8413006438b41879f62061c03f4203951a2d4a0fdc035211a04d20fcc2c120c507a604d8b8683b73c3c43b411ba196046c2e340238b12008a033c06716a10746094812d0f61073e27683ae838725943a341bf9f62122a0c0c07f00a2122a0aec5510aaa164a0a2c129101502c6092812d02523c3c43a80b1028a)))) (q (q (q (ReplayFast.packedGroup 6 0x136426b806f12b60c3c2e98781067a0cec2fb80eb051a0ae47c282f1094e1a5c79d40a380de256c4f38ff11fad01be05184f700de089a051c785014611bc08e891d02f6016c83a8afd0431047604089e680df237416381f50be2210485b82d7137a0494237806f182a44e42e582211eca043a081d0b7137902064d082e913f60204051810300d903c60fa80f0820711bc37c84c314f60f9c35a836f0e42122a076c30911b9020648e8bcf10160b2416b812516d10086438802112b603b40368afd13f60acc0bd8d230676075c18382cd010103b6438802112b603b41838d4313f503b6010895b13f6348c0eb80ed09863d440b080f1a1ee068a076c6050b7e1402010c9fb01da008403640ed934217c43798a17044d008619080210b7e0bfc0b088e30a0100860108d0306421e1445080f10f39021e47490b71391013e7478e8b095234aa002c49b019e021c0818005060a126c027800501da053c2718ae90c6a01a4102871881db013c0028103010e126c0678305029e2f4c1248b98800b013c27184e509362a2400281b9112d0016002849b17a6013c0a7824d1731001624d8bd304a6307c0818087019e125c0bf800501da21240d78e7b1bda2eac08e8647049a081c712411d8936033c24b811c835f125c24d80cf1092206c08ec375027903b6002849b019e021c0818c1f17a6094c0bf84971dbe3b4c11a839d0c1e21ba002c497000a01b424d80cf010e040c60f8bd304a605fc234804f0a0e047426181e3042203b440d83c1172e0ffc25640ed97a6094c60f80cf173e377476b80ed17a6093447e8e110db606bc1cd41e3878e21241dd8ba31bc639bc2018647040e093470c417f82fe078c1e383bb1746378c13f8e6e83c7084411983c1173e09fc6ee417f82fe078c1de8e651bb609fc5cd41e39cf637b413f8baa82ff2e84736827f1bc1047608e8d891b360ef46c0411d823a36141e08d7c823b0f1c1dd8d8c8207126c583404f8bba1814043849b092e0014081850d1a8a18bc08e8b6d009d047602e825b02fe085a081d00d010e125c08e850d03e6440c081411d8bba126c08e8b6d0c0104765e985dd0c0a021c58789a50a19040e5af854e81a310c452e4087800a034424b8fa51e5204e4282900d0bba18142858087023a090a068c0d10a16078c0d440d18bba1414302900d0206142c24b80051f36097411c80d104be3d84130826904e2230c14b87ee84e33ed40364269913642dc49f426185663d6c07d425f83fe0acc7b084e08473125c11c849704ba177428286051f36142c24d80cf0dee08d62af823484bb17742828605201a109c8ac849b092e001454480fd00fe036400e801b003e0ca423c82d3048715b42e34239827a42dc411423590b242dc4124103884e040c13486ba8467376413f8b96845f29842548ad0808301040674229860a033a10fd0b70f69084673483c11cc108162ee81ef07b20bd412d865d1e9907be2ee8a5c83d3126c067801f15d20c120f1c49b0a0a03dc400845a83a7001403641c985e2002a0afc5db0b15055e08b88fb0252401c3db4117822e0b6a08cccd51af2055c5654117976e0372050c423039d020e819821680db057c08b894b0392057c08b894701060a44449806d019e157c08c89490bbe028428b81d30292125c4a284eb099a046c67d40a182be045c03680cf0abe072404181e301f6045c0af889302920a440e480a1092e251427584cd19f5078e08b815f025a38a441941d380da0e1a08cc1c901060a440368119019d057e0e48f6302be01b40e9809d03c6033c0f488c9029207bc22189d083df074c0e4806d05ca0a6a0f4c29103a613ac0f1806d019e072422084cd05ca115c75241d382be072417281e30c6e246c0fa81d30be22cbc0368a3d166e05dc5ee8673013a125c03a80cf148e0b2c7d290d11a4e1b8c599896706ea38e4421827d10a9078e0e4815f03c607d445a82c70bb60524170830721b9079651380ce83c701b40e4815f013a22d44c68457029209c41728cca80db072424d81c90932078c0e4806d09320ee415081e519fe26b20f2c5f109d607940e4406d822e072467f849900d9045e08b81e91faa07ba08bc8cb03d2079c08b822b18ae348c46641f78ab2033a0f4c1e9040a07dc4e641e983c607a4102c20503ee072408b822b0936033c2da8c571175081608b822b18ae232208bc211040a07bc2f8833711922c0c08b421399fe012a108d0c303dd081640f81f7216e21520f7c1c90522020c46581ef03920a4404182a103ee273485d898e83ef125c0e441ef83920a4404181e9a16e26ba0e4cf0f054d06ee22180ce82bf3c3c0af81c90375078e67f88ba837707a459581e9119206ec44988cd03c6207a0f4c7b303761f1c3fb816b0fee06ec3e387f50542111c5a341bb9e1e057c0dd81c9892e33fc3f48b2b117506ee0e981bb099a17c427581c902521ecc0f2c14905ca277466641c99ebe2edc3d941bb8fea2cac46440ef81de079428141ad87721c720c9c5510375062e7878874819f033c0c9818b108e401c458418b8b26062c0c981ad02d6206455c8d431e020b5418385ad063106b6393818b925a3bd4067821f019e24b42c9819321ce211c41d8f9306f620f424b883f1dfe41920b5d0fd019104f609e8005135e11a478789bd117e0b1c18b413d80963c3c4de80b51ec2) (ReplayFast.packedGroup 6 0x405c8aa100c22a1c50c827d0d6d02e61de80ad9a4235ba055ca2d077a30da042c49b092e3bd4172800d0272011e61f8047186a442461b839f078228b461d80fd07d5011e1ce839b187617d461b400d808e003457a80051dea0e9417280850b0207fc0fb80ab060e0d2c15785aa8157011c0068af51dea0e9400287230b0237c2042c047001a126c57a4047824a44e40fa80470a1a144c7e181a3001a31cc04281cb148e07d42868b2f06860b94251826f08a5021609291391f8607d40d18c73008e1434289911b17ba0b9437b8017010a02ac0a98a770a4229b2055ca3f0a42292a042c12502b205540ca852118e9011e09281f5034644e400681cd008e2f741a7822105ca095407a8425085e02e42514047824a07d40d1804722721414056800d0986058425180851ea2074a042cfc3024a068c055831d010a031421780b9821e0f92055cfc31eca3f4c05582a9115e096a056c1f5034631cc89c83431f86291a023d13905ca126c31b8505183e02ac08781e8801b011c1f9850d024a125400680b9092e052c5a780f7027e02b414383df01fa122c510810307f62e32143c1251f32291a09fc125092a003405c83f0808f049424a800d01720e5c02340f782520a1a05cd13903ea307c52781a2801b0fcc24a80470a1a00345a78f98801b011c2868497024a125405c848b0b7a17042e281030e1204fc006816f07de0fec191824d0a96392c0c5400d8916171428685bd0e12170424b9139183e03dc22d84270dee1514006413f88e616f409283f120da04fc0d140b9808e143424b812507be02e437b43fb89aa0fba191c32307f6294c0a98a7e87f704941de815903290fe65778ae114d5011e0848046852b0a546c48d9b073e29f214ac29507560f04540429594f20e846c64047824a141424a8047091616f42e285a5052a080c1fc8195074e0eec53c43f982b2054c52583bb14990a5624a8125008e122c2e285bd0b4a125c2828c1f227205bc14a801702a60e046708cf7077633a214ac0170702366c6c283bb1b19011e09284970a0a130c24a8b7b07f21a8c60f807914d244e40b783f107de1b4c0238fe10529011e0a9804716462c7c1e08b2487f3049424a8b7b0a0a041610186f707420f0408243f78a8a062a1f9c495092e07d40b78305002e0e0439643f1892e005c24b812902ca0b1c0b78d17060e0c14873816303150fbe094817e87db332c0a98d7287ab3a942548d2e87a32b2c1cf8ebe879f0f741c280b8879b1f2c1c087ce870b125c22b40b9879a0f3c1c28b4f002e0f441c080b9046225e40afc2c702bd02e600880b900b90f3e00b83cf07ba0e021e7c3d5092a0f3a1eac01116e2257400b830917490f3e1ee84a4862f0c5c13043cd879a0f7422b43cd87ba125c00643cb87563a9a1e4c4a316de17ba1e3c1c718850f162128c428787135426282328773040c07542b987720ae2067c3cf019d0eee1dd80ce87830f0406743bf887a033a1dec3bf019d0eae1e180ce874f0f2406743a1879a033a1cfc3c5019d0e761e380ce87370ef406743998796033a1c6c447019d0e261ce80ce8703157c067437f894e11e2196c4a706590616253818480db12ec036437d897a01b21bcc4bf00d905d60ba806c86ef0fe4036437589ba01b21b9c4e900d905ee0bd806c86e311d4036436b88ee01b2192d13306490d6e06a835a86cb0d7c8a9419f800a067a004c043001108060028200863f0d1c18f413d827a26fa1adc0cb11590d6600d88f6841b16441064351a2ae122a1a4c9851e590d161bb80ce82e305c40674339a2ae122c24f421b843629c219ac2710112120a0f1c2c9058e078a198cbb7031d05460a8818a86571104067429b99fe0a6a0bcc17900d90c863a1806c80433c3c01040179e1e005a0abcf0f02ad045e787811686333c3c54e40b19e1e02c206ecf0f01b90226787808881d33c3c07443179e1e1582187cf0f16790c267879100860b3c3c47d42f99e1e26ea17acf0f0ed10b66787880483bb3c3c0ee416f9e1e05ba15fcf0f0e990ae67878568856f3c3c3cc42a79e1e255a150cf0f12c10a6e7878988852f3c3c45b42919e1e24d2146cf0f134d0a1e78787e6850b3c3c40942839e1e1ea213dcf0f113909e678788c484e33c3c42d426b9e1e21aa134cf0f10710986787887884bf3c3c4f7425d9e1e2362121cf0f12c508ee7878a0684733c3c4d542359e1e249a119cf0f13e5089e78788ea84333c3c4e542179e1e240a108cf0f10550816787892483c73c3c44441df9e1e1f420d7cf0f0f7d05fe787881482cb3c3c3db41459e1e271a08ec2f906610456888806c820711bc03640f1982a01b2076c5190b8d03ae25c806c81bf3acc03640a386262412037c399082a0452010c9031c9222da00bc0a3002e256c03780211532037c4f384fb13f611144d040df8042005c4ad806f153201b413580f08103077c0b24017804227fc7f880171fb601b2010c0a30102008448e40818102256c46e830901d5028e051880a8103028c40588dd0206008448e88dd0102279c72483070476139413d40a38252037a00bc0df028a005c051891d00de256c076801701462474037895b01d70cf40eb8b2c814700844ff401780de256c2e980a301d624747f8817b0f0a17e426187350bd6171417f82a50e921b0400b40eb8ba601bc4ad830f0bf2)) (q (ReplayFast.packedGroup 6 0x540a88268810b02147e4400b802e00840ab800d014e08ac0748235001614fc1cd8190801702d4115839301ee002c8798ea10a7e16f42e0857f0a5a0fda07bc495016903a605280a7802a055c0068021016a03a410882610ba617e426184d501be05841784081802a00840408136810b0084130822b002d00667ed810321e50056010801d002e00541309007044d005600a816f03c63f6c09182d4802b02d4252808502060fd408b816f002a006428b80f7014e00d208bc179026241d207bc0f7024a045a0bac103033207c406f816506f103de05a8019094a05bc00a8103010a0fd483a848b02ea0f4c07b81a903e208f457940f7821e1e1c59a408582de03dc094808482cb05940ec416f801a055e0ab8016814f0e0c1bb80a6828f24647524019803a005c0108019028e1cb41304019802e062c0b78551003105be0b7898503b505be2d4898503b903de0bf80f719bd038e11c83190466038c281416581a63d6207ec3810a7d02d605a84a081ef059430681ae816b00740108cff01f902c6090837e8043008405884f70941026e21d83788043008405a809b016213dc17480f7024a05bc22290670df2438407884c302b2054c25283e107ba037c1768a5081ef3cec04d40b78aee0de205ac09b01ee3cea010c09b0e4202c404d819305d207345b4836f016a0c1c01040b5816a0afc1468017016e3e4c0c541938162026c79d8fc9024a07341b7801706121114870840903ae43e205ac0b5016200648338192816b02c40c980b50032040c0ef83e7142e03aa0efc0b50162064c00c809b0d6a0dbc39080f0839b2da4078419381360a443218296816b0a6c05a80b120ce006205ac0b503fe03ea05ac09b059202d457a82d6816b02c400c8a1701620064222809b059202d416b8125032605841be83e7102e024c0d081d709fe0cf20c9c09b016202d400c84ff05e102c6058809b1f920c2400b4101891603b4098901d02021d1205bc5e10722180c1b981f90b3902c604d80b1003a029413540b1816209ac00b822b18ae0972058c09b05d2005c1d8818b0326439c1a48f931fd60d1424a82708137006404d80b103960a0c05b818b21ce005a05bc20d016e077a0e5c00d0161026e04d8b2b031e020413d409b803a026c595825c81370784094809a816308440f180b105a9065e62188a112310656243819901c203aa0c6c3ab065e30da027c04f074e297a0b1c4d510f505560aa839f07822aea0aac3cb157d052e2e185bf0a8e10c404b4137826e0a120a2c17b00d904de0bf816502d6077a091c01704560c5a08ec1c1164d03d66a38efb09523bda055ca3518be0e7c626408995c612a457540198112006414240a58ec2005a044c017001a0814019c76103b500665958978801b00340558019027e128200cc0f5015600340198089024600640eb811c803304cc00c82cd035205840b98057014a3d44245854f09861cba091c089002e02ac0068033023a075c16681611fe6072c025411d97ca0a9c691825e81eb02ac0068089002e03d41e1811d060e11a42578161026e0bfa07ac0ab001a00cc044801702f604fc16681d7045603d47f382f9032103d618781908067058c71680330ffa0c1c07a80ab011204740bd90b2823b3f6c11d8d43048500ce07a8163001a02ac019813f07863d440b090b48067058c01980f50156003424e83a90246047417f816102f60f0c7a8411d95f6443408e86dd0d95048e17e90ed066503d60b18e2d0066145c28f85e104ea0d6401a83690c1d00ce055800d00664234167818c8067022400b80ab001a03d409f818b028a0654716818d0066048c3fe8161060e05540a58f50831b022400b80f512ba43ca07ac0170316144407a830905ea149a07ac18b002e02240c989848157063400b8089045603d414b8979088a02ac832822681570834055418d801a097407ac017200e0222006c163003a003407a8089002e3f6c18382fd0456315c131827b1e0225e20b1c089002e04de1629008801b005c09b8155002e022411582db001a05446a183070a7e058c0c941518456315c13d41378476005c044822b0a7e06441c08495061d03d60bd80f51c5a0bfc18181d3054a15d406e837906ea0dac36090d281eb05ec09181970b8a0b440368379026e0dd40488575006a0c04166861503ea1b046a280f48113022413081e904d206347ed8311031d02260448161031a005c2348f51098602fc0a8818e81133cb40f48269031a02241388331024a068c85f81d7091625ac19e408988f6119c0448481002d06360c68f2d03a607320f4c01d03d107360e6801683d307a41388f2d03ff3fac00b41e9831a07a40e9c17b0206016c0e941e9831e3d2413541d382f6065c091859520e90736138837b0669072e1158c57052e0dec0c8419786e20ddc1bc419584d2439c150415592f20c2462b414b83260cfc27c8f06828b097c873826a827f42340bd810306f2048c02d8377139d03f610c80fb028a05ac13c40f585ce095a071c23b088a08ca070c3d51d3d03760bd837c8173044c593409b976e065c0c7809b052d02ae372818a803b00740068bb7001a037416d408583c60b5a030c0e301c230b200ec49b092e001477a82e5001a02140fa8b2f00ea3e9c5ee8637148a0274824891b070e1e740bb86730c920d6c37180ab0276349c868801d0ad6) (ReplayFast.packedGroup 6 0x2c009801f187600246b980371f16126c10a81e7025a03ea01bc00b09323e2a00fc00b0222411c24c8f770182455a004c00b01f2002424d807f07d6007c7468497006e3a5c1e483b2806f0e6c75340098026406c84081c719963a940048157183d002607c8b8b001200dc022807f07c23a32004c00b00262e2c8408ccb00ca406c0e28e83038e3a945e680f922661ffc69781ab03fa06240cf810d0002091c1258ea71b9e395c3eb906900120a2c0b486211d5238fc15a8b5d0a8215e471d410d80264204665901b038a3a0c5e680f922661ffc697810d038e3a943178e8d02aa373c6b8815787b6123c74b415585ba0b7c1aa8357175e3a5a0a8c07302b21cac32b8c3a82870e344d4411d81aa031406b8425023900ce5bd8032827f004c09f40f5802627c44f4838112b21de4436822b21620acc691833b1e0e0a641df82e30cf61494288858e815b002c009882c80ef1264005406d892e002a027c49b0015008e83f8635075e007c1b38f3501ea03aa00ec38d168d004e00582e519fe0074027804b0046054402a801300da1fcc2e887ec80db013c0098055003a012c011813902a204a40f08c3f17da3cdc320859f1f2a3102011c01d0026013c011804b118616243f74023803a0154036802311ae3d7c474402380da013c00e802280db004c10f406b9456050c1cd86cf0dc101565e9800a8027002c7b1806b00ee075c009806d00aa438445c405580da004c03b865900d6015402780ad02921cdc4c5406d802601dc0fa804f009602b446d4013802601dc0fa804f0425004e03b801309860552009c07702aa002c00984d502f6433c036415583ae13f209bc165123205ec17f85c506f101ae027807703ea075c67f804b1fce2722009c04f00ee07d40eb806b002643841094013826e004c2bf8cff009e24045e288b280d7221c027807703ea01ac005807703ea004c09b81d70bde0ab42de87910ade03aa09bc04f00ee07d40eb813700962724870898a826f42bc16482c71115004e0098231009e01dc0fa81d719fe012c7f3815f118d004e005877b00aa01dc0fa800102aa055c09b86bd002633fc02789c500962304306890682af002c03b85ef0cb216f43bd805503ea013c26180eb1ef6004c0428aa7029202b46658ccf0b4227020aac00b0ef6015403b81f5123204dc02784c5042504de7558ea51d5a16842978a0313d62384306892080ab002c03b81eb03ea013c0aa877b07c60f5c5e985ef0cb22c842de8055036a228c4538421084e03ac0ab832d005e0904009813682af002c03b815507c61dec0fa88a70cfe0d1c02a85ef0b7a07ac5e98b2111461084075842702c216fc1eb82fd0746004c0b18f50826f058c692405580ee07d4451800b0bde16ec2df80d70842109c0ab82ff00aa069c09b82770af9055e00580d702aa2f4c1f1877b00ee0c7c33f4055801605545e983e30ef62a5c1a58fb900aa21f20aac07703ea055a044c3f902aa0f04044415582aa2b720abc04f093d01de03b86370d9501de005815702ee013c639877b00ee291c09b8d270ea5055e1a68353053e002c5e98fd282ab2b642548a6282a33bd40054137a182013e00582e5009d045e3bd800a809f002c08b813707be0f3c0278499092e2a4c8668f991491033e0aa9109019d04de09b81510016013c24b882510d216243d34151801604dc77a800b022e013c24c849702a2219441185890f4905461b7838102a23e4c43341378016126477a81170912013c24b8337008e04dc094800b17a6010437a8151871a3a9a09bc1291012401c3da4123865606ec434411d94420ee208bc00b05ca045c1a9800b1ec216f424c82c106a2002c7b085bd0916002c1728ef5009e11344558752822f002c7b085bd05ca3bd40278499092e3cdc1da8117205e43340df81e4822f002c02784970c823d842de8ef505ca12640df867e81ef37746f683bb1bc503d631a83af01d200c408e404f80160b9402740b5816a0e841ce83c1159d02d605a8ad707762b7a074c0e901de03d407b83990113022453340f79db212a469d40f587420e7411740ef81de0e841ce8ad481df2bac1cc8edc81d30fe438683a701e902d61d383ab1dad013e00580e3016a17bc2de848b02661dec5e98499009e0d341a98a690f0e0694339864903c9013e00580e3016a17bc2de848b17a6126424b8fb102ea246402740e3801612641c2404f801612640f286350332013c0ca40b580160b9405a40cf81022ada05ac00b092e12643bd863707d6115c88480b5010305540408e9a816b2afc55b83cf02a902b62ed8149058e04b40ad867905c1029e0bd82fe814b44242fa8e7d074e3a0a042c8d5099a2392040c3a11d2d00861cd8399156d005e1cf80ac802b06640fe400d86da065c8298c4280170054006800b0102076c0b5818e8017003400a81cb0016005c7a7826a802f02940e5400d80420034071800b81ee002a006c021016a002c00684950465003600a8021001a08d405a801704720adc042830d0616029c1a08b4701de43845f28439020643cc15840a783ce0052042cf53002900ce31a83b88017002c0068081060a00ca040c081002900ce00b81db1e5a0e041a286c28017033c0428015019e002c7968a250519002e00b8033002e0d140058381014d033e00b8211042e0b641a2871e814f06ec0674015802e))) (q (q (ReplayFast.packedGroup 6 0x6240528ab2802f01b400b80b500e6013c0858017000a331c73f8137038e054c6b740b580da005c09c804f008d01ce03680170272013c002804700b31c8c0e8831103b9005e0398059019e142c282804f03c644240368a47059629241b28113022a005c52f405983c601cc03680b5148e430402c8752816b01cc285800103e6078c02780b5076a223c06b815f220d01ce0278c1f00da01cc317888c80e7013c0f182bd183e01b4446850b03e600040ef807283c701b402783c883bf0eec1ce8e9a80e701cc02781df07823a42067c06d009e0f24067403d807a0c4446b41df9d120fac55b401f826e007a075c635029e03aa059cff30165048606a8b26823f048408f85c682f31f64195838d0fc9028e05181791171050e0a180f48027131426a80f4801b004c00641dd802613820edc0130799002e5c9800a800b001400541d983de002a0dcc1b90015028e00980a283ab004c58c41cd84da002a0e5c01316ad071e0098d62838b004c33841bf802644ca0dec01303f5031e00980c6836f004c0db800a833f004c0cf800a8363004c0d8403b802600ea059c01301650676009819c80e3002c0098070836b002c0098200835f004c5b9800a835b004c86341a780261f320d2c01316b906665af800a832b004c5a14193802616ba0c8c01314c9063e00983b08317004c4fc418980262bea0bfc0130d0d05e6009831282eb2a94005416f80261f2a0b6c8fd001505ae009873082d3004c78f416580261f3a0b1c0130e01057e00982c282b7004c0ea415780260db20aac0130de105460098706828f0bbc00541418026406a016c013005904de009910c825f004c5e6411180264452086c0132125041e009908c81ff004c39c40fba01a002a073cf9100150396763800a81c3004c7db40db8bda002a04fc5df0015024e2ee800a8103004c07d407f802624c203ec013043901a6009895080cf004c0fe40658026226a031c5ef0015018600988348093004c44a403d80262552012c013113d0046009895e800f004c4ac400398be001c626801107b6000a008c013000e313401e8a3500220e640124011809200446168a35000e313400083d318920c6c30b861d1f8a1a940318061182e09140328521180d01860088007189a08c4297806104b5018e0038c4d002230b415c81ad0a42168c603806198c201a43be40498016004c0088c2d146a039c0318007189a000429585df07a6312418d86170c3a3e0c35282b9035a14842d18c0718c2091429b8c1702360a245698bc3046e308c16e8c450d7231740de8e1d0af23152003c011185a0e4c0248007015501260088c2d000209341298003182e301c14485310f12196c35682b90a420f84624403d801600f424d80038002093460b8253180e081c0088c2d0512317c60f800300c209fc79e8c61007e2fcc331852b1b26313201fc04304fe19547de86130cd608b41c08f86807b002c0098005002230b451a806301ce126c62f80ab07323124884835d0dae41fc295905d18ba2bec6308c450b460bca008c00b0002004424b8255146a317c24d8399070e3122008c00b0002092460b824f180e317c01e86171f0634146308011007e3e640848f9b035631746228067082e17b408d857718a900fe0008249182e093c603803d0c2e3e0c103825517861b14622820301fe007a01ec0130022000412a8a35049e301c01e8c5f0e1e00fc0558025989241fc06a8bcd1f32080a008c0130016000462f80110492305c1278c0704aa28d406d80e517ee00942d781fd179a44cc00f87ff04022f0c0e38189188a2f7c62e82dd0cce19547c08395025d001e005849918be0f946268a35055e001c60b825b1452105462a835f0d99001e62f8c4d000e039c0008245180e00f438786171f8a012429581ad096a168c62a8c6119a615e46114049800209140248c0680cb00041228c0718be0ae4295804987463cec0c18c22800f039c00086a90d5a3e0c30f870f000e00f43318c07048a305a022c01301f6230c01b8f07103900de005849b070100c60098af8802b004c00a4025802603fc192401f8026161a004c7bd02f604dc594400180022aec004801f0c6a020200fc00b004a35cc00f800102da00c424b8507036a03841be4031802600946b98009003e00040b6849f03fa2f34243819503320f1c1bc401f803e00960048001157605643958c3b004a04440f28fff0c6a31cc7bb80e101aa037c7d283ae8013004c0058001093600240188bcd0cb205b424c8fa50ef60eda018c001157605446b9400980020f9455d80091996009461d8159003f19646b940098016000424c814102da3e943d040018016002400f8ccb07da30ec01883e109320f6c09c8e8d208e430474b8107022600dc000807d001634bc0c48ea717a6126c6e782590a420114295852d1d520aac2cf8c5b085a038408a404585721aac7c0812f091e051a000c3571d4e09441258dcf00021484024853105761aa415c40378126002c004801f07da30ec0188499111a04e2018c00b0012007c1f68c3b009a00c424b90470272044c0c340318016307c5c58009003e0fb461d849f09123a340228487009a29a472b915701b603140608a89199601946b98bd31d4e13cc1cd8ea51d2e0ebc1da81cf0c6a00c42ef80ed03120ee41fe8e9f01c20cb404f841705ee18841758e82803f) (ReplayFast.packedGroup 6 0x1dc1da8011099a00a2008c00300d213dc097887f037e00e400a807d076a00a4262801101be0ee41c48a0502863af2014c0291d7e3b3c317839b1d6d00e60aa80a3000600540a8806909ee01c409786590a2a01dc83d84890c5e05741958039015501c603484f700060054097807703aa0cac1a281cb076a3b4a001c077000500a61e88ece800701a427b845700d213dc00189190f7a040c01483eb067100a602f800300d213dc48c807102121ef41148489005101c62c68ae88053040c2458033003f0fac01e400380be01a427b807d000617042e28485090e432c239810308e2007c2628031183e0004014905f030a058c149806a806303bc37b40298006121c60f81a8803f007c000905f052600c40098ece800701a40388003005201cc14a822903c212240b1803d18e63e640d080c1021d00f6082803d040501ce038800300be000405d40298a56017c034807d00e6016c60f803b000200a40188051150901ce03d82948007017c03484f700fa297406280d51f32000c039848907d6080c57f8119074213e453a40738672007a001c05f0c6a297406a8f99019603441dc807100d21314001832b0145000e02f8d9919ea079c0a981b100061224080407180be01c42c683b280e301a403e8073091601c414a807b03aa01fc0b38ada80ff13e401e815915b901ee03d84f91d9e006c75f407b9d7a3b341cf8ac880e3017c034807d1f16016c1f58c1f0076000406180c5187201c40be802900223b2c1e08ebe802313dc26680851246190c008407380be01a427b807d0cae1224011805b067200ec60f80010186031461c807102fa00d2038c15103aa009c6988ceb02920e3426688e880d301a4036817e80d301b4034807701ea01c42e980130bf101c606f8161039101a62618c1900ee03d2032c9191b3e0a8c030406380560672030c4c513350006126800080bf036c000405b84aa000202cc249000100ee129800080470f941144015813e005403381c502d60014036804f0a0e04e4011803b0c5e145c2a2857f0092074402c85cf0e450126001803d807a0f041d08a30807b28e41d58c508077000404f801500ce013c0e2816b0a0e008c114824d017500d6014803180620e741cd8ebc80633ad41e08eb08053382c5ca8dd7024e397a00fc01f00520e741d38acc80532b241cc8ecc803f3ad456183a11d710056000809f002a013c283850b003e00b40f981ed00da145c260806300521514126823f0c6a1b042be80dd075a03a405888fe805b02340488a89000d00a628b809f0982018c2a284070b1a2b1200fc015009e01b41c3401b87820e7c5754019802e08a200ac01b025e127c00a81b5031e00a405e81d2802b000400d849f0076145c09781bf013e005452e85451872093411484850cde0a3a00ac1d7025e006c24f80190a2e027c01681d3003e058400a819b00e2122c31d85450afe16cc0a18502803f006c24f812f10fe007c01d851705fe0c042e2857100b6039c79a8016803303d400c803d00620c44469869501f900c6030807f00d208ac1a283810a51006619e8061003201a2014c199188602fa00dc077025e027c01a802900361f8c1338031033e06dc0e18b0f04b614ec0434031825e075c43f811517ca00c201ac517006900c667f8030806b075c01a83d300ee14ac3078048806b000401a807b03ae06b41f2839300ca06d405f86ff01e6130c02f812509fa00c4375849080cb01dc295804980ca01240184035820e01dc09d9075038203840a08193033601dc09d8659037e027c01a836f07a60e3c1b088530c1e15141b188ff0afe01cc0bd403580ee14ac0eb83e5075200d411e8b9904b6007c11287fd050201960328502810f445c08f907480e70254234847d20c22172031c09f0a2e2cea024c063216e0122031d0b711ae348c41040558712069a023c59b085e03ea017c005005d00c60278077009500be0cb80e4804b109c07d4021824601ca00bc6350c76001e074837c800300047cc861b01a6062c0178063013e09043f182588003000405280070002005c8618212800301dc00385f1022e005c010812f003e0ed4012800108523ec40f24001800201dc09783b50be200c40c681a5008e18bc0ef8e92808f349431c85f31581009600b80770395008603b811700420af402a829d07be00940238d6d073635d2023c11700ee008415e8055053a00941ef8047198a0e6c66740478042015414e811700ee054c0234025998e00946b74055822e01dc01082bd0002021c74d839d00a9021e03b83c10776333c6ba8e9102a612240234055998e3a246b78489004b054c61b402180ee291c21486e3004200041ce8a48804301dc52384290dc6045c54180211491001e02a8087004a001c08b801701ea079c1c480b511be05746ba80991d3502d61c48149198e31ec04cc12f0769021e03b8055010e33fc463408780ee015416390b7027a402442e4025822e009403b8055138a42dc4724025800e045c00b805511ca03d40f381490c86162424f8c7b124620440188ccd00260c82003c00700aa0092003c117002e01540a48011000e3d2467f808100ee040c1c480eb198d01960328445010e026485b898a810f021c67f88b2810f03240524065810e02d48618064816b06cc052ccff010101ce425838d109d005e0f18073009e001400b82bd076a)) (q (ReplayFast.packedGroup 6 0x603b8007001e122c000907f018a0fac00680a90066038c013866f029a2c9c101800f001a01b403b802702f21bdc1d087548003001c00680af000e003c24580e30036027c0368077004e000c00b8013011e19bc000860f0a2e2f041398cb500920a5427988ff00220ee200bc0070036027c0414013800e003c24580e3003601dc04f80270cde0fa40008517052a152c02c80128003006c04f800700a225dc00d8001012d004e006806d00ee076c031400f801a01dc0368489001e3f040268055001e01dc006820f0c6a0ebc57483b901aa02e2007c01b013e003c28b9116801f01dc006848900da04d4026800f039e0152007c00d003601dc09a804d041e01b400180d5001e421408e8025084e407407f400f803601dc006820f091201b40118635008e2ba4074800e801b009c00681a30262005a006c01b013e01b4001801301aa065403b8107004e001c0bb80310296000400b848b0352015c4c083ad0019005e00d8077000600c4009814b00020b3c0368457026612240de83ad0045004e00d809f00da00b40018013002e05dc0b9803105ee00ba00bc07700da115c016802703460b340c384890046005c62180c10d95004e03b806d08ae00b401389190026068c166818709120062009c06d005a246403b800308ae009c0038c7302ee00c417b82fb006a122c0298013003e00a40778b16803f01dc036801e802701dc036802d1232004c00d806d00b600ec03b800108ae14ac0138039004200f41ce802a807b3adc733815b173900e67288e791bd61d3c71140358036027c03b800302ee00c42e18c7300da115c013863b0912152c000803c8063006c04f806d020e009c00380ed09121ebc4bb401b80da01dc00d803500b600c201ac007041500c600d80770076307c01a83b5006200fc0d380390712378c5d18e6f04fe067201fc01b00ee00ec60f8035076a009c02080431a9e35946c48b49000200fa021c01b00ee00ec60f8035076a009c00182e907822d146a58d610f82010c13f85a7000235542638289040e060c3538f3d1aba361c2bc8d8e8083006c03b803b183e00d41da80271b1a359c6a88b4d0002356c1c48126807f35641448207007e1db201cc1f702c900d603b801b000e03141f58350806301dc00d8031004e307c51940318006041c01680070036122c02f8077067201340c38113018200c401782f70db100c6003807700360ce4060802d018a310c245804d030e058400082bd0076014c14e805b141a04dc0188d31016600d2018c077003f004c016401b8006007c03b805f00360a4c2fa863522120ecc6c9814f01d20bec28e401b80ee007c01880391232006a01cc0770062008c244802700be2a7c01e403180ee115a00fc07708ae007c1dc8f7b01be009c011848918e600f200fc10900ee053c0138793003d00b609f8002804f001c0018015004e02b40368077025e115c1da8229091200b40a2817b022100b603680c7000e04bc02f8027002a00b40e1821b0106096a016c07700da115c0138015025e0ed41e3801b8026006a013c07701f2001c7d88180800f000c2de85c5090a01b403b8487000e00540338293021a115c0b981410045001e03b806d0206121401680270062001c050803903b605c2003c031004e040c2de806d005a246403b8473090a1714011863507b204840034031804e040c036802d1232121c03b848508ae06440098030804f121c03b8c1f035201842de807700ba000428d80d301aa00b402d80690b3e040c03689190b8a0f6423880cd00de06ac242803b183e01040bc80f700ca389473d80270629018602e80d50b7a01dc0348485005a040c23880cd00da17141ec8c1f090e118c0358161095e018409486d480d301dc02e806d2199017603b8c1f090e06a431f802d0b8a03fc001402d8b7a121c03b806d020612142e08a9f00d2017460f80010a9601c40d4802d0c7e01ac020802502f21fc2012c3c5004901c62e28003039a0ca417f402d8b7a000401d802d0206000c017832701b2088c03c895c80d316f403b85c502ea011c1ec405d80ee01b4242805588ae08a2016c07700da121405e80cb028e117c016401f84520036244803d079e1bda001c00300ee00343078003008e0762006c077000600140498175001a115c00f8229033e307c54481a9024a121c098813300e1007e001800508ae05b40ba809302560d8c242838b0436017402881b902d200f2006c00300ee05d4002809308ae007c24484870412083c22682290eca0ce402680c301823f040d7800d016d007e00180770126007c08180f104360d8c337838b16e2026c02e82d30372171c2bb81ae803f01dc001800508ae019c02a816d02ea024c00680c1039a007c002845700ce08a460f8a2b02f2010476f4055800601dc0ba800501260dbc0348229033e307c039800d01820734045915700d605e40208d9b00aa3bb2039c00306de01dc034817504520014049810301e20ce402680c3018206bc0ab80731d4602dc132407386de000c049807702ea01a4114810301e201340928a89026201c682186d880d3000c0028456807324640098ef11dc20ef4577400f820618d400783b8803700e400d8eeb07422b7201ccefb15de0eac77840299b32367c1ce8d82802324640ac8088801f10bc31a800e800701f403484f70006005401c812f10fe) (q (ReplayFast.packedGroup 3 0x1c0a98bf50019001e0008005025a0204003833c8023000400e8214801f00040038005009e3f5c10a40078002001409680810622230c0078001025a0204003821480170e240fb8ce90a160af48848cf714aa0e9c67040098002029c2e28009028900160028f5b0002002c5db804b0002230c007c81d117e00dc396400d8002230c45f8045037622ca005cbb719fe000446180078002079c6918cff103900160008f5b0101000e00180010149000e002800b0426000603b800d000203540e78003004e006c03b809f00da00048668295001e003400b819d02de076c28b822b023614e2001c0010182003c03b80070301) (ReplayFast.packedGroup 2 0x2001400180070e4604b446380810c8624241638d17060e04944e4800900020274027800b00ea1bdc1c0813c8017000402788c70292005400589c48013000410a81e717ca0022003c001000a04b40408007141e230a003c001000a04b4040800f0022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30543 : (runProg 6 (evenMask 217) (s30543,get4 s30543 0) p30543).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.H4 := by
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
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
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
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
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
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
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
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
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h26 h28 h30 h43 h46 h54 h61 h64 h76 h84 h90 h91 h107 h108 h110 h116 h117 h118 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u118 Z3197 118) 126)
  have u122 := (R u126 (R u118 Z3204 118) 126)
  have u94 := (R u126 (R u118 Z3208 118) 126)
  have u120 := (R u126 (R u118 (R u117 Z2800 117) 118) 126)
  have u114 := (R u126 (R u118 (R u117 Z2803 117) 118) 126)
  have u102 := (R u126 (R u118 (R u117 Z2806 117) 118) 126)
  have u86 := (R u126 (R u118 (R u117 Z2807 117) 118) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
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
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s30543 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5039 u120 120),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z809 u76 76),(R Z5866 u120 120),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1931,Z7084,Z1931,Z1931⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z7594 u28 28),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z194,(R Z5424 u91 91),Z194,Z194⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z6791 u116 116),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z7195,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3635,(R Z7735 u28 28),Z3635,Z3635⟩⟩,⟨⟨(R u71 Z369 71),(R Z5532 u102 102),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1497 u94 94) u125 125),Z6892,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R (R (R Z2479 u44 44) u64 64) u176 176),Z7294,(R (R (R Z2479 u44 44) u64 64) u176 176),(R (R (R Z2479 u44 44) u64 64) u176 176)⟩,(R Z4350 u91 91)⟩,⟨⟨Z647,Z5700,Z647,Z647⟩,⟨Z1738,Z6991,Z1738,Z1738⟩,⟨Z2830,Z7463,Z2830,Z2830⟩,(R Z4685 u114 114)⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z5215 u86 86) u91 91),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u65 Z856 65),Z6728,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u71 Z2007 71),Z7112,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3372,Z7622,Z3372,Z3372⟩⟩,⟨⟨Z270,(R (R Z5443 u91 91) u102 102),Z270,Z270⟩,⟨(R u71 Z1165 71),(R Z6819 u28 28),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u108 (R (R Z2291 u76 76) u107 107) 108),(R Z7217 u28 28),(R u108 (R (R Z2291 u76 76) u107 107) 108),(R u108 (R (R Z2291 u76 76) u107 107) 108)⟩,⟨Z3696,(R Z7756 u28 28),Z3696,Z3696⟩⟩,⟨⟨(R u65 Z431 65),(R Z5578 u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1583,Z6911,Z1583,Z1583⟩,⟨Z2576,Z7326,Z2576,Z2576⟩,Z4432⟩,⟨⟨(R Z700 u110 110),(R (R Z5741 u102 102) u114 114),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1777,Z7017,Z1777,Z1777⟩,⟨Z2884,(R Z7488 u116 116),Z2884,Z2884⟩,(R Z4925 u86 86)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5253 u86 86),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z969 u91 91),Z6751,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z2041,(R Z7136 u28 28),Z2041,Z2041⟩,⟨Z3447,(R (R Z7650 u28 28) u116 116),Z3447,Z3447⟩⟩,⟨⟨(R u71 Z320 71),(R Z5468 u91 91),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u84 Z1225 84),(R Z6847 u28 28),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R Z2347 u125 125),Z7247,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3955,(R Z7780 u116 116),Z3955,Z3955⟩⟩,⟨⟨Z493,Z5615,Z493,Z493⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z6937,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2658,Z7383,Z2658,Z2658⟩,(R Z4524 u102 102)⟩,⟨⟨(R u71 Z733 71),(R Z5780 u120 120),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1824,Z7047,Z1824,Z1824⟩,⟨(R u121 Z2961 121),Z7517,(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4978⟩⟩,⟨⟨⟨Z88,(R Z5287 u86 86),Z88,Z88⟩,⟨(R (R u84 Z1022 84) u116 116),Z6771,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R (R Z2082 u102 102) u120 120),Z7166,(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨Z3521,Z7705,Z3521,Z3521⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z5500 u91 91) u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1364 u28 28) u155 155),Z6868,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨Z2431,(R Z7270 u116 116),Z2431,Z2431⟩,⟨(R (R Z4232 u86 86) u114 114),(R Z7815 u116 116),(R (R Z4232 u86 86) u114 114),(R (R Z4232 u86 86) u114 114)⟩⟩,⟨⟨Z599,(R Z5650 u120 120),Z599,Z599⟩,⟨(R u65 Z1694 65),Z6959,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2680,Z7437,Z2680,Z2680⟩,(R Z4628 u114 114)⟩,⟨⟨(R u12 Z771 12),(R Z5835 u120 120),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R u108 Z1859 108),Z7065,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u121 Z3055 121),Z7547,(R u121 Z3055 121),(R u121 Z3055 121)⟩,Z5000⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5044 u114 114) u120 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z817 1),Z6713,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R Z7093 u116 116),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨Z3317,Z7599,Z3317,Z3317⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5429 u91 91),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1135 7),Z6799,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u108 Z2177 108),(R Z7200 u116 116),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3645,(R Z7741 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R u1 Z389 1),Z5550,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1554,Z6896,Z1554,Z1554⟩,⟨Z2489,Z7298,Z2489,Z2489⟩,(R Z4362 u91 91)⟩,⟨⟨Z652,(R Z5715 u102 102),Z652,Z652⟩,⟨(R Z1760 u102 102),(R Z6995 u28 28),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R Z2848 u53 53),Z7469,(R Z2848 u53 53),(R Z2848 u53 53)⟩,(R Z4700 u120 120)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z5228 u86 86),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u26 Z873 26),Z6733,(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R u71 Z2016 71),Z7121,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3378,(R Z7630 u116 116),Z3378,Z3378⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z5448 u91 91) u114 114),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u71 Z1172 71),Z6826,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2310,Z7224,Z2310,Z2310⟩,⟨Z3793,(R Z7762 u28 28),Z3793,Z3793⟩⟩,⟨⟨(R u26 (R u12 Z452 12) 26),Z5588,(R u26 (R u12 Z452 12) 26),(R u26 (R u12 Z452 12) 26)⟩,⟨Z1595,Z6917,Z1595,Z1595⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),Z7347,(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,Z4464⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R Z5751 u102 102) u120 120),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1794,(R Z7025 u116 116),Z1794,Z1794⟩,⟨(R (R (R Z2899 u54 54) u64 64) u184 184),Z7496,(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R (R Z2899 u54 54) u64 64) u184 184)⟩,(R Z4935 u86 86)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5258 u86 86) u102 102),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1001 84),Z6755,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z2052,Z7147,Z2052,Z2052⟩,⟨Z3471,Z7673,Z3471,Z3471⟩⟩,⟨⟨(R u71 Z325 71),(R Z5481 u91 91),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z6851,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2404,(R Z7251 u28 28),Z2404,Z2404⟩,⟨Z4076,(R Z7785 u116 116),Z4076,Z4076⟩⟩,⟨⟨(R u43 (R u12 Z503 12) 43),Z5627,(R u43 (R u12 Z503 12) 43),(R u43 (R u12 Z503 12) 43)⟩,⟨Z1649,Z6941,Z1649,Z1649⟩,⟨(R Z2662 u116 116),Z7399,(R Z2662 u116 116),(R Z2662 u116 116)⟩,(R Z4536 u102 102)⟩,⟨⟨(R u71 Z742 71),(R Z5787 u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1831,Z7052,Z1831,Z1831⟩,⟨Z3018,(R Z7523 u28 28),Z3018,Z3018⟩,Z4984⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5295 u86 86) u120 120),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1044,Z6776,Z1044,Z1044⟩,⟨(R u57 (R u43 Z2095 43) 57),Z7176,(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨Z3546,(R Z7710 u116 116),Z3546,Z3546⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z5507 u91 91) u120 120),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1447,Z6873,Z1447,Z1447⟩,⟨Z2443,(R Z7276 u116 116),Z2443,Z2443⟩,⟨(R Z4248 u86 86),Z7822,(R Z4248 u86 86),(R Z4248 u86 86)⟩⟩,⟨⟨Z620,(R Z5661 u102 102),Z620,Z620⟩,⟨(R u65 Z1701 65),Z6971,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2690 u20 20),Z7443,(R Z2690 u20 20),(R Z2690 u20 20)⟩,Z4642⟩,⟨⟨Z782,(R Z5842 u114 114),Z782,Z782⟩,⟨Z1873,Z7070,Z1873,Z1873⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R Z7555 u116 116),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩,Z5013⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5050,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z840 65),Z6717,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1986 7),(R Z7097 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3322,(R Z7610 u116 116),Z3322,Z3322⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5433 u91 91),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1143 7),(R Z6808 u28 28),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R (R u43 Z2210 43) u44 44) u171 171),(R Z7205 u28 28),(R (R (R u43 Z2210 43) u44 44) u171 171),(R (R (R u43 Z2210 43) u44 44) u171 171)⟩,⟨Z3665,(R (R Z7746 u28 28) u116 116),Z3665,Z3665⟩⟩,⟨⟨(R u65 Z415 65),Z5567,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1560,Z6901,Z1560,Z1560⟩,⟨(R u57 Z2509 57),Z7304,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z4384⟩,⟨⟨Z663,(R (R Z5729 u102 102) u120 120),Z663,Z663⟩,⟨(R (R Z1764 u102 102) u114 114),Z7001,(R (R Z1764 u102 102) u114 114),(R (R Z1764 u102 102) u114 114)⟩,⟨(R u117 Z2862 117),Z7474,(R u117 Z2862 117),(R u117 Z2862 117)⟩,Z4707⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5237 u86 86),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z917,Z6741,Z917,Z917⟩,⟨(R u71 Z2022 71),Z7127,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3385,Z7635,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z304 7),(R Z5453 u91 91),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1184,(R Z6837 u116 116),Z1184,Z1184⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z7228 u28 28),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3818,Z7769,Z3818,Z3818⟩⟩,⟨⟨Z473,(R Z5601 u102 102),Z473,Z473⟩,⟨Z1603,Z6921,Z1603,Z1603⟩,⟨Z2623,(R Z7359 u28 28),Z2623,Z2623⟩,Z4484⟩,⟨⟨(R u7 Z713 7),Z5763,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1814,Z7038,Z1814,Z1814⟩,⟨(R u57 Z2939 57),Z7506,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4956 u91 91)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5266 u86 86) u102 102),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1008 84),Z6759,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z2056,(R Z7156 u116 116),Z2056,Z2056⟩,⟨Z3491,Z7679,Z3491,Z3491⟩⟩,⟨⟨(R u71 Z329 71),(R Z5487 u91 91),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1280 121),Z6857,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2411,(R Z7256 u28 28),Z2411,Z2411⟩,⟨Z4114,(R Z7796 u116 116),Z4114,Z4114⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R Z5632 u114 114),(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R Z1657 u128 128),Z6947,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2667,(R Z7409 u116 116),Z2667,Z2667⟩,Z4562⟩,⟨⟨(R u71 Z749 71),(R Z5820 u120 120),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1845,Z7056,Z1845,Z1845⟩,⟨(R u57 Z3029 57),(R (R Z7529 u28 28) u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4989⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5301 u86 86) u114 114),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1049 u53 53),Z6782,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u121 Z2117 121),Z7183,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3606,Z7718,Z3606,Z3606⟩⟩,⟨⟨(R u71 Z361 71),Z5511,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z6884,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨Z2451,(R Z7281 u116 116),Z2451,Z2451⟩,⟨(R (R Z4328 u91 91) u102 102),(R Z7830 u116 116),(R (R Z4328 u91 91) u102 102),(R (R Z4328 u91 91) u102 102)⟩⟩,⟨⟨Z626,Z5686,Z626,Z626⟩,⟨Z1713,Z6977,Z1713,Z1713⟩,⟨(R u118 (R u117 Z2749 117) 118),(R Z7447 u28 28),(R u118 (R u117 Z2749 117) 118),(R u118 (R u117 Z2749 117) 118)⟩,Z4654⟩,⟨⟨Z798,(R Z5851 u120 120),Z798,Z798⟩,⟨(R Z1895 u53 53),Z7074,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨Z3211,Z7572,Z3211,Z3211⟩,Z5019⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5210 u86 86) u91 91),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z849 65),(R Z6721 u28 28),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1993 7),Z7104,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3352,(R Z7616 u116 116),Z3352,Z3352⟩⟩,⟨⟨Z266,(R Z5438 u91 91),Z266,Z266⟩,⟨(R u7 Z1149 7),Z6813,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u108 Z2282 108),(R Z7213 u116 116),(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3689,(R Z7751 u28 28),Z3689,Z3689⟩⟩,⟨⟨(R u65 Z424 65),(R Z5572 u114 114),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1578,Z6906,Z1578,Z1578⟩,⟨(R u121 Z2547 121),(R Z7310 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z4422⟩,⟨⟨Z679,(R Z5736 u102 102),Z679,Z679⟩,⟨(R u43 Z1770 43),Z7010,(R u43 Z1770 43),(R u43 Z1770 43)⟩,⟨(R u117 Z2866 117),Z7480,(R u117 Z2866 117),(R u117 Z2866 117)⟩,Z4729⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5245 u86 86),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z943,(R Z6746 u116 116),Z943,Z943⟩,⟨Z2032,(R Z7131 u28 28),Z2032,Z2032⟩,⟨Z3441,(R Z7644 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z5463 u91 91) u102 102),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1205 u20 20),(R Z6842 u28 28),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R Z2342 u110 110) u125 125),Z7241,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3825,(R Z7774 u116 116),Z3825,Z3825⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z5609,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1614,Z6925,Z1614,Z1614⟩,⟨Z2652,Z7371,Z2652,Z2652⟩,Z4495⟩,⟨⟨(R u7 Z720 7),(R Z5768 u114 114),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1818,Z7042,Z1818,Z1818⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z7512 u28 28),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,(R Z4965 u91 91)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5274 u86 86) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R u84 Z1018 84) u116 116),Z6764,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R Z2078 u102 102),(R Z7161 u116 116),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨Z3505,(R (R Z7695 u28 28) u116 116),Z3505,Z3505⟩⟩,⟨⟨(R u71 Z333 71),(R Z5492 u91 91),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),Z6863,(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154)⟩,⟨(R u43 Z2420 43),Z7265,(R u43 Z2420 43),(R u43 Z2420 43)⟩,⟨(R Z4215 u86 86),Z7803,(R Z4215 u86 86),(R Z4215 u86 86)⟩⟩,⟨⟨(R u12 Z557 12),Z5637,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u1 Z1666 1),Z6953,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2672,Z7418,Z2672,Z2672⟩,Z4582⟩,⟨⟨(R u12 Z759 12),(R Z5826 u114 114),(R u12 Z759 12),(R u12 Z759 12)⟩,⟨Z1851,Z7060,Z1851,Z1851⟩,⟨(R u57 Z3033 57),Z7539,(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4995⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z5312 u86 86),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1077,Z6786,Z1077,Z1077⟩,⟨(R Z2131 u107 107),Z7191,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3611,Z7724,Z3611,Z3611⟩⟩,⟨⟨(R u71 Z365 71),Z5525,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1487,Z6888,Z1487,Z1487⟩,⟨Z2463,Z7286,Z2463,Z2463⟩,⟨(R Z4340 u91 91),(R Z7842 u116 116),(R Z4340 u91 91),(R Z4340 u91 91)⟩⟩,⟨⟨Z632,(R (R Z5695 u114 114) u120 120),Z632,Z632⟩,⟨Z1726,Z6985,Z1726,Z1726⟩,⟨(R u117 Z2761 117),Z7458,(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z4669⟩,⟨⟨(R Z805 u76 76),(R Z5856 u114 114),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u117 Z1914 117),Z7079,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R (R Z3234 u61 61) u64 64) u191 191),(R Z7589 u28 28),(R (R (R Z3234 u61 61) u64 64) u191 191),(R (R (R Z3234 u61 61) u64 64) u191 191)⟩,Z5034⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z5040,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z810 u76 76),(R Z5867 u120 120),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1937,Z7088,Z1937,Z1937⟩,⟨(R (R Z3259 u125 125) u128 128),(R (R Z7595 u28 28) u116 116),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5425 u91 91) u114 114),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z6794,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170),Z7196,(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170)⟩,⟨Z3641,(R Z7736 u28 28),Z3641,Z3641⟩⟩,⟨⟨(R u71 Z370 71),(R Z5540 u102 102),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1498 u94 94) u125 125),Z6893,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R (R (R (R Z2480 u44 44) u46 46) u64 64) u176 176),Z7295,(R (R (R (R Z2480 u44 44) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u44 44) u46 46) u64 64) u176 176)⟩,(R Z4352 u91 91)⟩,⟨⟨Z649,(R Z5705 u120 120),Z649,Z649⟩,⟨Z1740,(R Z6992 u28 28),Z1740,Z1740⟩,⟨Z2831,Z7465,Z2831,Z2831⟩,(R Z4686 u114 114)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z5216 u86 86) u91 91) u114 114),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z859,(R Z6729 u116 116),Z859,Z859⟩,⟨(R u71 Z2010 71),Z7113,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3373,Z7624,Z3373,Z3373⟩⟩,⟨⟨Z271,(R Z5444 u91 91),Z271,Z271⟩,⟨(R u71 Z1167 71),Z6821,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u108 (R (R Z2292 u76 76) u107 107) 108),Z7220,(R u108 (R (R Z2292 u76 76) u107 107) 108),(R u108 (R (R Z2292 u76 76) u107 107) 108)⟩,⟨Z3750,(R (R Z7757 u28 28) u116 116),Z3750,Z3750⟩⟩,⟨⟨Z436,Z5580,Z436,Z436⟩,⟨Z1588,Z6912,Z1588,Z1588⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),Z7332,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,Z4440⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z5744 u102 102) u120 120),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u43 Z1782 43),(R Z7020 u116 116),(R u43 Z1782 43),(R u43 Z1782 43)⟩,⟨Z2885,Z7489,Z2885,Z2885⟩,(R Z4930 u86 86)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5255 u86 86) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z997 84),Z6752,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z2042,Z7139,Z2042,Z2042⟩,⟨Z3449,Z7654,Z3449,Z3449⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z5470 u91 91) u120 120),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1232 u86 86) u120 120),Z6848,(R (R Z1232 u86 86) u120 120),(R (R Z1232 u86 86) u120 120)⟩,⟨Z2401,(R Z7248 u28 28),Z2401,Z2401⟩,⟨Z3966,Z7781,Z3966,Z3966⟩⟩,⟨⟨(R u12 Z496 12),Z5616,(R u12 Z496 12),(R u12 Z496 12)⟩,⟨Z1637,Z6938,Z1637,Z1637⟩,⟨Z2659,Z7385,Z2659,Z2659⟩,(R (R Z4531 u102 102) u114 114)⟩,⟨⟨(R u71 Z736 71),Z5781,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1825,Z7048,Z1825,Z1825⟩,⟨(R u121 Z2962 121),Z7519,(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4979⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5290 u86 86),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1023,Z6772,Z1023,Z1023⟩,⟨Z2083,(R Z7170 u116 116),Z2083,Z2083⟩,⟨Z3522,Z7706,Z3522,Z3522⟩⟩,⟨⟨(R u7 Z338 7),(R Z5501 u91 91),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1365 u28 28) u155 155),Z6869,(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨Z2435,Z7272,Z2435,Z2435⟩,⟨(R Z4236 u86 86),Z7818,(R Z4236 u86 86),(R Z4236 u86 86)⟩⟩,⟨⟨Z609,Z5652,Z609,Z609⟩,⟨(R u65 Z1695 65),Z6960,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2683,Z7438,Z2683,Z2683⟩,Z4631⟩,⟨⟨Z774,(R Z5836 u120 120),Z774,Z774⟩,⟨(R u108 Z1862 108),(R Z7066 u116 116),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R (R Z3069 u91 91) u107 107),(R Z7550 u116 116),(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩,(R Z5005 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z5045 u114 114),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u1 Z819 1),Z6714,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1977,Z7094,Z1977,Z1977⟩,⟨Z3318,(R Z7603 u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5430 u91 91),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1137 7),Z6800,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2187 u110 110) u122 122),Z7201,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3649,(R Z7742 u28 28),Z3649,Z3649⟩⟩,⟨⟨(R u1 Z392 1),Z5559,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1555,Z6898,Z1555,Z1555⟩,⟨(R u108 Z2498 108),Z7299,(R u108 Z2498 108),(R u108 Z2498 108)⟩,(R Z4364 u91 91)⟩,⟨⟨Z653,(R Z5716 u102 102),Z653,Z653⟩,⟨(R (R Z1761 u102 102) u114 114),(R Z6996 u28 28),(R (R Z1761 u102 102) u114 114),(R (R Z1761 u102 102) u114 114)⟩,⟨(R Z2849 u53 53),Z7471,(R Z2849 u53 53),(R Z2849 u53 53)⟩,Z4702⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5233 u86 86),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u26 Z882 26),Z6737,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u71 Z2018 71),Z7122,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3380,Z7631,Z3380,Z3380⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R Z5449 u91 91),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R u71 Z1174 71),(R Z6827 u116 116),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2313,(R Z7225 u116 116),Z2313,Z2313⟩,⟨Z3794,(R (R Z7766 u28 28) u116 116),Z3794,Z3794⟩⟩,⟨⟨(R u12 Z453 12),(R Z5592 u114 114),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R Z1600 u91 91),Z6918,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2613,(R Z7354 u28 28),Z2613,Z2613⟩,(R Z4472 u102 102)⟩,⟨⟨Z705,(R Z5752 u102 102),Z705,Z705⟩,⟨Z1797,(R Z7029 u116 116),Z1797,Z1797⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),(R Z7502 u28 28),(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩,(R Z4952 u91 91)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5261 u86 86) u102 102),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1002 84),Z6756,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z2053,Z7152,Z2053,Z2053⟩,⟨Z3472,Z7675,Z3472,Z3472⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z5482 u91 91) u114 114),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z6853,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R u43 Z2406 43),(R Z7252 u28 28),(R u43 Z2406 43),(R u43 Z2406 43)⟩,⟨Z4084,Z7788,Z4084,Z4084⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z5629 u120 120),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R (R Z1654 u94 94) u128 128),Z6943,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R Z2663 u116 116),Z7404,(R Z2663 u116 116),(R Z2663 u116 116)⟩,(R (R Z4544 u102 102) u120 120)⟩,⟨⟨(R u71 Z745 71),Z5788,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1834,Z7053,Z1834,Z1834⟩,⟨(R u57 Z3019 57),(R Z7524 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4985 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5296 u86 86),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1046 u53 53),(R Z6777 u116 116),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u57 (R u43 Z2097 43) 57),Z7179,(R u57 (R u43 Z2097 43) 57),(R u57 (R u43 Z2097 43) 57)⟩,⟨Z3547,Z7712,Z3547,Z3547⟩⟩,⟨⟨(R u7 Z342 7),(R Z5508 u91 91),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1461,Z6875,Z1461,Z1461⟩,⟨(R Z2448 u107 107),Z7277,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨(R Z4316 u91 91),Z7824,(R Z4316 u91 91),(R Z4316 u91 91)⟩⟩,⟨⟨Z621,Z5664,Z621,Z621⟩,⟨(R u65 Z1703 65),(R Z6972 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2691 u20 20),(R Z7444 u28 28),(R Z2691 u20 20),(R Z2691 u20 20)⟩,Z4644⟩,⟨⟨Z787,(R Z5844 u120 120),Z787,Z787⟩,⟨Z1876,Z7071,Z1876,Z1876⟩,⟨(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64) u188 188),Z7558,(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64) u188 188),(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64) u188 188)⟩,(R Z5015 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5054 u120 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z843 65),Z6718,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1987 7),Z7100,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3325,Z7612,Z3325,Z3325⟩⟩,⟨⟨Z247,(R Z5435 u91 91),Z247,Z247⟩,⟨(R u7 Z1145 7),Z6809,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R (R u43 Z2212 43) u44 44) u171 171),Z7208,(R (R (R u43 Z2212 43) u44 44) u171 171),(R (R (R u43 Z2212 43) u44 44) u171 171)⟩,⟨Z3666,(R Z7747 u28 28),Z3666,Z3666⟩⟩,⟨⟨(R u65 Z418 65),(R Z5569 u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1566,Z6903,Z1566,Z1566⟩,⟨(R u57 Z2515 57),(R Z7305 u116 116),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z4404⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R Z5730 u102 102),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1765,Z7003,Z1765,Z1765⟩,⟨(R u117 Z2863 117),Z7476,(R u117 Z2863 117),(R u117 Z2863 117)⟩,Z4708⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5239 u86 86),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z938 u20 20),Z6742,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u71 Z2023 71),(R Z7128 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3386,Z7637,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z5454 u91 91) u102 102),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1197,(R Z6839 u28 28),Z1197,Z1197⟩,⟨Z2332,Z7232,Z2332,Z2332⟩,⟨Z3821,Z7770,Z3821,Z3821⟩⟩,⟨⟨Z484,(R (R Z5602 u102 102) u114 114),Z484,Z484⟩,⟨(R Z1604 u91 91),(R Z6922 u28 28),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨Z2632,(R (R Z7360 u28 28) u116 116),Z2632,Z2632⟩,Z4486⟩,⟨⟨(R u7 Z714 7),(R Z5765 u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1815 u107 107),Z7039,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u57 Z2940 57),Z7507,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4958 u91 91)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5267 u86 86) u102 102),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1010 84),Z6761,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z2061,Z7157,Z2061,Z2061⟩,⟨Z3498,(R Z7688 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z5488 u91 91) u114 114),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1282 u90 90) u91 91),Z6858,(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R u43 Z2412 43),Z7259,(R u43 Z2412 43),(R u43 Z2412 43)⟩,⟨Z4116,Z7798,Z4116,Z4116⟩⟩,⟨⟨(R u12 Z547 12),Z5633,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R (R Z1658 u94 94) u128 128),Z6948,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2668,(R Z7413 u28 28),Z2668,Z2668⟩,(R Z4567 u114 114)⟩,⟨⟨(R u71 Z751 71),Z5821,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u108 Z1846 108),Z7057,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u57 (R u43 Z3030 43) 57),Z7533,(R u57 (R u43 Z3030 43) 57),(R u57 (R u43 Z3030 43) 57)⟩,Z4990⟩⟩,⟨⟨⟨Z141,(R (R Z5304 u86 86) u120 120),Z141,Z141⟩,⟨(R u117 Z1064 117),(R Z6783 u28 28),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u121 Z2119 121),Z7185,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3608,Z7720,Z3608,Z3608⟩⟩,⟨⟨(R u71 Z362 71),Z5514,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z6885,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R Z2452 u107 107),Z7282,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨(R Z4330 u91 91),Z7831,(R Z4330 u91 91),(R Z4330 u91 91)⟩⟩,⟨⟨Z628,(R Z5687 u114 114),Z628,Z628⟩,⟨Z1718,(R Z6980 u116 116),Z1718,Z1718⟩,⟨(R u118 (R u117 Z2751 117) 118),(R Z7448 u28 28),(R u118 (R u117 Z2751 117) 118),(R u118 (R u117 Z2751 117) 118)⟩,Z4655⟩,⟨⟨Z799,Z5852,Z799,Z799⟩,⟨(R Z1897 u53 53),Z7075,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z3231,(R Z7578 u28 28),Z3231,Z3231⟩,Z5020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5211 u86 86) u91 91) u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z851 65),Z6722,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1995 7),Z7106,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3353,Z7618,Z3353,Z3353⟩⟩,⟨⟨Z267,(R (R Z5440 u91 91) u120 120),Z267,Z267⟩,⟨(R u71 Z1158 71),Z6815,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u108 Z2285 108),Z7214,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3690,(R (R Z7752 u28 28) u116 116),Z3690,Z3690⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z5574 u114 114) u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1579,(R Z6907 u28 28),Z1579,Z1579⟩,⟨(R u121 Z2548 121),Z7314,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z4423⟩,⟨⟨Z680,(R Z5737 u102 102),Z680,Z680⟩,⟨Z1771,Z7011,Z1771,Z1771⟩,⟨Z2868,(R Z7481 u116 116),Z2868,Z2868⟩,Z4730⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5247 u86 86) u102 102),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z944 84),Z6748,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z2033,(R Z7132 u28 28),Z2033,Z2033⟩,⟨Z3443,(R Z7645 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z317 7),(R Z5465 u91 91),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1206,(R Z6843 u28 28),Z1206,Z1206⟩,⟨(R (R Z2344 u110 110) u125 125),Z7242,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3854,Z7776,Z3854,Z3854⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z5611 u114 114),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z6926,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2655,Z7372,Z2655,Z2655⟩,Z4506⟩,⟨⟨(R u7 Z722 7),Z5772,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1819,(R Z7043 u28 28),Z1819,Z1819⟩,⟨(R u121 Z2955 121),Z7513,(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4966⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5275 u86 86),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R u84 Z1019 84) u116 116),Z6765,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R (R Z2079 u102 102) u120 120),Z7162,(R (R Z2079 u102 102) u120 120),(R (R Z2079 u102 102) u120 120)⟩,⟨Z3506,Z7698,Z3506,Z3506⟩⟩,⟨⟨Z334,(R Z5493 u91 91),Z334,Z334⟩,⟨(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),Z6864,(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2425,Z7266,Z2425,Z2425⟩,⟨(R Z4216 u86 86),(R Z7806 u116 116),(R Z4216 u86 86),(R Z4216 u86 86)⟩⟩,⟨⟨(R (R (R (R u12 Z569 12) u28 28) u44 44) u140 140),(R Z5641 u114 114),(R (R (R (R u12 Z569 12) u28 28) u44 44) u140 140),(R (R (R (R u12 Z569 12) u28 28) u44 44) u140 140)⟩,⟨(R u1 Z1672 1),Z6954,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2674,(R Z7421 u116 116),Z2674,Z2674⟩,Z4584⟩,⟨⟨(R u12 Z765 12),(R Z5827 u114 114),(R u12 Z765 12),(R u12 Z765 12)⟩,⟨(R u108 Z1853 108),Z7061,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u57 (R u43 Z3034 43) 57),Z7541,(R u57 (R u43 Z3034 43) 57),(R u57 (R u43 Z3034 43) 57)⟩,(R Z4996 u114 114)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z5419 u91 91),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1079,Z6787,Z1079,Z1079⟩,⟨Z2136,(R Z7192 u28 28),Z2136,Z2136⟩,⟨Z3613,(R Z7725 u116 116),Z3613,Z3613⟩⟩,⟨⟨(R u71 Z366 71),(R Z5526 u114 114),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1490,Z6889,Z1490,Z1490⟩,⟨(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176),(R Z7290 u116 116),(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176),(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176)⟩,⟨(R Z4342 u91 91),(R Z7846 u116 116),(R Z4342 u91 91),(R Z4342 u91 91)⟩⟩,⟨⟨Z635,(R Z5696 u114 114),Z635,Z635⟩,⟨Z1729,Z6986,Z1729,Z1729⟩,⟨(R u117 Z2764 117),(R Z7459 u116 116),(R u117 Z2764 117),(R u117 Z2764 117)⟩,Z4672⟩,⟨⟨(R Z806 u76 76),(R (R Z5860 u114 114) u120 120),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R Z1919 u102 102),(R Z7080 u116 116),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z3254,(R Z7590 u28 28),Z3254,Z3254⟩,Z5035⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5041,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z811,Z5868,Z811,Z811⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z7089,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7596 u28 28),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5426 u91 91),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1129,Z6795,Z1129,Z1129⟩,⟨(R u108 Z2164 108),Z7197,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3642,(R Z7738 u28 28),Z3642,Z3642⟩⟩,⟨⟨Z386,(R Z5541 u102 102),Z386,Z386⟩,⟨(R Z1499 u125 125),Z6894,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u108 Z2485 108),Z7296,(R u108 Z2485 108),(R u108 Z2485 108)⟩,(R (R Z4359 u91 91) u120 120)⟩,⟨⟨Z650,(R Z5706 u120 120),Z650,Z650⟩,⟨Z1753,(R Z6993 u28 28),Z1753,Z1753⟩,⟨Z2832,(R Z7466 u116 116),Z2832,Z2832⟩,(R Z4688 u114 114)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z5219 u86 86) u91 91) u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z864,Z6731,Z864,Z864⟩,⟨(R u71 Z2012 71),(R Z7116 u116 116),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3375,(R Z7625 u116 116),Z3375,Z3375⟩⟩,⟨⟨Z284,(R Z5446 u91 91),Z284,Z284⟩,⟨(R u71 Z1169 71),Z6822,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u108 (R (R Z2293 u76 76) u107 107) 108),Z7221,(R u108 (R (R Z2293 u76 76) u107 107) 108),(R u108 (R (R Z2293 u76 76) u107 107) 108)⟩,⟨Z3754,(R Z7760 u28 28),Z3754,Z3754⟩⟩,⟨⟨Z440,(R Z5584 u120 120),Z440,Z440⟩,⟨Z1589,(R Z6915 u116 116),Z1589,Z1589⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),Z7334,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,Z4450⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z5745 u102 102),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1788,Z7022,Z1788,Z1788⟩,⟨Z2888,(R Z7491 u28 28),Z2888,Z2888⟩,(R (R Z4931 u86 86) u114 114)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5256 u86 86),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z998 84),Z6753,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z2044,Z7140,Z2044,Z2044⟩,⟨Z3469,Z7661,Z3469,Z3469⟩⟩,⟨⟨(R u71 Z322 71),(R Z5471 u91 91),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1235,Z6849,Z1235,Z1235⟩,⟨(R u43 Z2402 43),(R Z7249 u28 28),(R u43 Z2402 43),(R u43 Z2402 43)⟩,⟨(R Z4056 u86 86),Z7782,(R Z4056 u86 86),(R Z4056 u86 86)⟩⟩,⟨⟨(R u12 Z499 12),Z5625,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1638,Z6939,Z1638,Z1638⟩,⟨(R Z2660 u116 116),(R Z7386 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,(R (R Z4532 u102 102) u114 114)⟩,⟨⟨(R u71 Z739 71),Z5782,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1828,Z7050,Z1828,Z1828⟩,⟨(R u121 Z2963 121),(R Z7520 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4981⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5292 u86 86) u114 114),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1025,Z6773,Z1025,Z1025⟩,⟨(R u57 (R u43 Z2086 43) 57),Z7173,(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨Z3524,Z7707,Z3524,Z3524⟩⟩,⟨⟨(R u7 Z339 7),(R Z5502 u91 91),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u84 Z1438 84),Z6871,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2437,Z7273,Z2437,Z2437⟩,⟨(R (R Z4243 u86 86) u120 120),Z7820,(R (R Z4243 u86 86) u120 120),(R (R Z4243 u86 86) u120 120)⟩⟩,⟨⟨Z615,(R Z5655 u102 102),Z615,Z615⟩,⟨(R u65 Z1698 65),(R Z6961 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2688 u20 20),Z7439,(R Z2688 u20 20),(R Z2688 u20 20)⟩,Z4632⟩,⟨⟨(R u12 Z776 12),Z5837,(R u12 Z776 12),(R u12 Z776 12)⟩,⟨(R Z1867 u116 116),Z7068,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z3071,Z7552,Z3071,Z3071⟩,(R (R Z5009 u102 102) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5048 u120 120),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u1 Z821 1),Z6715,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u7 Z1981 7),Z7095,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3319,Z7604,Z3319,Z3319⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5431 u91 91),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1139 7),Z6803,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u43 Z2204 43),Z7203,(R u43 Z2204 43),(R u43 Z2204 43)⟩,⟨Z3661,(R Z7743 u28 28),Z3661,Z3661⟩⟩,⟨⟨(R u1 Z398 1),Z5564,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1556,(R Z6899 u116 116),Z1556,Z1556⟩,⟨(R (R Z2504 u110 110) u128 128),Z7300,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,(R Z4366 u91 91)⟩,⟨⟨Z654,(R Z5725 u102 102),Z654,Z654⟩,⟨(R Z1762 u114 114),(R Z6998 u28 28),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨Z2850,(R Z7472 u116 116),Z2850,Z2850⟩,Z4703⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5235 u86 86),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z887 u20 20),(R Z6738 u28 28),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u71 Z2019 71),Z7123,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3382,(R Z7633 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R (R Z5451 u91 91) u120 120),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R u71 Z1175 71),Z6832,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z7226,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3799,(R Z7767 u28 28),Z3799,Z3799⟩⟩,⟨⟨(R u26 (R u12 Z456 12) 26),Z5597,(R u26 (R u12 Z456 12) 26),(R u26 (R u12 Z456 12) 26)⟩,⟨(R Z1601 u91 91),Z6919,(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨Z2619,(R Z7356 u28 28),Z2619,Z2619⟩,Z4474⟩,⟨⟨(R u7 Z707 7),Z5761,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1803,Z7030,Z1803,Z1803⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),Z7503,(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩,(R Z4953 u91 91)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5263 u86 86) u102 102),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1004 84),Z6757,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z2054,Z7153,Z2054,Z2054⟩,⟨Z3475,(R Z7676 u116 116),Z3475,Z3475⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z5485 u91 91) u120 120),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u57 Z1248 57),(R Z6854 u116 116),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u43 Z2407 43),(R Z7254 u28 28),(R u43 Z2407 43),(R u43 Z2407 43)⟩,⟨Z4092,(R Z7789 u116 116),Z4092,Z4092⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z5630,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z6944 u116 116),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R Z2664 u116 116),Z7405,(R Z2664 u116 116),(R Z2664 u116 116)⟩,(R Z4548 u102 102)⟩,⟨⟨(R u71 Z746 71),(R Z5817 u114 114),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1837,Z7054,Z1837,Z1837⟩,⟨(R u57 (R u43 Z3021 43) 57),(R Z7525 u28 28),(R u57 (R u43 Z3021 43) 57),(R u57 (R u43 Z3021 43) 57)⟩,Z4986⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5297 u86 86),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1047 u53 53),Z6779,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R u57 (R u43 Z2099 43) 57),Z7180,(R u57 (R u43 Z2099 43) 57),(R u57 (R u43 Z2099 43) 57)⟩,⟨Z3550,Z7713,Z3550,Z3550⟩⟩,⟨⟨(R u7 Z343 7),Z5509,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1464,(R Z6876 u116 116),Z1464,Z1464⟩,⟨(R Z2449 u107 107),Z7278,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨(R Z4318 u91 91),(R Z7825 u116 116),(R Z4318 u91 91),(R Z4318 u91 91)⟩⟩,⟨⟨Z623,(R Z5666 u114 114),Z623,Z623⟩,⟨Z1706,Z6975,Z1706,Z1706⟩,⟨(R u118 (R u117 Z2746 117) 118),(R Z7445 u28 28),(R u118 (R u117 Z2746 117) 118),(R u118 (R u117 Z2746 117) 118)⟩,Z4648⟩,⟨⟨Z788,Z5846,Z788,Z788⟩,⟨Z1893,(R Z7072 u28 28),Z1893,Z1893⟩,⟨(R u108 Z3107 108),(R Z7559 u116 116),(R u108 Z3107 108),(R u108 Z3107 108)⟩,Z5016⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5056,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z845 65),Z6719,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1990 7),Z7101,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3326,Z7613,Z3326,Z3326⟩⟩,⟨⟨Z261,(R Z5436 u91 91),Z261,Z261⟩,⟨(R u7 Z1146 7),Z6811,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u108 Z2279 108),Z7209,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3668,(R Z7748 u28 28),Z3668,Z3668⟩⟩,⟨⟨(R u65 Z421 65),Z5570,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1574,Z6904,Z1574,Z1574⟩,⟨(R u57 Z2521 57),Z7308,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z4414⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z5731 u102 102),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1766,(R Z7007 u116 116),Z1766,Z1766⟩,⟨(R u117 Z2864 117),(R Z7477 u116 116),(R u117 Z2864 117),(R u117 Z2864 117)⟩,(R Z4723 u120 120)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5240 u86 86),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z940 u20 20),Z6743,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2030,(R Z7129 u28 28),Z2030,Z2030⟩,⟨Z3388,Z7638,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z5456 u91 91) u102 102),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1202,(R Z6840 u28 28),Z1202,Z1202⟩,⟨Z2334,Z7235,Z2334,Z2334⟩,⟨Z3823,Z7771,Z3823,Z3823⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z5606 u102 102),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R Z1605 u91 91),Z6923,(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R Z2634 u179 179),Z7364,(R Z2634 u179 179),(R Z2634 u179 179)⟩,(R Z4491 u114 114)⟩,⟨⟨(R u7 Z716 7),Z5766,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1816 u107 107),Z7040,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u57 Z2945 57),Z7509,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4963 u91 91) u120 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5269 u86 86),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1013 84),(R Z6762 u116 116),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z2074,Z7158,Z2074,Z2074⟩,⟨Z3500,(R Z7691 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u71 Z331 71),(R Z5489 u91 91),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),Z6860,(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u43 Z2413 43),Z7262,(R u43 Z2413 43),(R u43 Z2413 43)⟩,⟨(R (R Z4196 u86 86) u91 91),Z7800,(R (R Z4196 u86 86) u91 91),(R (R Z4196 u86 86) u91 91)⟩⟩,⟨⟨(R u12 Z548 12),(R Z5635 u120 120),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1659,(R Z6949 u28 28),Z1659,Z1659⟩,⟨Z2669,Z7416,Z2669,Z2669⟩,Z4570⟩,⟨⟨Z754,Z5822,Z754,Z754⟩,⟨Z1848,(R Z7058 u28 28),Z1848,Z1848⟩,⟨(R u57 Z3031 57),Z7536,(R u57 Z3031 57),(R u57 Z3031 57)⟩,Z4992⟩⟩,⟨⟨⟨(R u12 Z156 12),(R Z5305 u86 86),(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R u117 Z1067 117),Z6784,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u121 Z2126 121),Z7188,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3609,(R Z7721 u116 116),Z3609,Z3609⟩⟩,⟨⟨(R u71 Z363 71),(R Z5515 u114 114),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1484,Z6886,Z1484,Z1484⟩,⟨(R Z2453 u107 107),Z7284,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨(R Z4332 u91 91),Z7834,(R Z4332 u91 91),(R Z4332 u91 91)⟩⟩,⟨⟨Z629,(R Z5690 u120 120),Z629,Z629⟩,⟨Z1723,(R Z6982 u28 28),Z1723,Z1723⟩,⟨(R u118 (R u117 Z2755 117) 118),(R (R Z7451 u28 28) u116 116),(R u118 (R u117 Z2755 117) 118),(R u118 (R u117 Z2755 117) 118)⟩,Z4666⟩,⟨⟨Z800,(R (R Z5854 u114 114) u120 120),Z800,Z800⟩,⟨(R u117 Z1909 117),Z7076,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R (R (R Z3232 u61 61) u64 64) u191 191),Z7582,(R (R (R Z3232 u61 61) u64 64) u191 191),(R (R (R Z3232 u61 61) u64 64) u191 191)⟩,Z5029⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5212 u86 86) u91 91),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z853 65),Z6724,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1996 7),Z7107,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3357,Z7620,Z3357,Z3357⟩⟩,⟨⟨Z268,(R Z5441 u91 91),Z268,Z268⟩,⟨(R u71 Z1161 71),Z6817,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u108 (R Z2289 u107 107) 108),Z7215,(R u108 (R Z2289 u107 107) 108),(R u108 (R Z2289 u107 107) 108)⟩,⟨Z3691,(R Z7753 u28 28),Z3691,Z3691⟩⟩,⟨⟨(R u65 Z428 65),(R Z5575 u114 114),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1581,Z6909,Z1581,Z1581⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7320,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z4424⟩,⟨⟨Z683,(R (R Z5738 u102 102) u114 114),Z683,Z683⟩,⟨(R u43 Z1773 43),Z7013,(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨Z2869,Z7482,Z2869,Z2869⟩,Z4732⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5248 u86 86),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z947 84),Z6749,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z2036,(R Z7134 u28 28),Z2036,Z2036⟩,⟨Z3445,(R Z7646 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u71 Z318 71),(R Z5466 u91 91),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1207 u20 20),(R Z6845 u28 28),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R Z2345 u110 110) u125 125),Z7243,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3866,Z7777,Z3866,Z3866⟩⟩,⟨⟨(R Z491 u90 90),Z5612,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z6930 u116 116),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2656,(R Z7375 u116 116),Z2656,Z2656⟩,Z4507⟩,⟨⟨(R u7 Z723 7),(R Z5777 u114 114),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1821,Z7044,Z1821,Z1821⟩,⟨(R u121 Z2956 121),Z7514,(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4967⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5276 u86 86),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R u84 Z1020 84) u116 116),Z6766,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R (R Z2080 u102 102) u120 120),Z7164,(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨Z3517,Z7699,Z3517,Z3517⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z5497 u91 91) u114 114),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1358,Z6866,Z1358,Z1358⟩,⟨Z2429,Z7267,Z2429,Z2429⟩,⟨(R Z4224 u86 86),Z7809,(R Z4224 u86 86),(R Z4224 u86 86)⟩⟩,⟨⟨(R (R (R (R u12 Z571 12) u28 28) u44 44) u140 140),(R Z5642 u114 114),(R (R (R (R u12 Z571 12) u28 28) u44 44) u140 140),(R (R (R (R u12 Z571 12) u28 28) u44 44) u140 140)⟩,⟨(R u65 Z1689 65),Z6956,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2677,Z7427,Z2677,Z2677⟩,Z4586⟩,⟨⟨Z768,(R Z5829 u120 120),Z768,Z768⟩,⟨(R u108 Z1855 108),Z7062,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u121 Z3045 121),(R Z7544 u116 116),(R u121 Z3045 121),(R u121 Z3045 121)⟩,Z4997⟩⟩,⟨⟨⟨(R u84 Z186 84),(R (R Z5420 u91 91) u102 102),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1082,Z6788,Z1082,Z1082⟩,⟨(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170),Z7193,(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170)⟩,⟨Z3632,(R Z7733 u28 28),Z3632,Z3632⟩⟩,⟨⟨(R u71 Z367 71),Z5530,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1495 u94 94) u125 125),Z6890,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176),(R Z7292 u116 116),(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176),(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176)⟩,⟨(R Z4344 u91 91),(R Z7848 u116 116),(R Z4344 u91 91),(R Z4344 u91 91)⟩⟩,⟨⟨Z641,(R Z5697 u114 114),Z641,Z641⟩,⟨Z1734,Z6987,Z1734,Z1734⟩,⟨(R (R u117 Z2771 117) u125 125),Z7461,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,(R Z4676 u114 114)⟩,⟨⟨(R Z807 u76 76),(R (R Z5861 u114 114) u120 120),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1925,Z7082,Z1925,Z1925⟩,⟨Z3256,(R Z7591 u28 28),Z3256,Z3256⟩,(R Z5036 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5042 u114 114),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z814 1),(R Z5872 u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z7090,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R (R Z3261 u125 125) u128 128),Z7598,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5428 u91 91) u120 120),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1132 7),(R Z6796 u28 28),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u108 Z2166 108),Z7199,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3644,(R (R Z7739 u28 28) u116 116),Z3644,Z3644⟩⟩,⟨⟨Z387,Z5546,Z387,Z387⟩,⟨Z1553,Z6895,Z1553,Z1553⟩,⟨(R u108 Z2487 108),(R Z7297 u28 28),(R u108 Z2487 108),(R u108 Z2487 108)⟩,(R (R Z4360 u91 91) u120 120)⟩,⟨⟨Z651,Z5707,Z651,Z651⟩,⟨(R (R Z1759 u102 102) u114 114),(R Z6994 u28 28),(R (R Z1759 u102 102) u114 114),(R (R Z1759 u102 102) u114 114)⟩,⟨Z2833,Z7468,Z2833,Z2833⟩,(R Z4699 u120 120)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z5220 u86 86) u91 91),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u26 Z869 26),Z6732,(R u26 Z869 26),(R u26 Z869 26)⟩,⟨(R u71 Z2013 71),Z7119,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3376,Z7626,Z3376,Z3376⟩⟩,⟨⟨(R Z294 u86 86),(R Z5447 u91 91),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u71 Z1171 71),Z6823,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2295,Z7222,Z2295,Z2295⟩,⟨Z3756,(R (R Z7761 u28 28) u116 116),Z3756,Z3756⟩⟩,⟨⟨(R u26 Z446 26),Z5586,(R u26 Z446 26),(R u26 Z446 26)⟩,⟨Z1594,Z6916,Z1594,Z1594⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z7337,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,Z4462⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z5750 u102 102) u120 120),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1792,Z7024,Z1792,Z1792⟩,⟨Z2897,Z7495,Z2897,Z2897⟩,(R (R Z4934 u86 86) u120 120)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5257 u86 86),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z999 84),(R Z6754 u28 28),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z2047,Z7146,Z2047,Z2047⟩,⟨Z3470,Z7667,Z3470,Z3470⟩⟩,⟨⟨(R u71 Z324 71),(R Z5472 u91 91),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z6850,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2403,(R Z7250 u28 28),Z2403,Z2403⟩,⟨(R Z4064 u91 91),Z7784,(R Z4064 u91 91),(R Z4064 u91 91)⟩⟩,⟨⟨(R u43 (R u12 Z500 12) 43),(R Z5626 u114 114),(R u43 (R u12 Z500 12) 43),(R u43 (R u12 Z500 12) 43)⟩,⟨Z1640,Z6940,Z1640,Z1640⟩,⟨(R Z2661 u116 116),(R Z7390 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,(R Z4535 u102 102)⟩,⟨⟨(R u71 Z740 71),(R Z5786 u120 120),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1830,(R Z7051 u116 116),Z1830,Z1830⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7522 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,Z4983⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5293 u86 86),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1028,Z6774,Z1028,Z1028⟩,⟨(R u57 Z2089 57),Z7175,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3545,Z7709,Z3545,Z3545⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z5506 u91 91) u120 120),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),(R Z6872 u116 116),(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,⟨Z2441,Z7275,Z2441,Z2441⟩,⟨(R Z4246 u86 86),(R Z7821 u116 116),(R Z4246 u86 86),(R Z4246 u86 86)⟩⟩,⟨⟨Z618,(R (R Z5657 u102 102) u114 114),Z618,Z618⟩,⟨(R u65 Z1700 65),Z6965,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2689 u20 20),(R Z7442 u116 116),(R Z2689 u20 20),(R Z2689 u20 20)⟩,(R Z4640 u120 120)⟩,⟨⟨(R u12 Z777 12),(R Z5841 u114 114),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1871,Z7069,Z1871,Z1871⟩,⟨(R (R (R (R Z3092 u44 44) u58 58) u64 64) u188 188),Z7554,(R (R (R (R Z3092 u44 44) u58 58) u64 64) u188 188),(R (R (R (R Z3092 u44 44) u58 58) u64 64) u188 188)⟩,(R Z5010 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z5049,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u1 Z823 1),Z6716,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1984 7),Z7096,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3321,Z7606,Z3321,Z3321⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5432 u91 91) u102 102),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1141 7),Z6806,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u43 Z2207 43),Z7204,(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨Z3663,(R Z7745 u28 28),Z3663,Z3663⟩⟩,⟨⟨(R u1 Z405 1),(R Z5566 u114 114),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1557,Z6900,Z1557,Z1557⟩,⟨Z2507,Z7301,Z2507,Z2507⟩,Z4376⟩,⟨⟨Z657,(R (R Z5726 u102 102) u114 114),Z657,Z657⟩,⟨(R (R Z1763 u102 102) u114 114),(R (R Z6999 u28 28) u116 116),(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨(R Z2851 u53 53),Z7473,(R Z2851 u53 53),(R Z2851 u53 53)⟩,Z4704⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5236 u86 86) u102 102),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R Z915 u86 86) u90 90) u114 114),Z6739,(R (R (R Z915 u86 86) u90 90) u114 114),(R (R (R Z915 u86 86) u90 90) u114 114)⟩,⟨(R u71 Z2021 71),(R Z7126 u116 116),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3384,Z7634,Z3384,Z3384⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z5452 u91 91),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1182,Z6833,Z1182,Z1182⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z7227,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3800,(R (R Z7768 u28 28) u116 116),Z3800,Z3800⟩⟩,⟨⟨(R u26 Z459 26),(R Z5598 u102 102),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R Z1602 u91 91),Z6920,(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨Z2620,(R Z7357 u28 28),Z2620,Z2620⟩,Z4476⟩,⟨⟨(R u7 Z710 7),(R Z5762 u114 114),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1813 u107 107),Z7037,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R (R (R Z2904 u54 54) u64 64) u184 184),Z7504,(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R (R Z2904 u54 54) u64 64) u184 184)⟩,(R Z4954 u91 91)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z5265 u86 86) u102 102) u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1007 84),Z6758,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z2055,Z7155,Z2055,Z2055⟩,⟨Z3489,Z7677,Z3489,Z3489⟩⟩,⟨⟨(R u71 Z328 71),(R Z5486 u91 91),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1279 121),Z6856,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u43 Z2408 43),(R (R Z7255 u28 28) u116 116),(R u43 Z2408 43),(R u43 Z2408 43)⟩,⟨(R Z4100 u114 114),(R Z7794 u116 116),(R Z4100 u114 114),(R Z4100 u114 114)⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),Z5631,(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨(R (R Z1656 u94 94) u128 128),Z6946,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2665,Z7406,Z2665,Z2665⟩,Z4560⟩,⟨⟨(R u71 Z748 71),Z5818,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1839 u44 44) u164 164),Z7055,(R (R Z1839 u44 44) u164 164),(R (R Z1839 u44 44) u164 164)⟩,⟨(R u57 Z3022 57),(R Z7526 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4988 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5298 u86 86) u114 114),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1048 u53 53),Z6780,(R Z1048 u53 53),(R Z1048 u53 53)⟩,⟨(R u121 Z2115 121),Z7182,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3551,(R Z7716 u116 116),Z3551,Z3551⟩⟩,⟨⟨(R u7 Z344 7),(R Z5510 u102 102),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z6881 u116 116),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R Z2450 u107 107),Z7280,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨(R Z4322 u91 91),Z7826,(R Z4322 u91 91),(R Z4322 u91 91)⟩⟩,⟨⟨Z625,(R Z5684 u120 120),Z625,Z625⟩,⟨Z1712,Z6976,Z1712,Z1712⟩,⟨(R u118 (R u117 Z2748 117) 118),(R Z7446 u28 28),(R u118 (R u117 Z2748 117) 118),(R u118 (R u117 Z2748 117) 118)⟩,(R Z4651 u114 114)⟩,⟨⟨Z794,(R Z5850 u120 120),Z794,Z794⟩,⟨(R Z1894 u53 53),Z7073,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),(R Z7568 u28 28),(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩,(R Z5018 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5209 u86 86) u91 91),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z847 65),Z6720,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1992 7),Z7102,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3351,Z7615,Z3351,Z3351⟩⟩,⟨⟨Z263,(R (R Z5437 u91 91) u114 114),Z263,Z263⟩,⟨(R u7 Z1148 7),Z6812,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u108 Z2280 108),Z7210,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3670,(R Z7749 u28 28),Z3670,Z3670⟩⟩,⟨⟨(R u65 Z422 65),Z5571,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1577,Z6905,Z1577,Z1577⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7309,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z4416⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R (R Z5732 u102 102) u114 114),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1768,Z7009,Z1768,Z1768⟩,⟨(R u117 Z2865 117),Z7478,(R u117 Z2865 117),(R u117 Z2865 117)⟩,(R Z4724 u120 120)⟩⟩,⟨⟨⟨Z35,(R (R Z5241 u86 86) u114 114),Z35,Z35⟩,⟨(R Z942 u20 20),Z6745,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z2031,(R Z7130 u28 28),Z2031,Z2031⟩,⟨Z3390,(R Z7641 u116 116),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z5462 u91 91) u102 102),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1203 u20 20),(R Z6841 u28 28),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2336,(R Z7238 u28 28),Z2336,Z2336⟩,⟨Z3824,Z7773,Z3824,Z3824⟩⟩,⟨⟨(R Z488 u76 76),(R Z5607 u102 102),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1606,Z6924,Z1606,Z1606⟩,⟨Z2651,Z7367,Z2651,Z2651⟩,Z4494⟩,⟨⟨(R u7 Z719 7),Z5767,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1817 u107 107),Z7041,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u57 Z2946 57),(R Z7510 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4964 u91 91)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5270 u86 86),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1017 84),Z6763,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R Z2077 u102 102) u120 120),Z7160,(R (R Z2077 u102 102) u120 120),(R (R Z2077 u102 102) u120 120)⟩,⟨Z3501,(R Z7692 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z5491 u91 91) u120 120),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),(R Z6861 u116 116),(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u43 Z2418 43),(R Z7263 u116 116),(R u43 Z2418 43),(R u43 Z2418 43)⟩,⟨(R (R Z4211 u86 86) u102 102),(R Z7801 u116 116),(R (R Z4211 u86 86) u102 102),(R (R Z4211 u86 86) u102 102)⟩⟩,⟨⟨(R u12 Z551 12),Z5636,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u1 Z1663 1),Z6950,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2671,Z7417,Z2671,Z2671⟩,Z4581⟩,⟨⟨Z758,(R Z5823 u114 114),Z758,Z758⟩,⟨(R u108 Z1849 108),Z7059,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u57 (R u43 Z3032 43) 57),(R Z7537 u116 116),(R u57 (R u43 Z3032 43) 57),(R u57 (R u43 Z3032 43) 57)⟩,Z4994⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z5310 u86 86) u120 120),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1070 u86 86),Z6785,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u121 Z2128 121),Z7189,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3610,Z7722,Z3610,Z3610⟩⟩,⟨⟨(R u71 Z364 71),Z5516,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1485,Z6887,Z1485,Z1485⟩,⟨Z2454,(R Z7285 u116 116),Z2454,Z2454⟩,⟨(R Z4338 u91 91),(R Z7835 u116 116),(R Z4338 u91 91),(R Z4338 u91 91)⟩⟩,⟨⟨Z631,(R Z5693 u114 114),Z631,Z631⟩,⟨Z1724,Z6983,Z1724,Z1724⟩,⟨(R u117 Z2757 117),Z7455,(R u117 Z2757 117),(R u117 Z2757 117)⟩,Z4668⟩,⟨⟨Z804,(R Z5855 u114 114),Z804,Z804⟩,⟨(R u117 Z1911 117),Z7077,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R (R (R Z3233 u61 61) u64 64) u191 191),(R Z7588 u28 28),(R (R (R Z3233 u61 61) u64 64) u191 191),(R (R (R Z3233 u61 61) u64 64) u191 191)⟩,(R Z5033 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5214 u86 86) u91 91),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z854 65),Z6725,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1997 7),Z7109,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3359,(R Z7621 u116 116),Z3359,Z3359⟩⟩,⟨⟨Z269,(R Z5442 u91 91),Z269,Z269⟩,⟨(R u71 Z1163 71),Z6818,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u108 (R (R Z2290 u76 76) u107 107) 108),Z7216,(R u108 (R (R Z2290 u76 76) u107 107) 108),(R u108 (R (R Z2290 u76 76) u107 107) 108)⟩,⟨Z3692,(R Z7754 u28 28),Z3692,Z3692⟩⟩,⟨⟨(R u65 Z430 65),(R Z5576 u114 114),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1582,Z6910,Z1582,Z1582⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7322 u28 28),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z4430⟩,⟨⟨Z689,(R (R (R Z5740 u102 102) u114 114) u120 120),Z689,Z689⟩,⟨(R u43 Z1776 43),(R Z7014 u116 116),(R u43 Z1776 43),(R u43 Z1776 43)⟩,⟨(R Z2876 u120 120),(R Z7486 u116 116),(R Z2876 u120 120),(R Z2876 u120 120)⟩,(R Z4924 u86 86)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5251 u86 86),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z950 84),Z6750,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z2038,(R (R Z7135 u28 28) u116 116),Z2038,Z2038⟩,⟨Z3446,(R Z7647 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z5467 u91 91) u114 114),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u84 Z1213 84),(R (R Z6846 u28 28) u116 116),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7246 u116 116),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3868,Z7779,Z3868,Z3868⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z5614 u120 120),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z6934,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨Z2657,Z7377,Z2657,Z2657⟩,Z4510⟩,⟨⟨(R u7 Z725 7),(R Z5778 u114 114),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1822,Z7046,Z1822,Z1822⟩,⟨(R u121 Z2957 121),Z7516,(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4977⟩⟩,⟨⟨⟨Z87,(R (R Z5286 u86 86) u114 114),Z87,Z87⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z6769 u28 28),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R Z2081 u120 120),(R Z7165 u116 116),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3519,(R Z7703 u116 116),Z3519,Z3519⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z5498 u91 91) u114 114),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1363 u28 28) u155 155),(R Z6867 u116 116),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨Z2430,Z7269,Z2430,Z2430⟩,⟨(R Z4227 u86 86),(R Z7810 u116 116),(R Z4227 u86 86),(R Z4227 u86 86)⟩⟩,⟨⟨(R (R (R (R u12 Z572 12) u28 28) u44 44) u140 140),Z5646,(R (R (R (R u12 Z572 12) u28 28) u44 44) u140 140),(R (R (R (R u12 Z572 12) u28 28) u44 44) u140 140)⟩,⟨(R u65 Z1692 65),(R Z6957 u116 116),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2678,Z7428,Z2678,Z2678⟩,Z4624⟩,⟨⟨(R u12 Z770 12),Z5831,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1857,Z7063,Z1857,Z1857⟩,⟨(R u121 Z3046 121),Z7546,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4999 u120 120)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z5423 u91 91),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1088,Z6790,Z1088,Z1088⟩,⟨(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170),Z7194,(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170)⟩,⟨Z3633,(R Z7734 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R u71 Z368 71),Z5531,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z6891 u28 28),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),Z7293,(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩,⟨(R (R Z4348 u91 91) u114 114),(R Z7852 u116 116),(R (R Z4348 u91 91) u114 114),(R (R Z4348 u91 91) u114 114)⟩⟩,⟨⟨Z646,(R Z5699 u120 120),Z646,Z646⟩,⟨Z1735,(R Z6990 u116 116),Z1735,Z1735⟩,⟨Z2825,Z7462,Z2825,Z2825⟩,(R (R Z4683 u114 114) u120 120)⟩,⟨⟨Z808,(R Z5862 u114 114),Z808,Z808⟩,⟨Z1928,Z7083,Z1928,Z1928⟩,⟨Z3257,(R Z7592 u28 28),Z3257,Z3257⟩,Z5037⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30543 ok30543)
