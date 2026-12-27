import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s32976 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 125351439925259) (lf 90117) (lf 90117)) (node (lf 10773132750418740527108) (lf 8265060184905422045248) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 5033746499) (lf 1130511270018580522) (lf 5033746499) (lf 5033746499)) (node (lf 16175177901) (lf 909828290939273254) (lf 16175177901) (lf 16175177901))) (node (node (lf 1400971) (lf 8855464059666025971736) (lf 1400971) (lf 1400971)) (node (lf 783720904639398026) (lf 126458065109076) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 113263322349706) (lf 1130534363252768862) (lf 113263322349706) (lf 113263322349706)) (node (lf 7986667575) (lf 7305793463174249873470) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013723795) (lf 1026915279752052780) (lf 12013723795) (lf 12013723795)) (node (lf 106114751766673) (lf 1103458883646619656) (lf 106114751766673) (lf 106114751766673)) (node (lf 52232641372183) (lf 675616915288408076) (lf 52232641372183) (lf 52232641372183)) (lf 3244315)) (node (node (lf 102814874558611) (lf 8855355989767643299894) (lf 102814874558611) (lf 102814874558611)) (node (lf 12416639129) (lf 1130534358420930582) (lf 12416639129) (lf 12416639129)) (node (lf 141302345490649) (lf 999881586957221910) (lf 141302345490649) (lf 141302345490649)) (lf 918820090991050763))) (node (node (node (lf 1138823) (lf 7822122132363240767512) (lf 1138823) (lf 1138823)) (node (lf 8412526040113556504708) (lf 125357211287616) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 55531042086981) (lf 138000521101360) (lf 55531042086981) (lf 55531042086981)) (node (lf 131957436235950) (lf 972878685991010346) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 7527046286980976582794) (lf 100066027552796) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 130303739125901) (lf 1080989262411497558) (lf 130303739125901) (lf 130303739125901)) (node (lf 129756131049612) (lf 882780298318970888) (lf 129756131049612) (lf 129756131049612)) (node (lf 141303956054201) (lf 891820483728162884) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 14295670941) (lf 9150666019036560490540) (lf 14295670941) (lf 14295670941)) (node (lf 12148170899) (lf 138001058430984) (lf 12148170899) (lf 12148170899)) (node (lf 6510288981) (lf 1071957875780075532) (lf 6510288981) (lf 6510288981)) (lf 3162411)) (node (node (lf 4228128799) (lf 1080963973643976758) (lf 4228128799) (lf 4228128799)) (node (lf 32439015923739) (lf 137999849668640) (lf 32439015923739) (lf 32439015923739)) (node (lf 1035953273856082082) (lf 855777391849848864) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 98963160465419))) (node (node (node (lf 4630618117) (lf 9150422813661565763608) (lf 4630618117) (lf 4630618117)) (node (lf 11879637157) (lf 1008918473831350348) (lf 11879637157) (lf 11879637157)) (node (lf 6912860231) (lf 138004682702958) (lf 6912860231) (lf 6912860231)) (node (lf 974931) (lf 882802289357127728) (lf 974931) (lf 974931))) (node (node (lf 1695883) (lf 126454307012636) (lf 1695883) (lf 1695883)) (node (lf 7449468971) (lf 15435874394) (lf 7449468971) (lf 7449468971)) (node (lf 16040714443) (lf 7969786148149640167432) (lf 16040714443) (lf 16040714443)) (node (lf 1157561459784024256) (lf 8781650096957661364312) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 100615582834835) (lf 8412670159695316156468) (lf 100615582834835) (lf 100615582834835)) (node (lf 1499191) (lf 1130485979237498892) (lf 1499191) (lf 1499191)) (node (lf 1117015867454554264) (lf 855766396733489174) (lf 1117015867454554264) (lf 1117015867454554264)) (lf 3195211)) (node (node (lf 53330676293663) (lf 136351656640566) (lf 53330676293663) (lf 53330676293663)) (node (lf 34638576148527) (lf 1130500274499485732) (lf 34638576148527) (lf 34638576148527)) (node (lf 65428391780391) (lf 108857020432416) (lf 65428391780391) (lf 65428391780391)) (lf 12482723851))) (node (node (node (lf 1122439) (lf 954846691000483864) (lf 1122439) (lf 1122439)) (node (lf 12416589961) (lf 116555346788436) (lf 12416589961) (lf 12416589961)) (node (lf 5973254153) (lf 1103492972668338246) (lf 5973254153) (lf 5973254153)) (node (lf 2056403) (lf 999906881764573252) (lf 2056403) (lf 2056403))) (node (node (lf 3288604689) (lf 9150422824656682041388) (lf 3288604689) (lf 3288604689)) (node (lf 62126769446959) (lf 8855473108646722584676) (lf 62126769446959) (lf 62126769446959)) (node (lf 14295916739) (lf 7305793433487435923464) (lf 14295916739) (lf 14295916739)) (lf 3244301)) (node (node (lf 101715094462601) (lf 1116991671688314932) (lf 101715094462601) (lf 101715094462601)) (node (lf 105015642742935) (lf 1130534357749841932) (lf 105015642742935) (lf 105015642742935)) (node (lf 105784551419033653416149022) (lf 972878684648833046) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 9060401163)) (node (node (lf 6644097059) (lf 1080966172667232314) (lf 6644097059) (lf 6644097059)) (node (lf 1581121) (lf 138001058676774) (lf 1581121) (lf 1581121)) (node (lf 16712081639) (lf 855774094523088932) (lf 16712081639) (lf 16712081639)) (lf 123154362794070)))) (node (node (node (node (lf 286727) (lf 15301959780) (lf 286727) (lf 286727)) (node (lf 12148056227) (lf 954868681233039424) (lf 12148056227) (lf 12148056227)) (node (lf 15235326147) (lf 138000118448170) (lf 15235326147) (lf 15235326147)) (node (lf 1080994217999302828) (lf 1071957877524906022) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 80999653353768227677749252) (lf 126454038577176) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1417261) (lf 9150666041026793046100) (lf 1417261) (lf 1417261)) (node (lf 42336231399437) (lf 675614713043927048) (lf 42336231399437) (lf 42336231399437)) (node (lf 136356019617974) (lf 8191237178713918963774) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 12147957907) (lf 94565114265644) (lf 12147957907) (lf 12147957907)) (node (lf 16174817457) (lf 1130488177992351752) (lf 16174817457) (lf 16174817457)) (node (lf 4353827965996922093590) (lf 828753600296828940) (lf 4353827965996922093590) (lf 4353827965996922093590)) (lf 3211553)) (node (node (lf 837756402512576650) (lf 8265096208204882935862) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 106115288703129) (lf 1130496975293464602) (lf 106115288703129) (lf 106115288703129)) (node (lf 17181712606) (lf 828753601236353050) (lf 17181712606) (lf 17181712606)) (lf 918828891043889196))) (node (node (node (lf 1204363) (lf 7822194189957278826520) (lf 1204363) (lf 1204363)) (node (lf 10846928735012479320070) (lf 131954281152576) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 125908377247941) (lf 138001461477438) (lf 125908377247941) (lf 125908377247941)) (node (lf 131407076245678) (lf 855777393057972266) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 385035) (lf 864776896402423836) (lf 385035) (lf 385035)) (node (lf 792728653582860428) (lf 15435874390) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5436465227) (lf 828752500516749320) (lf 5436465227) (lf 5436465227)) (node (lf 2105595) (lf 972885277557784644) (lf 2105595) (lf 2105595))) (node (node (lf 954862087519273106) (lf 819754095341912116) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 12550824099) (lf 1103490769484300296) (lf 12550824099) (lf 12550824099)) (node (lf 5973385241) (lf 855760900383555596) (lf 5973385241) (lf 5973385241)) (lf 3211569)) (node (node (lf 6375596059) (lf 123157516910646) (lf 6375596059) (lf 6375596059)) (node (lf 105015911276715) (lf 16845832224) (lf 105015911276715) (lf 105015911276715)) (node (lf 55531914428452) (lf 108863999754272) (lf 55531914428452) (lf 55531914428452)) (lf 864791188308672523))) (node (node (node (lf 13221568645) (lf 9150449835259330035736) (lf 13221568645) (lf 13221568645)) (node (lf 12416589991) (lf 8855464088253328293964) (lf 12416589991) (lf 12416589991)) (node (lf 1035941177349128326) (lf 1130514569895690302) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 679987) (lf 972874282441506864) (lf 679987) (lf 679987))) (node (node (lf 1433759) (lf 131951865233436) (lf 1433759) (lf 1433759)) (node (lf 11879702699) (lf 16107044954) (lf 11879702699) (lf 11879702699)) (node (lf 1071978770998051014) (lf 909828288926007304) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 3227907)) (node (node (lf 819738705199775878) (lf 1116991671688151092) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 34638307581975) (lf 1103473177566429196) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232909905995) (lf 6493992586751244533782) (lf 52232909905995) (lf 52232909905995)) (lf 3277151)) (node (node (lf 35736342700049) (lf 7822338323837052616762) (lf 35736342700049) (lf 35736342700049)) (node (lf 11732412989545260630046) (lf 1103489671851704356) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 531485236082262054) (lf 122052099571744) (lf 531485236082262054) (lf 531485236082262054)) (lf 105560230330375))) (node (node (node (lf 1122313) (lf 1008889885857857560) (lf 1122313) (lf 1122313)) (node (lf 828759099600830600) (lf 116555346821204) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 58829979623499) (lf 1103500669249847366) (lf 58829979623499) (lf 58829979623499)) (node (lf 1728691) (lf 972886383511928902) (lf 1728691) (lf 1728691))) (node (node (lf 11879456909) (lf 105564659515436) (lf 11879456909) (lf 11879456909)) (node (lf 11215908654132681342992) (lf 15301689444) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 48384216547396) (lf 891787498379329544) (lf 48384216547396) (lf 48384216547396)) (lf 3162383)) (node (node (lf 14564139161) (lf 136351522422836) (lf 14564139161) (lf 14564139161)) (node (lf 7010591510958326464662) (lf 1130494776001740822) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15034212510) (lf 7305766419586253045782) (lf 15034212510) (lf 15034212510)) (lf 702645114081869848)) (node (node (lf 11476967587) (lf 9150611983537613340730) (lf 11476967587) (lf 11476967587)) (node (lf 35738289045536) (lf 1103490771497566246) (lf 35738289045536) (lf 35738289045536)) (node (lf 2040037) (lf 7969876235535350530084) (lf 2040037) (lf 2040037)) (lf 704523)))) (node (node (node (node (lf 548883) (lf 131948912394247) (lf 548883) (lf 548883)) (node (lf 12148121765) (lf 1008911876090445888) (lf 12148121765) (lf 12148121765)) (node (lf 14161633475) (lf 134702523875376) (lf 14161633475) (lf 14161633475)) (node (lf 62129856929839) (lf 7969876236634862157862) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 112710479126669) (lf 131951596797976) (lf 112710479126669) (lf 112710479126669)) (node (lf 26941055082509) (lf 136347495645270) (lf 26941055082509) (lf 26941055082509)) (node (lf 42336164282380) (lf 7231799291609604079624) (lf 42336164282380) (lf 42336164282380)) (node (lf 8121139288) (lf 8191246185913173721150) (lf 8121139288) (lf 8121139288))) (node (node (lf 14295670931) (lf 9150593961442522431532) (lf 14295670931) (lf 14295670931)) (node (lf 3691421747) (lf 1130493675550572552) (lf 3691421747) (lf 3691421747)) (node (lf 66526426882133) (lf 7969786150348663422988) (lf 66526426882133) (lf 66526426882133)) (lf 3195173)) (node (node (lf 17594132414476) (lf 8855392018564662329398) (lf 17594132414476) (lf 17594132414476)) (node (lf 12953526425) (lf 1130511268944838682) (lf 12953526425) (lf 12953526425)) (node (lf 7181475939) (lf 891813891624452122) (lf 7181475939) (lf 7181475939)) (lf 94567328989228))) (node (node (node (lf 1597587) (lf 94568200896536) (lf 1597587) (lf 1597587)) (node (lf 88859811120685952352403462) (lf 9150539935839179931724) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1026937276964839618) (lf 138002266783818) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 7584202800) (lf 855785096081817648) (lf 7584202800) (lf 7584202800))) (node (node (lf 81605370723245044590002182) (lf 954848890023739420) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1062946280693858444) (lf 16107044950) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5302214727) (lf 7231871349203642138632) (lf 5302214727) (lf 5302214727)) (node (lf 2007277) (lf 999907975236288582) (lf 2007277) (lf 2007277))) (node (node (lf 1237015) (lf 8412553066105004310580) (lf 1237015) (lf 1237015)) (node (lf 3557179428) (lf 134699301863432) (lf 3557179428) (lf 3557179428)) (node (lf 66526963769369) (lf 972854491232206860) (lf 66526963769369) (lf 66526963769369)) (lf 3244351)) (node (node (lf 10671579287) (lf 9150611981338590085174) (lf 10671579287) (lf 10671579287)) (node (lf 1126004372998078634) (lf 138002265882656) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15906676901) (lf 122058139484192) (lf 15906676901) (lf 15906676901)) (lf 12214255627))) (node (node (node (lf 1351813) (lf 8412634115505134338072) (lf 1351813) (lf 1351813)) (node (lf 1515687) (lf 126457528238156) (lf 1515687) (lf 1515687)) (node (lf 5436399685) (lf 1130534361105285182) (lf 5436399685) (lf 5436399685)) (node (lf 2007267) (lf 104465953325118) (lf 2007267) (lf 2007267))) (node (node (lf 1187857) (lf 819749696221659180) (lf 1187857) (lf 1187857)) (node (lf 11745452199) (lf 125359358771296) (lf 11745452199) (lf 11745452199)) (node (lf 7583965261) (lf 1071957875511640072) (lf 7583965261) (lf 7583965261)) (lf 3350935)) (node (node (lf 18143619768329) (lf 98963160776756) (lf 18143619768329) (lf 18143619768329)) (node (lf 531454995955236886) (lf 134702523580428) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 51683154083914) (lf 7969741119849947774998) (lf 51683154083914) (lf 51683154083914)) (lf 3285391)) (node (node (lf 87046200935750735069642768) (lf 8412670162993851039802) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 106115691372703) (lf 1130514568150859812) (lf 106115691372703) (lf 106115691372703)) (node (lf 16040911047) (lf 7969786163542802956324) (lf 16040911047) (lf 16040911047)) (lf 112159514902604))) (node (node (node (lf 9731907717) (lf 10201251864) (lf 9731907717) (lf 9731907717)) (node (lf 90067113590792198824411146) (lf 123159530176596) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 99740291179273090748661770) (lf 138002265931850) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2007253) (lf 972888582535184458) (lf 2007253) (lf 2007253))) (node (node (lf 1812127763) (lf 954857684774584364) (lf 1812127763) (lf 1812127763)) (node (lf 11879702701) (lf 1080990361923174502) (lf 11879702701) (lf 11879702701)) (node (lf 119311307530437) (lf 999873890375827464) (lf 119311307530437) (lf 119311307530437)) (lf 3293455)) (node (node (lf 50031738724379) (lf 837769593363054646) (lf 50031738724379) (lf 50031738724379)) (node (lf 9076653869361651826838) (lf 138001058545686) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1843297) (lf 7453367393773962166294) (lf 1843297) (lf 1843297)) (lf 83572212580376)) (node (node (lf 12013854883) (lf 126456320278586) (lf 12013854883) (lf 12013854883)) (node (lf 106115624272048) (lf 137999850012710) (lf 106115624272048) (lf 106115624272048)) (node (lf 61030076801067) (lf 972867685371740196) (lf 61030076801067) (lf 61030076801067)) (lf 1106010)))) (node (node (node (node (lf 1138821) (lf 16107044875) (lf 1138821) (lf 1138821)) (node (lf 15369281669) (lf 1008911876761583680) (lf 15369281669) (lf 15369281669)) (node (lf 55530505150531) (lf 1103490772168654896) (lf 55530505150531) (lf 55530505150531)) (node (lf 110620845065368920025317422) (lf 8191327237512327004198) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 112711552966797) (lf 810733701947621404) (lf 112711552966797) (lf 112711552966797)) (node (lf 26391299260428) (lf 1080987063388209238) (lf 26391299260428) (lf 26391299260428)) (node (lf 130305886871693) (lf 828747002958528520) (lf 130305886871693) (lf 130305886871693)) (node (lf 16712130777) (lf 999903577189777470) (lf 16712130777) (lf 16712130777))) (node (node (lf 14295441541) (lf 8855473077860397006892) (lf 14295441541) (lf 14295441541)) (node (lf 3959873587) (lf 1130496974085505032) (lf 3959873587) (lf 3959873587)) (node (lf 53332287348761) (lf 909828289194442764) (lf 53332287348761) (lf 53332287348761)) (lf 3227943)) (node (node (lf 10537353356) (lf 1008906378532274230) (lf 10537353356) (lf 10537353356)) (node (lf 9150449853405433594008) (lf 1130522264061280282) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 15369789635) (lf 7231979445490303877146) (lf 15369789635) (lf 15369789635)) (lf 11543085067))) (node (node (node (lf 872488965) (lf 9150404799263056248856) (lf 872488965) (lf 872488965)) (node (lf 12282355879) (lf 1117004865827684428) (lf 12282355879) (lf 12282355879)) (node (lf 8412670172895966150788) (lf 138003206307928) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16175194289) (lf 972878686393663536) (lf 16175194289) (lf 16175194289))) (node (node (lf 1433745) (lf 1008892085552283676) (lf 1433745) (lf 1433745)) (node (lf 4228259887) (lf 15033172058) (lf 4228259887) (lf 4228259887)) (node (lf 7449731143) (lf 828759097586614280) (lf 7449731143) (lf 7449731143)) (node (lf 17249018049) (lf 8191327257303536304202) (lf 17249018049) (lf 17249018049))) (node (node (lf 84022336846697872777953286) (lf 9150503893848021368884) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12416622771) (lf 1103503963624030216) (lf 12416622771) (lf 12416622771)) (node (lf 136903762026649) (lf 828747003898052630) (lf 136903762026649) (lf 136903762026649)) (lf 3162439)) (node (node (lf 14966579351) (lf 126456051843126) (lf 14966579351) (lf 14966579351)) (node (lf 1564735) (lf 138004682096672) (lf 1564735) (lf 1564735)) (node (lf 61029808365639) (lf 972881979022753824) (lf 61029808365639) (lf 61029808365639)) (lf 102263910252602))) (node (node (node (lf 73735) (lf 954846689658306584) (lf 73735) (lf 73735)) (node (lf 1450149) (lf 131955086458956) (lf 1450149) (lf 1450149)) (node (lf 5436399625) (lf 138001863278660) (lf 5436399625) (lf 5436399625)) (node (lf 2023651) (lf 891820490707484740) (lf 2023651) (lf 2023651))) (node (node (lf 5435957261) (lf 9150404810258172526636) (lf 5435957261) (lf 5435957261)) (node (lf 16040452263) (lf 9150666047623862812768) (lf 16040452263) (lf 16040452263)) (node (lf 1728595) (lf 855758701360300040) (lf 1728595) (lf 1728595)) (lf 3260681)) (node (node (lf 48380659310614) (lf 9150593965840568942644) (lf 48380659310614) (lf 48380659310614)) (node (lf 135802505339063) (lf 1130514566540247052) (lf 135802505339063) (lf 135802505339063)) (node (lf 53332690034775) (lf 855785094336987158) (lf 53332690034775) (lf 53332690034775)) (lf 3187075)) (node (node (lf 2617548835) (lf 1026922976333447226) (lf 2617548835) (lf 2617548835)) (node (lf 864796144299327646) (lf 1130534359360454692) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 131407143297191) (lf 101166076264484) (lf 131407143297191) (lf 131407143297191)) (lf 116554004594699))) (node (node (node (lf 352267) (lf 1008889886529028120) (lf 352267) (lf 352267)) (node (lf 102816082665643) (lf 125358553464916) (lf 102816082665643) (lf 102816082665643)) (node (lf 927853687049044106) (lf 138003205521488) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 8121147479) (lf 130854232637520) (lf 8121147479) (lf 8121147479))) (node (node (lf 1269907) (lf 8855392013067104190508) (lf 1269907) (lf 1269907)) (node (lf 132504104607919) (lf 136354877866086) (lf 132504104607919) (lf 132504104607919)) (node (lf 1098997070630109380) (lf 6493929530858903093260) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3277079)) (node (node (lf 85232590831888008332066826) (lf 864791191127326774) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 136901614297269) (lf 1130514567211335702) (lf 136901614297269) (lf 136901614297269)) (node (lf 53332287299617) (lf 7969885235038023893014) (lf 53332287299617) (lf 53332287299617)) (lf 10201653272)) (node (node (lf 1351717) (lf 9150666026733141884986) (lf 1351717) (lf 1351717)) (node (lf 140750441873584) (lf 1130534359494672422) (lf 140750441873584) (lf 140750441873584)) (node (lf 60480320978986) (lf 828759099599880230) (lf 60480320978986) (lf 60480320978986)) (lf 1117015861950873696))))) (node (node (node (node (node (lf 155653) (lf 1080989262411497483) (lf 155653) (lf 155653)) (node (lf 10773348923200854310916) (lf 9150503900445091135552) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 13356277955) (lf 1130512369530224682) (lf 13356277955) (lf 13356277955)) (node (lf 15906676941) (lf 101166210482214) (lf 15906676941) (lf 15906676941))) (node (node (lf 1663115) (lf 9150611964845915668504) (lf 1663115) (lf 1663115)) (node (lf 837765199746654346) (lf 1080980466318524500) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1679437) (lf 7010393326728413020168) (lf 1679437) (lf 1679437)) (node (lf 16712130791) (lf 7453367415764194721854) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161207443) (lf 1116987273641639980) (lf 14161207443) (lf 14161207443)) (node (lf 132504104607917) (lf 1130480481410842632) (lf 132504104607917) (lf 132504104607917)) (node (lf 65426780905495) (lf 6272586616372495335436) (lf 65426780905495) (lf 65426780905495)) (lf 3277083)) (node (node (lf 711654513434574986) (lf 9150503894947532996662) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 16711622839) (lf 137999044313114) (lf 16711622839) (lf 16711622839)) (node (lf 140752589668568) (lf 1071939182068891670) (lf 140752589668568) (lf 140752589668568)) (lf 954848888546885643))) (node (node (node (lf 1204359) (lf 702645111867277336) (lf 1204359) (lf 1204359)) (node (lf 1368103) (lf 1035933474525855808) (lf 1368103) (lf 1368103)) (node (lf 117111747289283) (lf 1130525564072607792) (lf 117111747289283) (lf 117111747289283)) (node (lf 1080995317645164718) (lf 999900283755282474) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 7527046286980775231620) (lf 7527109337371195686940) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 97318390243469) (lf 1117018059967332438) (lf 97318390243469) (lf 97318390243469)) (node (lf 1062962225558880396) (lf 891787497707929608) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16711884985) (lf 7969885260326791331908) (lf 16711884985) (lf 16711884985))) (node (node (lf 14295670917) (lf 131952938975276) (lf 14295670917) (lf 14295670917)) (node (lf 12550856883) (lf 1103486371437723656) (lf 12550856883) (lf 12550856883)) (node (lf 66526963769429) (lf 7231979437793722482700) (lf 66526963769429) (lf 66526963769429)) (lf 3195179)) (node (node (lf 6375612447) (lf 12214550582) (lf 6375612447) (lf 6375612447)) (node (lf 34088820293674) (lf 138000118136864) (lf 34088820293674) (lf 34088820293674)) (node (lf 1876069) (lf 972874282441244704) (lf 1876069) (lf 1876069)) (lf 1080962874132037643))) (node (node (node (lf 4630814725) (lf 102264782405656) (lf 4630814725) (lf 4630814725)) (node (lf 12416508069) (lf 9150593979034708475980) (lf 12416508069) (lf 12416508069)) (node (lf 6912925767) (lf 1130511271360757822) (lf 6912925767) (lf 6912925767)) (node (lf 974899) (lf 7969876242132420296752) (lf 974899) (lf 974899))) (node (node (lf 1302663) (lf 1116978477548781596) (lf 1302663) (lf 1302663)) (node (lf 4228243495) (lf 131948912394330) (lf 4228243495) (lf 4228243495)) (node (lf 14966972615) (lf 855785093397463048) (lf 14966972615) (lf 14966972615)) (lf 3187075)) (node (node (lf 100615985504407) (lf 954862084163272756) (lf 100615985504407) (lf 100615985504407)) (node (lf 34638307680295) (lf 1130488178260787212) (lf 34638307680295) (lf 34638307680295)) (node (lf 136354006204568) (lf 882787994900365334) (lf 136354006204568) (lf 136354006204568)) (lf 3342667)) (node (node (lf 35736342732825) (lf 864793389076840506) (lf 35736342732825) (lf 35736342732825)) (node (lf 96111964126363120197550110) (lf 134702523777060) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 61029808136231) (lf 972886377069330464) (lf 61029808136231) (lf 61029808136231)) (lf 12483387450))) (node (node (node (lf 1237127) (lf 9150539907251877609496) (lf 1237127) (lf 1237127)) (node (lf 1515697) (lf 1080980466318360660) (lf 1515697) (lf 1515697)) (node (lf 5973352457) (lf 1130514570432561222) (lf 5973352457) (lf 5973352457)) (node (lf 2056371) (lf 1071964475802632260) (lf 2056371) (lf 2056371))) (node (node (lf 5436088337) (lf 102266124582956) (lf 5436088337) (lf 5436088337)) (node (lf 62126769446957) (lf 126459138850916) (lf 62126769446957) (lf 62126769446957)) (node (lf 14295916691) (lf 882780299124572168) (lf 14295916691) (lf 14295916691)) (lf 3260685)) (node (node (lf 119307280507017) (lf 12080463924) (lf 119307280507017) (lf 119307280507017)) (node (lf 135802505322663) (lf 1130488178931875862) (lf 135802505322663) (lf 135802505322663)) (node (lf 12913153249393756454942) (lf 999900282413105174) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 123154362793995)) (node (node (lf 3422904355) (lf 12482986042) (lf 3422904355) (lf 3422904355)) (node (lf 35738356162593) (lf 1130507971215212582) (lf 35738356162593) (lf 35738356162593)) (node (lf 1974503) (lf 7969849213937586257956) (lf 1974503) (lf 1974503)) (lf 123151745466379)))) (node (node (node (node (lf 155659) (lf 126450951569415) (lf 155659) (lf 155659)) (node (lf 15369281699) (lf 116561118134336) (lf 15369281699) (lf 15369281699)) (node (lf 13624729795) (lf 1130522265135022122) (lf 13624729795) (lf 13624729795)) (node (lf 1957999) (lf 7231979452087373643814) (lf 1957999) (lf 1957999))) (node (node (lf 81000833945388945089052676) (lf 1116976278525526040) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 26941055131685) (lf 131955623329876) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535388872717) (lf 6493929528659879837704) (lf 44535388872717) (lf 44535388872717)) (node (lf 2039929) (lf 8781532989073698357310) (lf 2039929) (lf 2039929))) (node (node (lf 14295441555) (lf 1116987273641672748) (lf 14295441555) (lf 14295441555)) (node (lf 132504104607889) (lf 134699301470216) (lf 132504104607889) (lf 132504104607889)) (node (lf 1777753) (lf 828755799320117260) (lf 1777753) (lf 1777753)) (lf 3244321)) (node (node (lf 1286173) (lf 8412670160794827784246) (lf 1286173) (lf 1286173)) (node (lf 136902151184565) (lf 1130500273828397082) (lf 136902151184565) (lf 136902151184565)) (node (lf 17181712600) (lf 828755800259641370) (lf 17181712600) (lf 17181712600)) (lf 94567328825388))) (node (node (node (lf 1335435) (lf 774702704563159064) (lf 1335435) (lf 1335435)) (node (lf 10847144907794593103878) (lf 136352327729216) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 117111747289221) (lf 134703329247300) (lf 117111747289221) (lf 117111747289221)) (node (lf 1974385) (lf 7969849217236121141290) (lf 1974385) (lf 1974385))) (node (node (lf 647175) (lf 864776897476165660) (lf 647175) (lf 647175)) (node (lf 1062946280693907620) (lf 136347495776342) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 5436465223) (lf 7305649318299359805448) (lf 5436465223) (lf 5436465223)) (node (lf 2056429) (lf 999906875724660804) (lf 2056429) (lf 2056429))) (node (node (lf 954862087250788484) (lf 9150404814656219037748) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 12550824083) (lf 1130512367248523272) (lf 12550824083) (lf 12550824083)) (node (lf 66526426865689) (lf 7969849200743446724620) (lf 66526426865689) (lf 66526426865689)) (lf 3244337)) (node (node (lf 4228112407) (lf 8486529194683838267446) (lf 4228112407) (lf 4228112407)) (node (lf 105015911276699) (lf 138001460477984) (lf 105015911276699) (lf 105015911276699)) (node (lf 6778552356) (lf 111063023042592) (lf 6778552356) (lf 6778552356)) (lf 918834388870463542))) (node (node (node (lf 1155205) (lf 105563317338136) (lf 1155205) (lf 1155205)) (node (lf 11879637129) (lf 9150611993433217990732) (lf 11879637129) (lf 11879637129)) (node (lf 126457193447558) (lf 134702925742142) (lf 126457193447558) (lf 126457193447558)) (node (lf 64877763379250) (lf 8781623053369664536624) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 1695903) (lf 136349911810076) (lf 1695903) (lf 1695903)) (node (lf 11879702695) (lf 16643981402) (lf 11879702695) (lf 11879702695)) (node (lf 6510223439) (lf 101164197216264) (lf 6510223439) (lf 6510223439)) (lf 3252619)) (node (node (lf 819742003801809030) (lf 12080300084) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 65425170161703) (lf 1130494775330652172) (lf 65425170161703) (lf 65425170161703)) (node (lf 52232909905947) (lf 7969732112650693017622) (lf 52232909905947) (lf 52232909905947)) (lf 3318163)) (node (node (lf 53328528744465) (lf 918836584605384762) (lf 53328528744465) (lf 53328528744465)) (node (lf 106115691405495) (lf 1130511269615927332) (lf 106115691405495) (lf 106115691405495)) (node (lf 16040911075) (lf 999917870841004064) (lf 16040911075) (lf 16040911075)) (lf 12886007872))) (node (node (node (lf 1677795333) (lf 83569997955096) (lf 1677795333) (lf 1677795333)) (node (lf 1400875) (lf 14227816532) (lf 1400875) (lf 1400875)) (node (lf 58829979639883) (lf 1130525565549002822) (lf 58829979639883) (lf 58829979639883)) (node (lf 9224480056518695862450) (lf 999907981276201030) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 11879456905) (lf 7822338316140471222316) (lf 11879456905) (lf 11879456905)) (node (lf 11216124835161333678124) (lf 9150666049822886068324) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 5906276434) (lf 7969885227341442498568) (lf 5906276434) (lf 5906276434)) (lf 3211535)) (node (node (lf 119309428007049) (lf 7084387493895012302902) (lf 119309428007049) (lf 119309428007049)) (node (lf 9076653869361651925158) (lf 1130496975025029142) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123160269275294) (lf 7969849206241004863510) (lf 123160269275294) (lf 123160269275294)) (lf 837753102903230488)) (node (node (lf 12013838499) (lf 125356808634426) (lf 12013838499) (lf 12013838499)) (node (lf 4362469408) (lf 1130512369261789222) (lf 4362469408) (lf 4362469408)) (node (lf 2040049) (lf 891802891542118436) (lf 2040049) (lf 2040049)) (lf 123151745499147)))) (node (node (node (node (lf 548899) (lf 131948912394251) (lf 548899) (lf 548899)) (node (lf 15369347237) (lf 105560230543424) (lf 15369347237) (lf 15369347237)) (node (lf 15235375299) (lf 138001058758704) (lf 15235375299) (lf 15235375299)) (node (lf 62129856897103) (lf 891803991053746214) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 112711552868493) (lf 136349643374616) (lf 112711552868493) (lf 112711552868493)) (node (lf 26391299309604) (lf 737366) (lf 26391299309604) (lf 26391299309604)) (node (lf 43985633050636) (lf 7305586267904576503816) (lf 43985633050636) (lf 43985633050636)) (node (lf 991320) (lf 8781541996272953114686) (lf 991320) (lf 991320))) (node (node (lf 12147990681) (lf 123156845821996) (lf 12147990681) (lf 12147990681)) (node (lf 3959857203) (lf 1103473177297993736) (lf 3959857203) (lf 3959857203)) (node (lf 48934106603545) (lf 855785093665898508) (lf 48934106603545) (lf 48934106603545)) (lf 3227941)) (node (node (lf 1946370060) (lf 9150539923744552026166) (lf 1946370060) (lf 1946370060)) (node (lf 16711688377) (lf 1130512368456482842) (lf 16711688377) (lf 16711688377)) (node (lf 6778806339) (lf 101165405175834) (lf 6778806339) (lf 6778806339)) (lf 1116987273641295879))) (node (node (node (lf 1597603) (lf 810731501582188568) (lf 1597603) (lf 1597603)) (node (lf 11745419427) (lf 116561923440716) (lf 11745419427) (lf 11745419427)) (node (lf 954875284410613892) (lf 16443179088) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7583957040) (lf 882806693846089776) (lf 7583957040) (lf 7583957040))) (node (node (lf 1187979) (lf 8855392004271011168284) (lf 1187979) (lf 1187979)) (node (lf 1433647) (lf 16643981398) (lf 1433647) (lf 1433647)) (node (lf 6375989323) (lf 7305658325498614562824) (lf 6375989323) (lf 6375989323)) (node (lf 140754267570412) (lf 8191327255104513048646) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 30238247673875) (lf 837768493851426868) (lf 30238247673875) (lf 30238247673875)) (node (lf 434226) (lf 137997836746760) (lf 434226) (lf 434226)) (node (lf 8120901657) (lf 8191327223218675843084) (lf 8120901657) (lf 8120901657)) (lf 3277119)) (node (node (lf 12819095707) (lf 125356540198966) (lf 12819095707) (lf 12819095707)) (node (lf 1126004372998078618) (lf 16442327072) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15369543845) (lf 130854232637472) (lf 15369543845) (lf 15369543845)) (lf 12214951990))) (node (node (node (lf 1613957) (lf 8855355973274968883224) (lf 1613957) (lf 1613957)) (node (lf 1368201) (lf 1117004865827848268) (lf 1368201) (lf 1368201)) (node (lf 5973270597) (lf 1103490773510832196) (lf 5973270597) (lf 5973270597)) (node (lf 2007251) (lf 972881985465417790) (lf 2007251) (lf 2007251))) (node (node (lf 1140957193) (lf 8264961094718503436332) (lf 1140957193) (lf 1140957193)) (node (lf 12819226795) (lf 126458870415456) (lf 12819226795) (lf 12819226795)) (node (lf 62128917192781) (lf 7231979435594699227144) (lf 62128917192781) (lf 62128917192781)) (lf 3178761)) (node (node (lf 48930482233367) (lf 1116991671688183860) (lf 48930482233367) (lf 48930482233367)) (node (lf 105015777091763) (lf 138001058463756) (lf 105015777091763) (lf 105015777091763)) (node (lf 51683154083866) (lf 6494019608349008805910) (lf 51683154083866) (lf 51683154083866)) (lf 3309935)) (node (node (lf 87046201075363972919820304) (lf 9150539925943575281722) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 105015911309471) (lf 134701180911652) (lf 105015911309471) (lf 105015911309471)) (node (lf 16040911015) (lf 855785095276511268) (lf 16040911015) (lf 16040911015)) (lf 112157300195339))) (node (node (node (lf 684626317392527492) (lf 83569997987864) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 90068884478223274941366282) (lf 1026937270387376212) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 99740291233317385855918090) (lf 1130525565817438282) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2007221) (lf 999910180299456586) (lf 2007221) (lf 2007221))) (node (node (lf 3422740499) (lf 8265096202707324796972) (lf 3422740499) (lf 3422740499)) (node (lf 132503030849709) (lf 1117019159479009382) (lf 132503030849709) (lf 132503030849709)) (node (lf 14564368595) (lf 8191327221019652587528) (lf 14564368595) (lf 14564368595)) (lf 3326223)) (node (node (lf 50031738740763) (lf 8855274924974350483510) (lf 50031738740763) (lf 50031738740763)) (node (lf 9076653868811560468630) (lf 1130507970141470742) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332690018385) (lf 882787995705966614) (lf 53332690018385) (lf 53332690018385)) (lf 1008889888475185176)) (node (node (lf 12013887651) (lf 1080966172667363386) (lf 12013887651) (lf 12013887651)) (node (lf 1153027620231119024) (lf 1130522264866586662) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 61030076604459) (lf 999889283538616356) (lf 61030076604459) (lf 61030076604459)) (lf 737291)))) (node (node (node (node (lf 1204357) (lf 16643981319) (lf 1204357) (lf 1204357)) (node (lf 125906229502117) (lf 9150593972437638709312) (lf 125906229502117) (lf 125906229502117)) (node (lf 5704884293) (lf 1130512369932877872) (lf 5704884293) (lf 5704884293)) (node (lf 13503521126143398363182) (lf 7969786166841337839658) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 6346382602072256233604) (lf 98966515908636) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 97318390292645) (lf 1117015860944044118) (lf 97318390292645) (lf 97318390292645)) (node (lf 130305886822541) (lf 7010456377123196321800) (lf 130305886822541) (lf 130305886822541)) (node (lf 16712130745) (lf 1071961172301447230) (lf 16712130745) (lf 16712130745))) (node (node (lf 14295670937) (lf 126455380754476) (lf 14295670937) (lf 14295670937)) (node (lf 12282405043) (lf 1103478674856214536) (lf 12282405043) (lf 12282405043)) (node (lf 8120901719) (lf 101164465651724) (lf 8120901719) (lf 8120901719)) (lf 3260711)) (node (node (lf 1302559) (lf 1026920777310191670) (lf 1302559) (lf 1302559)) (node (lf 1531963) (lf 1130525562596212762) (lf 1531963) (lf 1531963)) (node (lf 15369789603) (lf 8191210137324945391642) (lf 15369789603) (lf 15369789603)) (lf 11543863340))) (node (node (node (lf 2483101701) (lf 100065759117336) (lf 2483101701) (lf 2483101701)) (node (lf 15503646887) (lf 13690912844) (lf 15503646887) (lf 15503646887)) (node (lf 1026937276964839556) (lf 134705074077790) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 16175177905) (lf 1071957878195994672) (lf 16175177905) (lf 16175177905))) (node (node (lf 1695889) (lf 9150593952646429409308) (lf 1695889) (lf 1695889)) (node (lf 7449485359) (lf 15301640282) (lf 7449485359) (lf 7449485359)) (node (lf 7449862223) (lf 7231916385199915925512) (lf 7449862223) (lf 7449862223)) (node (lf 17248952545) (lf 8781650089261079969866) (lf 17248952545) (lf 17248952545))) (node (node (lf 84023517438318590189256710) (lf 112162266251316) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12148170917) (lf 1130525561388253192) (lf 12148170917) (lf 12148170917)) (node (lf 136904298930329) (lf 7010456384819777716246) (lf 136904298930329) (lf 136904298930329)) (lf 3227975)) (node (node (lf 14966841503) (lf 1116992771199942710) (lf 14966841503) (lf 14966841503)) (node (lf 35738356244535) (lf 1103473179177041956) (lf 35738356244535) (lf 35738356244535)) (node (lf 61029808365607) (lf 999903577189629984) (lf 61029808365607) (lf 61029808365607)) (lf 102261695397895))) (node (node (node (lf 188423) (lf 8265096191712208519192) (lf 188423) (lf 188423)) (node (lf 12416491657) (lf 136353133035596) (lf 12416491657) (lf 12416491657)) (node (lf 5973270537) (lf 1103500669115629636) (lf 5973270537) (lf 5973270537)) (node (lf 2023635) (lf 909834889216999492) (lf 2023635) (lf 2023635))) (node (node (lf 2214731785) (lf 100067101294636) (lf 2214731785) (lf 2214731785)) (node (lf 16040583343) (lf 131956428636256) (lf 16040583343) (lf 16040583343)) (node (lf 5839167571) (lf 7969849198544423469064) (lf 5839167571) (lf 5839167571)) (lf 3293449)) (node (node (lf 10268893321) (lf 123157382692916) (lf 10268893321) (lf 10268893321)) (node (lf 105015642841255) (lf 134699570298892) (lf 105015642841255) (lf 105015642841255)) (node (lf 53332690001999) (lf 882806692101259286) (lf 53332690001999) (lf 53332690001999)) (lf 3219847)) (node (node (lf 2885984291) (lf 12482953274) (lf 2885984291) (lf 2885984291)) (node (lf 864796144299262110) (lf 1130496976098770982) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 9076870067985174806694) (lf 972878685588357156) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 116554273030155))) (node (node (node (lf 614411) (lf 8855446045267516456984) (lf 614411) (lf 614411)) (node (lf 102815948431523) (lf 1035944469642133588) (lf 102815948431523) (lf 102815948431523)) (node (lf 927853687049044106) (lf 138003608223824) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 8121147447) (lf 999917876880851032) (lf 8121147447) (lf 8121147447))) (node (node (lf 1466515) (lf 9150539918246993887276) (lf 1466515) (lf 1466515)) (node (lf 12953460909) (lf 16107044970) (lf 12953460909) (lf 12953460909)) (node (lf 52232775721031) (lf 7010438364923710062604) (lf 52232775721031) (lf 52232775721031)) (lf 3293463)) (node (node (lf 85232590957989897477251082) (lf 105565330604086) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12953526455) (lf 134700241387542) (lf 12953526455) (lf 12953526455)) (node (lf 53332622901328) (lf 8191246163922941165590) (lf 53332622901328) (lf 53332622901328)) (lf 10201686040)) (node (node (lf 29140078338053) (lf 131953878499386) (lf 29140078338053) (lf 29140078338053)) (node (lf 1597507) (lf 1130500274902138922) (lf 1597507) (lf 1597507)) (node (lf 58830449360938) (lf 855785095410728998) (lf 58830449360938) (lf 58830449360938)) (lf 15033171975))))) (node (node (node (node (node (lf 286725) (lf 15301640199) (lf 286725) (lf 286725)) (node (lf 10773348927598900822020) (lf 112163071557696) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 13624713411) (lf 1130514568553513002) (lf 13624713411) (lf 13624713411)) (node (lf 15906676909) (lf 972878685722574886) (lf 15906676909) (lf 15906676909))) (node (node (lf 1155085) (lf 125354526933016) (lf 1155085) (lf 1155085)) (node (lf 837764100167843978) (lf 1117009263874359380) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 44535388921925) (lf 7305541231908302716936) (lf 44535388921925) (lf 44535388921925)) (node (lf 16712130743) (lf 882809985938522174) (lf 16712130743) (lf 16712130743))) (node (node (lf 12013756563) (lf 11543429164) (lf 12013756563) (lf 12013756563)) (node (lf 132503030833297) (lf 1103464381204840456) (lf 132503030833297) (lf 132503030833297)) (node (lf 4353854988144777773126) (lf 765688905285763084) (lf 4353854988144777773126) (lf 4353854988144777773126)) (lf 3326235)) (node (node (lf 837756402579759242) (lf 112162400469046) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 136901614297241) (lf 1130493676758532122) (lf 136901614297241) (lf 136901614297241)) (node (lf 15101313240) (lf 8191327228716233981974) (lf 15101313240) (lf 15101313240)) (lf 10469212171))) (node (node (node (lf 1335431) (lf 9150287705672744402968) (lf 1335431) (lf 1335431)) (node (lf 56628540137507) (lf 126456722931776) (lf 56628540137507) (lf 56628540137507)) (node (lf 125907840311491) (lf 1130534360165761072) (lf 125907840311491) (lf 125907840311491)) (node (lf 131957436039342) (lf 1071957877793341482) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 139275) (lf 837755298638151708) (lf 139275) (lf 139275)) (node (lf 130304007577741) (lf 15301640278) (lf 130304007577741) (lf 130304007577741)) (node (lf 129756131000460) (lf 74772159660040) (lf 129756131000460) (lf 129756131000460)) (node (lf 9445854497302812229816) (lf 8191246189211708604484) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 810733705035399300) (lf 136350985551916) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 12282388643) (lf 1130507969201946632) (lf 12282388643) (lf 12282388643)) (node (lf 53332287332377) (lf 7305766414088694906892) (lf 53332287332377) (lf 53332287332377)) (lf 3244331)) (node (node (lf 2080595991) (lf 8855446061760190873654) (lf 2080595991) (lf 2080595991)) (node (lf 34088820293658) (lf 138000520839200) (lf 34088820293658) (lf 34088820293658)) (node (lf 6778798148) (lf 104465953177632) (lf 6778798148) (lf 6778798148)) (lf 12080021515))) (node (node (node (lf 9463472261) (lf 7822284261949826400280) (lf 9463472261) (lf 9463472261)) (node (lf 11208532105) (lf 123158993305676) (lf 11208532105) (lf 11208532105)) (node (lf 98531217821735768159698950) (lf 1103490773108179006) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 811091) (lf 891809488611885104) (lf 811091) (lf 811091))) (node (node (lf 1433735) (lf 10469851164) (lf 1433735) (lf 1433735)) (node (lf 7449468967) (lf 136347495776346) (lf 7449468967) (lf 7449468967)) (node (lf 16040714439) (lf 882806691161735176) (lf 16040714439) (lf 16040714439)) (lf 3195139)) (node (node (lf 6715326495144419672198) (lf 116560312827956) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 34638307680279) (lf 137998104789004) (lf 34638307680279) (lf 34638307680279)) (node (lf 136354476007576) (lf 891795194289324054) (lf 136354476007576) (lf 136354476007576)) (lf 3178833)) (node (node (lf 53328528777241) (lf 864793390150582330) (lf 53328528777241) (lf 53328528777241)) (node (lf 11732417495893935505438) (lf 138001058660388) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 65427854647335) (lf 999907975236206624) (lf 65427854647335) (lf 65427854647335)) (lf 918839886160166976))) (node (node (node (lf 1368199) (lf 116558433779736) (lf 1368199) (lf 1368199)) (node (lf 1450121) (lf 1117009263874195540) (lf 1450121) (lf 1450121)) (node (lf 48383880904772) (lf 134703462613062) (lf 48383880904772) (lf 48383880904772)) (node (lf 1859795) (lf 909835988728627270) (lf 1859795) (lf 1859795))) (node (node (lf 5436219409) (lf 7527136367765052981292) (lf 5436219409) (lf 5436219409)) (node (lf 62125695672337) (lf 1080989262411546724) (lf 62125695672337) (lf 62125695672337)) (node (lf 116562394103954) (lf 7969876220142187741192) (lf 116562394103954) (lf 116562394103954)) (lf 3293453)) (node (node (lf 119309428007063) (lf 9150666023434607001652) (lf 119309428007063) (lf 119309428007063)) (node (lf 135802505322647) (lf 137998775877654) (lf 135802505322647) (lf 135802505322647)) (node (lf 15034212558) (lf 1071957876451164182) (lf 15034212558) (lf 15034212558)) (lf 1105931)) (node (node (lf 6644129827) (lf 9150593969139103825978) (lf 6644129827) (lf 6644129827)) (node (lf 4362584112) (lf 1103489671985922086) (lf 4362584112) (lf 4362584112)) (node (lf 2040039) (lf 7305793448880598712356) (lf 2040039) (lf 2040039)) (lf 136348502523990)))) (node (node (node (node (lf 286731) (lf 126450951569419) (lf 286731) (lf 286731)) (node (lf 125905692565667) (lf 105560230510656) (lf 125905692565667) (lf 125905692565667)) (node (lf 14161600707) (lf 1130525563669954602) (lf 14161600707) (lf 14161600707)) (node (lf 62129856929895) (lf 7969849215037097885734) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 81000834017446539126980612) (lf 10201415704) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941055131661) (lf 136353669906516) (lf 26941055131661) (lf 26941055131661)) (node (lf 43985633099844) (lf 828744803935240200) (lf 43985633099844) (lf 43985633099844)) (node (lf 8121139288) (lf 891817185193279550) (lf 8121139288) (lf 8121139288))) (node (node (lf 12147990675) (lf 11543461932) (lf 12147990675) (lf 12147990675)) (node (lf 8855301943827497320592) (lf 137997836353544) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 53332287348821) (lf 7969759128750899150860) (lf 53332287348821) (lf 53332287348821)) (lf 3277089)) (node (node (lf 18143888236557) (lf 8486457137089800208438) (lf 18143888236557) (lf 18143888236557)) (node (lf 12416622745) (lf 138001058578458) (lf 12416622745) (lf 12416622745)) (node (lf 1859683) (lf 855785094605422618) (lf 1859683) (lf 1859683)) (lf 94567328858156))) (node (node (node (lf 1597579) (lf 8264916047727113371672) (lf 1597579) (lf 1597579)) (node (lf 10847144912192639614982) (lf 954875278302806092) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 125907840311429) (lf 134703463465030) (lf 125907840311429) (lf 125907840311429)) (node (lf 62129856716849) (lf 8781505956480817807402) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 385055) (lf 105563585773596) (lf 385055) (lf 385055)) (node (lf 1062946280693907596) (lf 868438) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 6376005711) (lf 7969732104954111623176) (lf 6376005711) (lf 6376005711)) (node (lf 2105589) (lf 8781623064364780814404) (lf 2105589) (lf 2105589))) (node (node (lf 954862087519223940) (lf 100067638165556) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 6863008549520194945170) (lf 1103492968507588616) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 8120967257) (lf 7969876222341210996748) (lf 8120967257) (lf 8120967257)) (lf 3260721)) (node (node (lf 6375596055) (lf 1026920777712959542) (lf 6375596055) (lf 6375596055)) (node (lf 105015911211163) (lf 134703462531104) (lf 105015911211163) (lf 105015911211163)) (node (lf 15369789637) (lf 12348686368) (lf 15369789637) (lf 15369789637)) (lf 100064886997046))) (node (node (node (lf 11074117765) (lf 7822338305145354944536) (lf 11074117765) (lf 11074117765)) (node (lf 1450151) (lf 125358016593996) (lf 1450151) (lf 1450151)) (node (lf 126457663250566) (lf 138001460625470) (lf 126457663250566) (lf 126457663250566)) (node (lf 2023669) (lf 882809992917844030) (lf 2023669) (lf 2023669))) (node (node (lf 1695919) (lf 98967589650476) (lf 1695919) (lf 1695919)) (node (lf 12819243183) (lf 1026943867457142880) (lf 12819243183) (lf 12819243183)) (node (lf 7583965263) (lf 972878683709308936) (lf 7583965263) (lf 7583965263)) (lf 3285391)) (node (node (lf 819742003734659206) (lf 1008905279020679220) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 65425170161687) (lf 1130496974353940492) (lf 65425170161687) (lf 65425170161687)) (node (lf 52232909840411) (lf 828753600967917590) (lf 52232909840411) (lf 52232909840411)) (lf 3211631)) (node (node (lf 53330676293657) (lf 9150503897146556252218) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115691405471) (lf 1103490771363348516) (lf 106115691405471) (lf 106115691405471)) (node (lf 15504007367) (lf 828753601907441700) (lf 15504007367) (lf 15504007367)) (lf 12885426187))) (node (node (node (lf 1677860873) (lf 1080947480969527320) (lf 1677860873) (lf 1677860873)) (node (lf 58827831877675) (lf 1008922871877861460) (lf 58827831877675) (lf 58827831877675)) (node (lf 58829979607107) (lf 1130534361642156102) (lf 58829979607107) (lf 58829979607107)) (node (lf 2040053) (lf 1071965575314260038) (lf 2040053) (lf 2040053))) (node (node (lf 96766755176584) (lf 9150503889449974857772) (lf 96766755176584) (lf 96766755176584)) (node (lf 11216124826914795126800) (lf 131956697071716) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 5704925252) (lf 8191246156226359771144) (lf 5704925252) (lf 5704925252)) (lf 3244303)) (node (node (lf 972878684850667656) (lf 837769592289312822) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 9076653869361651925142) (lf 1130500273559961622) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123160269275294) (lf 8191210135125922136086) (lf 123160269275294) (lf 123160269275294)) (lf 83571944112152)) (node (node (lf 15235063971) (lf 1035930175990972474) (lf 15235063971) (lf 15235063971)) (node (lf 106115691389105) (lf 1130514568285077542) (lf 106115691389105) (lf 106115691389105)) (node (lf 136355549855972) (lf 7969885242734605287460) (lf 136355549855972) (lf 136355549855972)) (lf 7114276871)))) (node (node (node (node (lf 77978150488493595035746308) (lf 136348770959466) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12148056197) (lf 1080969471202115648) (lf 12148056197) (lf 12148056197)) (node (lf 8338874188302428700867) (lf 1130507971886301232) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 62129856897071) (lf 7969885243834116915238) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 112710479093893) (lf 9150359765465805717532) (lf 112710479093893) (lf 112710479093893)) (node (lf 26391299309580) (lf 1026943867054456918) (lf 26391299309580) (lf 26391299309580)) (node (lf 130305886871749) (lf 675614716265152520) (lf 130305886871749) (lf 130305886871749)) (node (lf 17249018103) (lf 7969903271426765963326) (lf 17249018103) (lf 17249018103))) (node (node (lf 14295474329) (lf 9150611975841031946284) (lf 14295474329) (lf 14295474329)) (node (lf 3557187619) (lf 1130494775062216712) (lf 3557187619) (lf 3557187619)) (node (lf 6510288983) (lf 882806691430170636) (lf 6510288983) (lf 6510288983)) (lf 3162407)) (node (node (lf 2147721228) (lf 116560447045686) (lf 2147721228) (lf 2147721228)) (node (lf 136902151184537) (lf 1130514567479771162) (lf 136902151184537) (lf 136902151184537)) (node (lf 7181492323) (lf 972878684917268506) (lf 7181492323) (lf 7181492323)) (lf 1116987274916986924))) (node (node (node (lf 7158066364012550996100) (lf 9150395792063801491480) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12282290339) (lf 112156226535500) (lf 12282290339) (lf 12282290339)) (node (lf 1026932878448541828) (lf 16845832272) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16175194349) (lf 891813893100847152) (lf 16175194349) (lf 16175194349))) (node (node (lf 1187975) (lf 116558702215196) (lf 1187975) (lf 1187975)) (node (lf 3288719403) (lf 123152416637018) (lf 3288719403) (lf 3288719403)) (node (lf 7449731147) (lf 747672310303211528) (lf 7449731147) (lf 7449731147)) (node (lf 17249018097) (lf 972888576092667978) (lf 17249018097) (lf 17249018097))) (node (node (lf 30238650343447) (lf 105565196386356) (lf 30238650343447) (lf 30238650343447)) (node (lf 3557179428) (lf 1103500665089097736) (lf 3557179428) (lf 3557179428)) (node (lf 136904298930389) (lf 693636808134836246) (lf 136904298930389) (lf 136904298930389)) (lf 3309887)) (node (node (lf 14966579355) (lf 1035927976967716918) (lf 14966579355) (lf 14966579355)) (node (lf 1126004372998013082) (lf 16844980256) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 9003074083391570215076) (lf 882809985133166624) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 918836587893719098))) (node (node (node (lf 13221798021) (lf 9150503878454858579992) (lf 13221798021) (lf 13221798021)) (node (lf 12416589989) (lf 13691076684) (lf 12416589989) (lf 12416589989)) (node (lf 4765294601) (lf 1130512371275055172) (lf 4765294601) (lf 4765294601)) (node (lf 2007219) (lf 999903583229689918) (lf 2007219) (lf 2007219))) (node (node (lf 2214731789) (lf 819749697295401004) (lf 2214731789) (lf 2214731789)) (node (lf 16040452267) (lf 1117015860944126048) (lf 16040452267) (lf 16040452267)) (node (lf 7584096337) (lf 7305766411889671651336) (lf 7584096337) (lf 7584096337)) (lf 3211529)) (node (node (lf 48929945346057) (lf 12080332852) (lf 48929945346057) (lf 48929945346057)) (node (lf 105015777091751) (lf 1130507969470382092) (lf 105015777091751) (lf 105015777091751)) (node (lf 50033282596890) (lf 828755799991205910) (lf 50033282596890) (lf 50033282596890)) (lf 3342703)) (node (node (lf 87046201075363972919787536) (lf 116560715481146) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 7084410014100092207262) (lf 137999715794980) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 16577781959) (lf 882806693040783396) (lf 16577781959) (lf 16577781959)) (lf 1080976069815566412))) (node (node (node (lf 106507) (lf 1116976278525394968) (lf 106507) (lf 106507)) (node (lf 90068884532267570048622602) (lf 8855464092651374805076) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 99740291233317385788735498) (lf 1130534361910591562) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2023543) (lf 118759604551760) (lf 2023543) (lf 2023543))) (node (node (lf 5570224147) (lf 8412670155297269645356) (lf 5570224147) (lf 5570224147)) (node (lf 12953460911) (lf 15435907174) (lf 12953460911) (lf 12953460911)) (node (lf 14295916741) (lf 6051207673089068548108) (lf 14295916741) (lf 14295916741)) (lf 3162391)) (node (node (lf 50031738707987) (lf 9150422830154240180278) (lf 50031738707987) (lf 50031738707987)) (node (lf 106115288719541) (lf 1130511268676403222) (lf 106115288719541) (lf 106115288719541)) (node (lf 53332690018337) (lf 7969876227838769135638) (lf 53332690018337) (lf 53332690018337)) (lf 1035911486239457304)) (node (node (lf 15235113123) (lf 1116994970223198266) (lf 15235113123) (lf 15235113123)) (node (lf 140750441922744) (lf 1130525563401519142) (lf 140750441922744) (lf 140750441922744)) (node (lf 58830516477995) (lf 8191327236412815376420) (lf 58830516477995) (lf 58830516477995)) (lf 1138778)))) (node (node (node (node (lf 1335429) (lf 16643981323) (lf 1335429) (lf 1335429)) (node (lf 125905692565637) (lf 123158187999296) (lf 125905692565637) (lf 125905692565637)) (node (lf 6778626117) (lf 1130514568956166192) (lf 6778626117) (lf 6778626117)) (node (lf 13503516619794991923246) (lf 891813892698193962) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 7526974222789667537028) (lf 819740900128636956) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 97318390292621) (lf 15033172054) (lf 97318390292621) (lf 97318390292621)) (node (lf 129756131049668) (lf 7305604282303086018568) (lf 129756131049668) (lf 129756131049668)) (node (lf 17249018073) (lf 8191327250706466537534) (lf 17249018073) (lf 17249018073))) (node (node (lf 12147990661) (lf 1116987273641803820) (lf 12147990661) (lf 12147990661)) (node (lf 12550840499) (lf 1130500272620437512) (lf 12550840499) (lf 12550840499)) (node (lf 5973401625) (lf 972878683977744396) (lf 5973401625) (lf 5973401625)) (lf 3309863)) (node (node (lf 2214846491) (lf 1080963973643943990) (lf 2214846491) (lf 2214846491)) (node (lf 34638576115739) (lf 1130534358689366042) (lf 34638576115739) (lf 34638576115739)) (node (lf 15504007363) (lf 8191327230915257237530) (lf 15504007363) (lf 15504007363)) (lf 98962086723595))) (node (node (node (lf 4630585349) (lf 7084387477402337886232) (lf 4630585349) (lf 4630585349)) (node (lf 127005875298467) (lf 1117004865827717196) (lf 127005875298467) (lf 127005875298467)) (node (lf 1630279) (lf 138003608961118) (lf 1630279) (lf 1630279)) (node (lf 1153054011731837104) (lf 7231979457584931782704) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1302667) (lf 123155772080156) (lf 1302667) (lf 1302667)) (node (lf 3154468903) (lf 126450951569498) (lf 3154468903) (lf 3154468903)) (node (lf 13893198023) (lf 7305703361494888349704) (lf 13893198023) (lf 13893198023)) (node (lf 17248952513) (lf 999917870841004112) (lf 17248952513) (lf 17248952513))) (node (node (lf 84023517546408279848181766) (lf 954862082821095476) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12416622757) (lf 1103512759717183496) (lf 12416622757) (lf 12416622757)) (node (lf 136354476007636) (lf 8191048005539336503318) (lf 136354476007636) (lf 136354476007636)) (lf 3342663)) (node (node (lf 999903581552459926) (lf 12214681654) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 35738356244527) (lf 1130494776941264932) (lf 35738356244527) (lf 35738356244527)) (node (lf 56631493189671) (lf 891820483057057824) (lf 56631493189671) (lf 56631493189671)) (lf 102263910383674))) (node (node (node (lf 319495) (lf 8412670144302153367576) (lf 319495) (lf 319495)) (node (lf 1515685) (lf 1008922871206690900) (lf 1515685) (lf 1515685)) (node (lf 5973352517) (lf 1130525565414785092) (lf 5973352517) (lf 5973352517)) (node (lf 2023603) (lf 107764488208452) (lf 2023603) (lf 2023603))) (node (node (lf 3288473609) (lf 7084387488397454164012) (lf 3288473609) (lf 3288473609)) (node (lf 8781505959783715651750) (lf 136354475212896) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6107603027) (lf 8191210127429340741640) (lf 6107603027) (lf 6107603027)) (lf 3178765)) (node (node (lf 12416393367) (lf 125356405981236) (lf 12416393367) (lf 12416393367)) (node (lf 105015642841239) (lf 137998105182220) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332690001951) (lf 891813891356016662) (lf 53332690001951) (lf 53332690001951)) (lf 83571943604235)) (node (node (lf 2886000675) (lf 1008908577555562554) (lf 2886000675) (lf 2886000675)) (node (lf 864796144030826654) (lf 1130500274633703462) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 16711999717) (lf 1071957877390688292) (lf 16711999717) (lf 16711999717)) (lf 9060434006))) (node (node (node (lf 1155211) (lf 9150593950447406153752) (lf 1155211) (lf 1155211)) (node (lf 102816082649251) (lf 8855473099850629562452) (lf 102816082649251) (lf 102816082649251)) (node (lf 113263389532298) (lf 138004682096720) (lf 113263389532298) (lf 113263389532298)) (node (lf 7986798679) (lf 1071975470918910040) (lf 7986798679) (lf 7986798679))) (node (node (lf 1728659) (lf 116559775957036) (lf 1728659) (lf 1728659)) (node (lf 11879686289) (lf 16643981418) (lf 11879686289) (lf 11879686289)) (node (lf 52232775720983) (lf 7231799293808627335180) (lf 52232775720983) (lf 52232775720983)) (lf 3162395)) (node (node (lf 85232590957989897410068490) (lf 7822338321638029361206) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115288719513) (lf 137998776270870) (lf 106115288719513) (lf 106115288719513)) (node (lf 53332622901280) (lf 909809593470238742) (lf 53332622901280) (lf 53332622901280)) (lf 774704900767711243)) (node (node (lf 55528894341157) (lf 136351925076026) (lf 55528894341157) (lf 55528894341157)) (node (lf 4765294659) (lf 138001058709546) (lf 4765294659) (lf 4765294659)) (node (lf 16175177957) (lf 882806693175001126) (lf 16175177957) (lf 16175177957)) (lf 15033171979))))) (node (node (node (node (node (lf 548869) (lf 15301640203) (lf 548869) (lf 548869)) (node (lf 11611185315) (lf 8412670166292385923136) (lf 11611185315) (lf 11611185315)) (node (lf 14161584323) (lf 134701583564842) (lf 14161584323) (lf 14161584323)) (node (lf 15906480301) (lf 999900283486847014) (lf 15906480301) (lf 15906480301))) (node (node (lf 42334217805837) (lf 1035911484293300248) (lf 42334217805837) (lf 42334217805837)) (node (lf 837765199679471754) (lf 14227947604) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 44535388921869) (lf 7969624018563054534664) (lf 44535388921869) (lf 44535388921869)) (node (lf 16577781943) (lf 7969876249829001691198) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161240211) (lf 1008900880974168108) (lf 14161240211) (lf 14161240211)) (node (lf 12953460881) (lf 1130485978969063432) (lf 12953460881) (lf 12953460881)) (node (lf 4353854988144777773078) (lf 7969732107153134878732) (lf 4353854988144777773078) (lf 4353854988144777773078)) (lf 3178785)) (node (node (lf 837755303000948874) (lf 954863182332723254) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 12953526453) (lf 1130494776270176282) (lf 12953526453) (lf 12953526453)) (node (lf 140752589668568) (lf 855768595756744730) (lf 140752589668568) (lf 140752589668568)) (lf 819749699509993516))) (node (node (node (lf 1597575) (lf 85772107743256) (lf 1597575) (lf 1597575)) (node (lf 56628540203047) (lf 12885770304) (lf 56628540203047) (lf 56628540203047)) (node (lf 125908377182403) (lf 134702926594110) (lf 125908377182403) (lf 125908377182403)) (node (lf 1080995317645164718) (lf 7231979454286396899370) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 253969) (lf 102265050841116) (lf 253969) (lf 253969)) (node (lf 130303739076749) (lf 126450951569494) (lf 130303739076749) (lf 130303739076749)) (node (lf 1695823) (lf 972852292208558088) (lf 1695823) (lf 1695823)) (node (lf 2056379) (lf 7969903274725300846660) (lf 2056379) (lf 2056379))) (node (node (lf 954848893111255172) (lf 8264961099116549947444) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 12282388627) (lf 1103489669972656136) (lf 12282388627) (lf 12282388627)) (node (lf 8120901717) (lf 7453340366678639755276) (lf 8120901717) (lf 8120901717)) (lf 3178801)) (node (node (lf 4228112411) (lf 9150593966940080570422) (lf 4228112411) (lf 4228112411)) (node (lf 32438948806682) (lf 16443179040) (lf 32438948806682) (lf 32438948806682)) (node (lf 6778798116) (lf 107764488110112) (lf 6778798116) (lf 6778798116)) (lf 837769595577647158))) (node (node (node (lf 1122437) (lf 864774698452910104) (lf 1122437) (lf 1122437)) (node (lf 1368229) (lf 1026932872340865100) (lf 1368229) (lf 1368229)) (node (lf 113263053914246) (lf 1130512370872401982) (lf 113263053914246) (lf 113263053914246)) (node (lf 811059) (lf 7969885249331675054128) (lf 811059) (lf 811059))) (node (node (lf 1695879) (lf 9150666010240467468316) (lf 1695879) (lf 1695879)) (node (lf 7449600047) (lf 868442) (lf 7449600047) (lf 7449600047)) (node (lf 16040845519) (lf 891813890416492552) (lf 16040845519) (lf 16040845519)) (lf 3219847)) (node (node (lf 711652314142883974) (lf 98963160743988) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 30239992635415) (lf 1130493675819008012) (lf 30239992635415) (lf 30239992635415)) (node (lf 1117015867454554264) (lf 6272631657866327261206) (lf 1117015867454554264) (lf 1117015867454554264)) (lf 3342673)) (node (node (lf 53330676293661) (lf 105565599039546) (lf 53330676293661) (lf 53330676293661)) (node (lf 11732417495893667069982) (lf 1130507971080994852) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 531485236082262086) (lf 118753162035232) (lf 531485236082262086) (lf 531485236082262086)) (lf 105559156588551))) (node (node (node (lf 1630343) (lf 83568924213272) (lf 1630343) (lf 1630343)) (node (lf 1515657) (lf 14227783764) (lf 1515657) (lf 1515657)) (node (lf 1663051) (lf 138001997496390) (lf 1663051) (lf 1663051)) (node (lf 1859763) (lf 108863999836230) (lf 1859763) (lf 1859763))) (node (node (lf 9731940489) (lf 8412580083304722071596) (lf 9731940489) (lf 9731940489)) (node (lf 62126769446929) (lf 1117018059967381604) (lf 62126769446929) (lf 62126769446929)) (node (lf 1744981) (lf 8191237149027105013768) (lf 1744981) (lf 1744981)) (lf 3326221)) (node (node (lf 14563877001) (lf 131953475846196) (lf 14563877001) (lf 14563877001)) (node (lf 135801968320663) (lf 1130493676490096662) (lf 135801968320663) (lf 135801968320663)) (node (lf 123160269275294) (lf 7231979443291280621590) (lf 123160269275294) (lf 123160269275294)) (lf 702645106632753163)) (node (node (lf 11208532131) (lf 123157785346106) (lf 11208532131) (lf 11208532131)) (node (lf 4362584096) (lf 1130511269750145062) (lf 4362584096) (lf 4362584096)) (node (lf 1974501) (lf 882795692287361060) (lf 1974501) (lf 1974501)) (lf 1106006)))) (node (node (node (node (lf 286739) (lf 15435874315) (lf 286739) (lf 286739)) (node (lf 125906229436579) (lf 12885606464) (lf 125906229436579) (lf 125906229436579)) (node (lf 15235342531) (lf 1130534359763107882) (lf 15235342531) (lf 15235342531)) (node (lf 62129856929871) (lf 882796791798988838) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 81000834017453136398098442) (lf 9150666008041444212760) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 24741897609229) (lf 7114276950) (lf 24741897609229) (lf 24741897609229)) (node (lf 43985633099788) (lf 7010438362724686807048) (lf 43985633099788) (lf 43985633099788)) (node (lf 991350) (lf 7969885257028256448574) (lf 991350) (lf 991350))) (node (node (lf 14295474323) (lf 1008900881645305900) (lf 14295474323) (lf 14295474323)) (node (lf 1466419) (lf 1103472077786349576) (lf 1466419) (lf 1466419)) (node (lf 5973401685) (lf 8191120057635816423436) (lf 5973401685) (lf 5973401685)) (lf 3178789)) (node (node (lf 2147721242) (lf 954863183674900534) (lf 2147721242) (lf 2147721242)) (node (lf 16711622837) (lf 1130507970409906202) (lf 16711622837) (lf 16711622837)) (node (lf 6913040483) (lf 882806692369694746) (lf 6913040483) (lf 6913040483)) (lf 94565113888779))) (node (node (node (lf 1335443) (lf 9150359763266782461976) (lf 1335443) (lf 1335443)) (node (lf 10847144912193109417990) (lf 8855392030659290234956) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 125908377182341) (lf 138001998348358) (lf 125908377182341) (lf 125908377182341)) (node (lf 7584202832) (lf 8781541985277836836906) (lf 7584202832) (lf 7584202832))) (node (node (lf 647199) (lf 9150503880653881835548) (lf 647199) (lf 647199)) (node (lf 1062944631225090188) (lf 1117024657037197398) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7449747535) (lf 828753600028393480) (lf 7449747535) (lf 7449747535)) (node (lf 2105581) (lf 972886377069412422) (lf 2105581) (lf 2105581))) (node (node (lf 954862087519273092) (lf 7084387492795500675124) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 1482805) (lf 1130514566271811592) (lf 1482805) (lf 1482805)) (node (lf 6510288921) (lf 7969885229540465754124) (lf 6510288921) (lf 6510288921)) (lf 3309873)) (node (node (lf 6375858207) (lf 8855464076158700388406) (lf 6375858207) (lf 6375858207)) (node (lf 102816351084699) (lf 138001997414432) (lf 102816351084699) (lf 102816351084699)) (node (lf 15906676933) (lf 118759604551712) (lf 15906676933) (lf 15906676933)) (lf 100064887128118))) (node (node (node (lf 13221601413) (lf 8265060162915189489688) (lf 13221601413) (lf 13221601413)) (node (lf 12416508041) (lf 9150621000632472748108) (lf 12416508041) (lf 12416508041)) (node (lf 1035941177349128326) (lf 1130525565012131902) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2056437) (lf 891817192172601406) (lf 2056437) (lf 2056437))) (node (node (lf 7600842271574581133446) (lf 7084369473998944649260) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16040468655) (lf 8855464099248444571744) (lf 16040468655) (lf 16040468655)) (node (lf 6510223437) (lf 999900281473581064) (lf 6510223437) (lf 6510223437)) (lf 3318163)) (node (node (lf 1253401) (lf 1026919677798596660) (lf 1253401) (lf 1253401)) (node (lf 531458844581576726) (lf 1130500272888872972) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 50033349713947) (lf 747680006884605974) (lf 50033349713947) (lf 50033349713947)) (lf 3244399)) (node (node (lf 87045020344130017658339344) (lf 954865381355978810) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 106115691372719) (lf 1130512369127571492) (lf 106115691372719) (lf 106115691372719)) (node (lf 16577847527) (lf 7969759141945038684196) (lf 16577847527) (lf 16577847527)) (lf 12886040640))) (node (node (node (lf 9739988966106397196292) (lf 1116976278525362200) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 58827831894059) (lf 9150593983432754987092) (lf 58827831894059) (lf 58827831894059)) (node (lf 99739700883462732043010058) (lf 134703731048522) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2007269) (lf 111063023091786) (lf 2007269) (lf 2007269))) (node (node (lf 1204243) (lf 112161729380396) (lf 1204243) (lf 1204243)) (node (lf 11216124835161333678096) (lf 136354743648356) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 5906276420) (lf 972852292208951304) (lf 5906276420) (lf 5906276420)) (lf 3260687)) (node (node (lf 1269787) (lf 8264979114614571089974) (lf 1269787) (lf 1269787)) (node (lf 9076626847213796245654) (lf 134702523662358) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14966964382) (lf 7305793441184017317910) (lf 14966964382) (lf 14966964382)) (lf 83568923705355)) (node (node (lf 11476983971) (lf 8855473085556978401338) (lf 11476983971) (lf 11476983971)) (node (lf 141300197744817) (lf 134701315129382) (lf 141300197744817) (lf 141300197744817)) (node (lf 61030076801099) (lf 8191246171619522560036) (lf 61030076801099) (lf 61030076801099)) (lf 9329000538)))) (node (node (node (node (lf 1106053) (lf 16107233392) (lf 1106053) (lf 1106053)) (node (lf 15369412773) (lf 12885639232) (lf 15369412773) (lf 15369412773)) (node (lf 1613893) (lf 1103489672657010736) (lf 1613893) (lf 1613893)) (node (lf 61030076833871) (lf 972868784883367974) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 112711552835717) (lf 8412526031313100505116) (lf 112711552835717) (lf 112711552835717)) (node (lf 24741830492172) (lf 123152416637014) (lf 24741830492172) (lf 24741830492172)) (node (lf 112713566560397) (lf 7969669054559328321544) (lf 112713566560397) (lf 112713566560397)) (node (lf 141303956299993) (lf 972881979022901310) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 12147957893) (lf 125355869110316) (lf 12147957893) (lf 12147957893)) (node (lf 3557187603) (lf 1103475376321282056) (lf 3557187603) (lf 3557187603)) (node (lf 66526963769431) (lf 891813890684928012) (lf 66526963769431) (lf 66526963769431)) (lf 3211559)) (node (node (lf 10537361549) (lf 100061598629942) (lf 10537361549) (lf 10537361549)) (node (lf 16711622809) (lf 137999044706330) (lf 16711622809) (lf 16711622809)) (node (lf 15504023779) (lf 999900282681540634) (lf 15504023779) (lf 15504023779)) (lf 11543085063))) (node (node (node (lf 1089541) (lf 98966247473176) (lf 1089541) (lf 1089541)) (node (lf 15503515811) (lf 1008918473160179788) (lf 15503515811) (lf 15503515811)) (node (lf 1026937276495052932) (lf 134704671424600) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 17248952559) (lf 101166881570864) (lf 17248952559) (lf 17248952559))) (node (node (lf 1302673) (lf 10469720092) (lf 1302673) (lf 1302673)) (node (lf 3288719399) (lf 1117015860944044122) (lf 3288719399) (lf 3288719399)) (node (lf 6375989319) (lf 7969741112153366380552) (lf 6375989319) (lf 6375989319)) (node (lf 17249018081) (lf 999910174259544138) (lf 17249018081) (lf 17249018081))) (node (node (lf 47832447000599) (lf 8855355988668131672116) (lf 47832447000599) (lf 47832447000599)) (node (lf 434212) (lf 1130522262853320712) (lf 434212) (lf 434212)) (node (lf 123709622493337) (lf 6272586621870053474326) (lf 123709622493337) (lf 123709622493337)) (lf 3350935)) (node (node (lf 12819095703) (lf 8855473083357955145782) (lf 12819095703) (lf 12819095703)) (node (lf 1126002723126591642) (lf 138003608223776) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1892455) (lf 104458973855776) (lf 1892455) (lf 1892455)) (lf 102260621656075))) (node (node (node (lf 1105927) (lf 112160387203096) (lf 1105927) (lf 1105927)) (node (lf 11879620745) (lf 9150666036628746534988) (lf 11879620745) (lf 11879620745)) (node (lf 5973352519) (lf 134703328395332) (lf 5973352519) (lf 5973352519)) (node (lf 2056439) (lf 1071961177267748926) (lf 2056439) (lf 2056439))) (node (node (lf 3288473613) (lf 8855256905078282829868) (lf 3288473613) (lf 3288473613)) (node (lf 12819226791) (lf 15033253984) (lf 12819226791) (lf 12819226791)) (node (lf 101553901350691461298487312) (lf 7453340364479616499720) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 3227913)) (node (node (lf 48930482233353) (lf 1008905279691817012) (lf 48930482233353) (lf 48930482233353)) (node (lf 105015777091735) (lf 1130512367516958732) (lf 105015777091735) (lf 105015777091735)) (node (lf 1826911) (lf 7969786155846221561878) (lf 1826911) (lf 1826911)) (lf 3252619)) (node (node (lf 1335331) (lf 1008908577555529786) (lf 1335331) (lf 1335331)) (node (lf 864796144299327662) (lf 1130525563267301412) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 15503777959) (lf 891813892295540772) (lf 15503777959) (lf 15503777959)) (lf 13690830859))) (node (node (node (lf 221195) (lf 10201284632) (lf 221195) (lf 221195)) (node (lf 90068884532267569981440010) (lf 9150611997831264501844) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 113813212455107) (lf 134704670638160) (lf 113813212455107) (lf 113813212455107)) (node (lf 8121147495) (lf 122058139484240) (lf 8121147495) (lf 8121147495))) (node (node (lf 1237139) (lf 954857686116761644) (lf 1237139) (lf 1237139)) (node (lf 16174686383) (lf 131956831289446) (lf 16174686383) (lf 16174686383)) (node (lf 14564368581) (lf 6272568601973985820684) (lf 14564368581) (lf 14564368581)) (lf 3227927)) (node (node (lf 85231410240267290920763402) (lf 102266795671606) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12416639157) (lf 1130512368188047382) (lf 12416639157) (lf 12416639157)) (node (lf 53332689952801) (lf 891795194960723990) (lf 53332689952801) (lf 53332689952801)) (lf 1116976279532273688)) (node (node (lf 8338730055520019054755) (lf 12483117114) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 140750441922736) (lf 1103512761730449446) (lf 140750441922736) (lf 140750441922736)) (node (lf 60480320979018) (lf 828755801064947750) (lf 60480320979018) (lf 60480320979018)) (lf 1035951068658057312)))) (node (node (node (node (lf 1597573) (lf 16644137080) (lf 1597573) (lf 1597573)) (node (lf 125906229436549) (lf 9150611986836148224064) (lf 125906229436549) (lf 125906229436549)) (node (lf 6778691653) (lf 134701986218032) (lf 6778691653) (lf 6778691653)) (node (lf 131957436235982) (lf 101166478917674) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 7527046280383705464964) (lf 819740901202378780) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 95119232770189) (lf 125351439925334) (lf 95119232770189) (lf 95119232770189)) (node (lf 112713499443340) (lf 101164196823048) (lf 112713499443340) (lf 112713499443340)) (node (lf 17249018041) (lf 8781623061066245931070) (lf 17249018041) (lf 17249018041))) (node (node (lf 14295474309) (lf 11543593004) (lf 14295474309) (lf 14295474309)) (node (lf 12148170915) (lf 134702523547656) (lf 12148170915) (lf 12148170915)) (node (lf 66526426882073) (lf 999900281742016524) (lf 66526426882073) (lf 66526426882073)) (lf 3326247)) (node (node (lf 2214846487) (lf 12214517814) (lf 2214846487) (lf 2214846487)) (node (lf 34638576050203) (lf 137999715434528) (lf 34638576050203) (lf 34638576050203)) (node (lf 15504007331) (lf 101166210138144) (lf 15504007331) (lf 15504007331)) (lf 1026919677798285323))) (node (node (node (lf 2483134469) (lf 7822257240352062128152) (lf 2483134469) (lf 2483134469)) (node (lf 8486322024707295297670) (lf 13690945612) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6912794691) (lf 134706147819630) (lf 6912794691) (lf 6912794691)) (node (lf 974947) (lf 7969849220534656024624) (lf 974947) (lf 974947))) (node (node (lf 1433739) (lf 125354795368476) (lf 1433739) (lf 1433739)) (node (lf 4228243499) (lf 1080990361923141722) (lf 4228243499) (lf 4228243499)) (node (lf 14966972619) (lf 792708306576998408) (lf 14966972619) (lf 14966972619)) (node (lf 17248821441) (lf 1071975465952673872) (lf 17248821441) (lf 17248821441))) (node (node (lf 84023517546408279781031942) (lf 8265096207105371308084) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1098979476296319140) (lf 1130534357481406472) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 123159866671256) (lf 101165136347158) (lf 123159866671256) (lf 123159866671256)) (lf 3162443)) (node (node (lf 35736342749213) (lf 131953610063926) (lf 35736342749213) (lf 35736342749213)) (node (lf 35738356211759) (lf 1130496975964553252) (lf 35738356211759) (lf 35738356211759)) (node (lf 65428391780423) (lf 107757508788256) (lf 65428391780423) (lf 65428391780423)) (lf 1116994971498381370))) (node (node (node (lf 581639) (lf 8486457120597125791768) (lf 581639) (lf 581639)) (node (lf 1351817) (lf 1035944469373567060) (lf 1351817) (lf 1351817)) (node (lf 5436383241) (lf 1130534361507938372) (lf 5436383241) (lf 5436383241)) (node (lf 2056419) (lf 972885284000301124) (lf 2056419) (lf 2056419))) (node (node (lf 5435957257) (lf 837764094731173932) (lf 5435957257) (lf 5435957257)) (node (lf 1450033) (lf 1035953265735155812) (lf 1450033) (lf 1450033)) (node (lf 6107619411) (lf 8781505937789120135176) (lf 6107619411) (lf 6107619411)) (lf 3195149)) (node (node (lf 14563877015) (lf 126455917625396) (lf 14563877015) (lf 14563877015)) (node (lf 100617327796375) (lf 1130525561656688652) (lf 100617327796375) (lf 100617327796375)) (node (lf 52232909938719) (lf 101165136740374) (lf 52232909938719) (lf 52232909938719)) (lf 105562176487435)) (node (node (lf 3422871587) (lf 102261695660090) (lf 3422871587) (lf 3422871587)) (node (lf 860289795624386718) (lf 134702523793446) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1892581) (lf 7231979450987862016036) (lf 1892581) (lf 1892581)) (lf 6040502283))) (node (node (node (lf 1269899) (lf 123155503644696) (lf 1269899) (lf 1269899)) (node (lf 6862972516324592599178) (lf 9150621005030519259220) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 112163810721930) (lf 1130534362850115672) (lf 112163810721930) (lf 112163810721930)) (node (lf 7986798647) (lf 1071978769453793374) (lf 7986798647) (lf 7986798647))) (node (node (lf 10403111059) (lf 94564040491052) (lf 10403111059) (lf 10403111059)) (node (lf 16174686381) (lf 136355548954736) (lf 16174686381) (lf 16174686381)) (node (lf 48934106488855) (lf 7453160222693544607756) (lf 48934106488855) (lf 48934106488855)) (lf 3195163)) (node (node (lf 102815008792731) (lf 918834385313693750) (lf 102815008792731) (lf 102815008792731)) (node (lf 136902151184567) (lf 1130525562327777302) (lf 136902151184567) (lf 136902151184567)) (node (lf 53332220182560) (lf 972859988790345750) (lf 53332220182560) (lf 53332220182560)) (lf 819740903416971292)) (node (node (lf 55528357404677) (lf 7822338327135587500096) (lf 55528357404677) (lf 55528357404677)) (node (lf 5033730115) (lf 1130507971483648042) (lf 5033730115) (lf 5033730115)) (node (lf 16175177933) (lf 891813892429758502) (lf 16175177933) (lf 16175177933)) (lf 15033524320))))))
set_option maxRecDepth 524288 in
private def p32976 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2fe47ab8f9b9eba0f841a083d69e533d6c0cd8f91016a0a7c60780790546309415a81bb19023d140db8b8100b62ee407080b10dd21b0c393828905d21a9c1f08f2907ad3d6e7c880b505461aa43538f5b05ae3d7e1ef83db06aa0fe27adcbb91f2202d41518c251f362cfc14f8c0f17f2017415a807905121a9c7af8f5b07ae0f847cecf4f18f91e5e3cb87149ef3069409c4f5b9f2202d41518c25053e303c0ee82b506823de47ad4f9b84b631027ccc2e91dee08a27cbc7590e293e5635486a71ee30f7c7b883da9f233e4405e8f949f232d8405a8f8f1772035403a86ab1f22303c1578f95037606dc0d98c8117022e740c68f9902a23e5a7ccc05b1e8a3d7c7bd80b1057a09045fc4f95816a3e3c16686a71f293e5e12b8b3e9f2b3ddc1ed4f938eb61bfa7c8cb61016a3e3c5dc80d51ebe0b3403a82890d4e0a6c1438bd9005e00cc01f8f7d173a063404486dd0d861bf47c883db019606ec0db848119022e0463a80f10a9a05e27c8c0b51eee3e3e35586a7055a0ac404082d31f153e2605a86ab0d4e02cc05b80b907b60c047c482ad1f1b0ac47c5c1e9050d3e2605a86a7016e02e41ed8301184a0f8479f80bb01660a24354809301ce11f463e8bb907f22cfc63a8f5f06aa016403d8bf9056e3d3a7c3cefd092e31b462f845118f93e1625f856e9f031d6439c4f7f8eb61baa05ac0b518813dee078805b1f013cee35486a71e753d26353818580fe06127a0cf49031a01f45b043d98cc6195c031806506de3d0205acf6d181e1a9c1ec80210046018405a80c3018a3ccc59f83db173a0fb45dc8f491efe30921eccf6d181e1a9c5dc83d9184a0fb41eb834106ae0d545c08bf900b6077415e825504c208a45ec8b3f0e2a00ec06d81511eeb1b0c369806e87b33db460783d905162f641468b61009a01f415a8f7b0d4e2ee47af825b167e3dfc0c5809b016e3cfc0c2834106ae0d545ce8b8117f203c40ee8f749eff01640708f5f056a01e47bf81bb036e06cc6408b81173a3d140a88f8381e202c47c0c6e90dd61bb436186c70d961c1c37f86f703a205e42ac813a9eff0ad403c86a707be0f6c1ab835507c22e045fc81510d993df60d98f329ef70f647b68c0f00f21a9c05c80bf01920acc16b82cd17f23094145828d17b22d84026809b03163dec1eb83e117723df412d8b3e9efb1b340a78151170203dc0a246cd81c23d7c02e81cf0e0e1c3436186cd0dd21cb405882ef099a31f27bdcf6d181e0f641668c2505162f6416b8bf903ba0acc1a083571702096c59f8bb91ef3017411487150d861b4c06e8f5f1eea0544001806e9eeb01740a8813904523dbe37c8f4d8ea21c6a79bc13900de1e6e37a87978eb21b4a1ecc90d1ec23db460780790d4e1e5c3cd88e3123e09bc7b783d907c23dd405c80cd059a30947a68bb887b31a9c1eb83d90d4e3db46078f6f07b60b5c1eb8f610cc6195c5c0836f1e6e0e0c1c089251daa20c27b7c1bb036e06cc6408b81173a153463a8efd1ede31b27bacf751eef0fb46204f7587c23db460786a711c6247c13787971ec201e46128f75037632045dc8f4501c23d5a7bac6a71ee71aa41ef8f7186f60fe27b7c50112093db63538f6381023d8a7b5c0cd0add3cde7b580ef01e23cda7b5c05b0d4e0f5c1ed834105660b5c09f8bf90df607741148f698d9e1c727b3c5910bed3d9638e80b10d9e1bc27acc6a71eb13d8e16982829ec32ee47afc19b0d4e06740cf8b9d170201fc7ac4f5d83ba08a27adc3d917013d6607f81889eaf0ba47aac0b11ea71c9c7a8c7590dd13d3e07282e90e4e1b0c37480b1095212ac7a14f4d8d4e038417487270e5a1b0c36686e90e1a02c47a28c810ad615c40e9818b1e9206145ce4f4b84b20fe27a4c18b031a2d847a3c04b01353d1625b84b31e8731b477e8c749e831a9c06180c507bd3cfe35380b701720f7a79ec4f702553cee05c80eb1e730fe41ed4f379e662e7279ac2171df53cce3538f3180fe0622797c4c30add3cb633b868e9e57146c4824f2986aa31021ecc35718810f5e1ec80c907ad3c9e35382db0c523c9606583da9e4714b43464f21860e0fe278fc6770d193c760b8818e8d23145c3484f1b89b613aa282c67d0886141278cc5191e293c5e342866d0d720dfc3524f15839a15f2789c1cd07cd3c460e383e69e1f1a9c1d983b506520a02786cf0b0cd50be618582f9019d3c2e01780310b41024604881988a0f1a0428c81370a0d3c2616882809e0f180c214849c9e0b143c781c4db09d13c0600d803108653bfe1d983b7010207a4169828088f3102c23c4efd810612f420584809df719cc1c3833e9df303dc0924ef78e2a1d6439343b78d4e0eda77ac0b70176159a779c067088d3bc63a886f89ddf0c7419f41ed8182031c01a41eb83d607b43354eed898e033a775c0fd09c93ba625484d69dcf03dc0934ee58d4e27da771c2cf0c4d11e604184bd08f115a6597854d1675159635f86b2843f15a40658564841f087c10780349dc319ec29886909dbf11a42a84edd83de09fa329c6610ca63b6e30386b29db319a432d81b103660db276bc4690aa93b5633c851f0d21041e08381829da719ec3484ed189c2138c01a4ecf8d22190c1984ecd8c1e18440584ecb85c618ca764c31907760e8a763c1ef05a208fa762c55909be1542761c2e30525290e26884d51485) (ReplayFast.packedGroup 6 0x2ef42a6825d07f2284a408c74f0c39202e7978f5f05763fb425a85f30c321d3c365871910162fd402e8fca901720442f1880b1fe22af2408c81115863fc67e58fef8a9a2e1a7f6c0791e5e3bf47af82bb172a2fb4639805d1f9612ec0d487190d961bb40588feb81c22ec24f7c0090cbe195c2ed89ef1fd62afe55f826d15e93fae4f780091faa195c32f85db036e3d7c05a80ab05761aac3548feb170e3f2c38a86c30e4e18f45cb80e50c5a3f5a7f5c6ab13de09ac7f582ab00f2002432b865f0bb602d405586a90c7a2bdc3168abf17e2319c0ee84b904be3e0c7ad817315813fae00486570cbe176c48d4fe9833a0634058808b1fcf1ba43ac86dc93df27bc0048fdd1632300c7f2c45918113f76353808105a60a0c7ee8f8e93df06dc35486a713de0b4c1ed83df06ae0fe27e9c0d705220bb27e2c07d008a026a55fc6a713e127be05a8c03097206dc7af8faf00123f5432b865f0bb6018c05582bb0d561aa4353863d181203943168abf13de3f4c22b84510172302c60081631f893f8e25a84b918c51b4605886d10de53f863658fdf8dda02c27eec07d036e1a9c169828307be0a7c1ab82689fb71d5c39d4fd985a62ff27e9c1b71ebe1a9c1ed83df07c20d0417787270d861ba438a80b1045e3f4a7ebc6a715e227bc13682ec9fab017402f8bea9fa705cc5c34fd184563f3e0eb82869f9707741154fc781c62e92055c0ab1f8e2c747e4c0db17493f1e1338c129f4b09b44f74f718d521a9c331865706de3d861fc83d69eb310042808444815702d47b9800917ba0b14055819b036e06cc5c580771ec102ae055807d00122f7405a8fc71ee22fec7e480cd1f963d647d24fcb83ba0b1402e8f5f17163f2c11585c318363bf460e85f30ade308c7e6c54d158d3f2e7af8b8b1ee60b1402e87190d961bb405881a90ade308a7e4c00917ba02d40558f7117f6077403e8fc71ee60b1402e86a70cc6197c32b83db07be0dec1a083d91f220dbc11480cf1ebe1c645c586cb0dda02c40d48c23098612fc2ed8c1b183a170c2f989ed02e62af27b8c6a90d4e0b4c7b84fc78d4e01dc03c8b8b17f63ccc1698fc1805e0a1a7d2cf73058a3d86609825d04ce3d827acc07d1eb102ae05a8f7300122f74162805d0d4e3e3c5a78f6d00ea2fec0558fa51f8e3f0405883df017e3d665d2819d033e2e2c7ac8b6c9f8f077403a82c500ba1bac37686c70d961c8c38c822b0b86306c77e8c1d0be609cc1478bc104ba304a7d2cfa5169d3f160248072815700245ee8f8f1eda2fec0ee8b4f016a3dcc162805d068208a438c86cb0dda02ac7e0c07503363f02055cbdd1f1e3db45fd81dd058a01741a082290e321b2c3768b4f00ea3dcc0558fc181623e9606a8ba49ee712d425c8c1d1dfa306a055c0ab1ebe2e2c0ce8ba49ebf01fc7ac40ab96da067c5d240098d4e0b5c004819b1ee60f6a004c0b51f823d7c16b86a90d4e00241fc83d707b60d041b081bb0366304c03c8b7104a63e92004c2c100f23e3c7b682d70d4e090c1aa824f07ae0f7c1f081bb036e02ac7b08009168a2d045a38fa716053d865d28bc1163a3e9c5b6400980f20a3406b8008815702ac25a84bb09723d847e1cefd18d53f067af8f8f1eda3e827dfc6f702713ef65c98efd17293eee037800302713ee604482e90e531b7c3ad87289f6f3ecc0584fb58eae1bda7d9c6f71f631d5c3764fa59642016c15d80dd17522e347d2815101e21bbc77881389ebf091c7af46cf8d9e1cba004c2bb05d23d5c393800900b6017c3618b6b16ee1c8477e82730be62de27d7c07700f22e227c1c0e501ba2cca7afc2d70d521a9c7c18f5e9f5b2e240d28b6a9f572f141458bfc9f471d6437a4f838d560b5c03e8f29055602d405b819b037606dc0d98fa100f20b047d18bc116ce2e145cf8bd701c212ec7d48f8302a22f141278b109f5301f40c58f469f4702d416b807d1e523e841608079036e06ec0cd8fa3174a2db461184bb1f4e3ea458e4f8380b63e0a7d4c24f18253e9e02d803b01b605447a8c06f01623d443694fa3816a0b5c03e8f291f4206dc0dd819b051609447d180e101ca2ed27d1c2c100f23e8c39386c30dd23e965b88c3d00b612ec0584fa385820bb43168c349f4309445fe47038ea21c0a7c8c6a90d4e02dc79c4bcb97962c4422a8bce9ec30b0403c8c1d17a22ec4639828b01c212ec7ab4f298d4e3e8a05ac6ab0d4e02d47c8807d1e523d8416b8fa105563e8e0f782869f433d847bb8c409f3f16dc2224f778d4e0fb41aa83d69ec33d847bb4f8986820f847cc4f779e522f645fc81d900ba3e4403e8f89016a1a9c7cf8c25059a0a746078079057a3e847bb83df07b60d041f682290e321d5c1ec86ed019e129c0584f77816a3e4414e8c0f057a01e402e86a7037632047a280b10dda1b2c38c8f5d06823dda7d0c0b51f3e30945dc86a701b62cfc7d081b71f463dde7bb83d69f47198c32b826106dd3e8616686a705f60f6a7cfcf2917b22fe40ec8f9100fa02d414486ab0d4e0b7c15582d3050e00bc7be8b9d00ee3e7c7ad80e117713e7e35382d31f2201f414380251f12129c7a280cf037632027adc2b700ba1a9c0588f570dda0f8436583d70e320d041144f299f2202d414486a7053e0a8c6078c2500f20ad47ad819b037606dc6408b8117723d1402d80e101621bb436587191e52)) (q (ReplayFast.packedGroup 6 0x1c9c36380b501560aec35586a90c7a2ccc31682ed1fae0a247b68b188d8f1c5436186d3007601bc22c8151176918665838b7708b22df21a3c0090cae02ac10386a70d8e0f5c33180a106de0d1c05a86a70e4218646028bed01020b4c141828707b60a240eb8bb1033606ec0d980e118e62e5425d80771eb5186602d86a707ae0d0405a82bb0cbe195c0418efd0bb6221c06682d309022f6c60180310972170c7be8a23101a08bc7d687190d961bb43a780b105ce1862443cefd01061a9c1ed80cb03761204019828713de2f6a390c6a716f22dac04182d3050e0f6c01980cb09011b1e10380a100121a9c363872116f22dac0418aa68e431b1c10380a10156002405a86a70cbe195c39080831dfa176c4438bdb154f0b4c14380331ee212041bd89b581960f7a443c6630cae221c1b78fd9154d221e77e808300b60aec7ee837b154e0334169848118062e8c01883fb0972170c070819f1efa26d44438137088a1cec7d78fe0954f3bf404186a707be032c0dd848100660a1c4f7cc03181a170c2808aa68e431a9c6028bed01020b4c1418287051200bc0eb8f7117623df41bd80e1033e2e541ef807703763d6c25d8c728d8f081c1a38c3100120d1c05a80ab17c2195c32f8efd0bb60aec61785c3157e24221d0cefd18cd0d1e03c8207014202d405582bb00120d1c5f68b6917423bf417584b917d50d1e05582671f06097403c8207014202d415d86c705162d9c5e887211dfa067c5e784b9068d081e05589ef1eaa02d47c785f3074227bc10384b500f602ac15d8347033e1b1c145872184ba2e7a363c1dd00ba1a9c13987210e461b0c36387270e2e3e6c1744fdd8d4e0e441c083d6868f077402e82bb0d4e3d6c058828b0dda1b2c38c8f5d06820d1c1eb83870662258a7c7c3a113de02d425a807b01560aec7c78f6d17463f741338b189fbb067c7d3825d177d3e3e4f786ab1f1e09741554f8f9f1e01f414483a113de081c05a84b500f602ac35382d3050e00bc0eb8f7d13e63d6c7aac0e101ba099c58649f3833e06945c143a193de081c05a84b500f6028405586a707422dac04082d305060a1c144802f03ae2d947be80e116c606747ad43a18d5609ac2f9825d16ce0aac1d049ef801202847b845b985162d1a103c00917c202d400480ab0142081c5ed85f30d5609741558bbd07430a2c48f42eb833e099c12e8b151f4e2ef2103cb69096a01ec15d86a701020b4c1418287005e081c7be8bbd170e06947b88ba11f4e099c58a40a180123f74050427597da170c63140a1814206dc7af80b501560aec00486ab0d523ebc4f783a10b720bac5f68efd1faa2fac25c89f304ea183431e8f549f9b1d6c36f4f558d4e2b244fd826d02e6202e7aa82ec84eb002405589f3016a202c13a49f381ca2fc213ac0b500123bf45f584b91faa02ac15d86ab0d5227cc17687270d8609d431e8ac293e70a2c5de825d17c1202e3168bf085d702d400481b71ebe02841d085b913de3ebc05582eb1dfa202c1458bd104ba30c2175c0b50b86077402e80ab05761a9c4f98fcd04e61c8439186c30d8e1c9c38b8f5d06820f5c1f082eb0c5a319a7e6c0b50b86185c30680ab0d561aa4353863d18ce2b244fd80e502e63d6a4f9c0b50b8602ac15d86ab0d521a9c1458bcf04be18f46338f83095e18b44f9826d13f527ce0ee805d0d4e2b0c4f98feb02e61b0c05887270dda0bbc36583e10e320f5c3f6c3411eb916e65c38b950b863bf45c943a193de06dc7af8faf0156002405a86ab0d5217cc1d08b870b720a2c5c2825d0fda18f457d47ed8d520b8c1fc8a268b7306dc7af81dd00ba0aec35382730e421c8c36186c70e4e1c5c7ae834107ae0f8417480dd123e1fb458443a1816a27bc0db80a100123fb42f98fcd17ea3cbc5f585bf0b7217cc1d042758dd21c84139827503b605cc5de80b104be037458a4fed816a27bc2f980a10b8216ec1d0cac70a9e192c1d08ee49fd71ba439080b102e609da79fcc671e5e31ea4f7c1b71ebe3ebc05080b501560aec00486a717b62e2402e85c318063bf47978f3f180a303425a81a90a9a02c437486eb0dda1b0c36386cb0e4e1d0438c89ef04520d041eb83e105de183456349ef8b86300c77e8c05096a1aac354801308ea183431e8ac885cb013404d40a1836e3d7c05a80ab057600244f78efd1e5e0b947ee8bdb181a2e2460284bb00f63cfc02e81b71e5e303435381a9014202c47ab86ed07c21b2c1eb8719068208ba050c1b71e5e30342a681a900f6017405080b11e7f039460440a1851201ec02e86a70dd61bb436386cb0dfe1d0438c822f04560d0400780131e7e0f7c0bc846f017e062c241808701422d327eec6a701020b4c1418fdd0fdb06dc35586a90d4e097c13382ab05a63ce2172c1b713de3cbc7af80b501560aec00482e5101617cc4848b870fda2fd2484c07900ba07747e582730e2e20463ad87228fdb02d400480ab13de06dc172880b0be612d4135807905761aac0d4854d0fda2424155825d04be204405886ed0d962f8438c8fca90230374590480b80f206dc7978efd1ebe2e545f68c730352077425d8feb1eb50b9603c8f2f1dfa3d7c15d828b101618b417182e510222e545f68c73035201747e584bb1ec93ec67d88718902317cc63d881100ba3fbc3f64811896a17cc63d86a910221b2c38c8fcb170e) (ReplayFast.packedGroup 6 0x3fd45d58c4f01b6054403786d90ea2418c4d150678c722ee2832cbb11dfa2eba831c70d0df2066c05e80590d4e054409c813d01de15640c3818b03a141863a88732a0bb2e8c14d8b9ea0af066c05e80590d4e054409c81cf01de415a054c0a902de18640d98f5f00b21aa45b28b7301b60b0c82e83f7209e0f8c3e6905f9ebe2d940d98b7307c606d45bf905303361a9c7ab82891e4e2dac13689c6a0bb3d7c0da8b7f20a606cc5b982c316ca036c0cd80cb019202f402c86a720b602c437487590dba3fcc5a0803901f2061c0c5808b090611f45bc848716f93dd67ba86e8a0b701e403a8b6b20b3410c5a05053896612dc5bc8efd16ed02a60d980c9017a016435383491fea2eac06d815100de1b4c36a87590eb61ba436f905301520adc15e8c1517fe3c9c821828705122d54017808920af062c0c35055896602c2829c1b31756036c0da8c4f033601647f98b5500ea02c4828c4b3095a12dc7ff504f982a0d245b6504d8d4e3fc61668ff0a09740144e24f7f802a02c47bf86c49f171a9c5e08bfb01023e2a1abc3571ff1412660680f7208d41168228b9c853707a414d504780c606e40a35045873e303a39ec7370e79410e03e86a7053a0a0a820c4a705d62fe481fc2cf207b18e4312503b9fce02c281cc6eb016140de06d8ba0a06b2fec1cf8c14a067020480a4b53831606341518b5285371a9c040829b050940c636581cea05f1b0c370502d81e204e2815c4df0ab2154a814c6a70366409e16683daa04b01e413850158d4e4052811c6f10162408625684b3096e0e845d8501f80b2036c0cf81cf027240767da870aa03303e479942e58e8e1cdc37342a380fa03a415182e48da31b443a3501583de0b441434ffd8ea21bba295c52b09d53fe635383ed07ad3f6637880b09e532e3c7af8b728f233d7c5c6464f86260cca30cc6a70c9e3fe430c87911ffa3d7c7ec8c1516e6016c5d5819f203a032406581b5189e40645ff82871e5200cc0f48be309022f1c15b8c4900f612cc80a501981c201e415a901918a21894314862b0b6e202c48484b717c6176462350198976406280ec7910d4e406e07c8188a0330ad403c80e101621bac614875b0e46094413981dd17c5405e1288c28a02b3e9c809cc2904ce2c92808c2431851403e1438bfe9fb33d7c3548fd9201e0fdc805500f8f22198c32b86ab06e60db411c8f2904860aac48f4fd98f22198c32b86ab123e40141b9836d04723ca47ec500587c24014772500b8d4e402a806c313074d3ff630c8ff90d520fdc7fe500ba00a27123c8c6ab010201f41568790a0130d244de4ffd9ffa2e0a803c05d0d4e3d741148fcf17113ff67fc8b8b0c322e3c1f18a268c333fe430c8f3917153f6612182aa8c333fbc33186571ebe3ff40d986191fb20dba7fcc64f1ff1400e1f68b8c9ff33fe47f786630cae1a9c48f82fb07ae0f6c0db8263049a0dba7fccee50cc6195c8018b8f123e0bec80282631ff140164de83bb144d400e1318f5f20060bec48f5003944e198c32b836d1dca30a41dd89bc8c9f193c772424184820daa800cc29048609245e3828b18293ffe1d08c489e4f01fc3538f269ffb1a9c7f78ff183660f7a793c285050600bc0648f328c9f193c1dc8ff1074e0c647fe8f5f1e4d3ff614486a90d561a9c5c4808105060b2416a8b8b173a2e5c31e862d15f53fe6126836a9fe33fc47fc8ffb84ba2e327fccb8505162e2c7fbc26317193fc61dc8ff10776289c7fb86a904c60fda7fbc6a907e93fc67af83b91e4f198c32b89bd06da09441b9464f8c9e198c32b83a506320c4c4de896306ee0cfc7938f8f1ebe0db2793c6630cae1a9c5c78fef1fe20f6c0db836f1e4e09040044f5f83623d7a7f9c07f0d4e3fca7fac07f0d4e00e45aa8ff381f2065c0c34ff1971a0dec1c389289fdf0b6c7f0c2cd01413d865c485f317293d5626e864a9e7702dc79d45698ad22c2279ccf5505be1aa43538f611eaa3f8416f80a105b6198c32b86a90d4e0dbc0db8f389fdb17443144feb856a0adc5ed4fe185be3f6605086a907f23c9a7ebc40100293c9e35383d704763c9a103c4b70966081a7d6c6a7036e0d5c1ef4f9b81ce3f127c7c0f91ef93d1e05b80bd1e8d3d567aa82db0c323dc60658f5b8c52178c31246198d4e186255fc063036e2afa7aac2df01412afe1ab814493e70c4c198474f93e62d8c0ce8b648b731d3c2dc8b4c954f05440374a23980a3bf460149ef81020b4c3538283050e0a240eb8f5a910f3ec47ae480d8eae1c623a7c291051a2efa365c70b0d871d5c36b4347965e3bf459542eb896a12e4103cbed1dfa2faa055c05b01623ecc09f40a1868e00241038bed016a02ac0508f710d862f6c03c8efd17d612e45b482bb05d62e821a3c0a100120d1c7b846c781ca02c21a3c25d068d1b0e04186a705a60a1c0198481019618661ed837b07bd0d1e02e8347040e028405a80ab0576099c30c8efd16f22f4459781d901ba00ec3a786c705da183436146c780ba1cac36586d70d8d1d3e144828b1eda301230cc2670c322f3c588845917a91b0e11587150d861b4c363c06f02a22ec230cc0b5014218647ee83470d561aa436385c30c1a2cac31e874f11211b1e0558f8303b2002432b865f0bb6017405a82bb04561c5436186d30d8e2cac01d806f0e9f05445d74721880a1292363c7150d86))) (q (q (ReplayFast.packedGroup 6 0x4540b487010dfe27545f987570eb61bdc384813b0a1a0742453c6a90d4e229c0e389e702d2162a0f3c15101b600340cd805903ce08b45c38077205a1bd437c87590ea21b4c3778aa701623dd45de8fb7807601ba7bac0db016e02f402c806f006e00e45a582a301362f7414f8fea96eb00e47db4aa7840e2fd40dd8be307c641045ee422d82a2036c006819b1f7e2a9c5c5822d170a0a6c5ba8b88845b054406d800d0336032c064805903b23cdc7dd82c50e962e7438e822c954f066c7df8aa702a2036c02c902d0dea1d643698f75169e00e40374fbf82a2036c15b8f369eeb01640a8819b205a1be43a8871b0dea1d6436980db019603247ba8f3700de0b14002803b1f3e08b611685b70c513ede0c680889f3f303c14d8bd89eeb05440cd80db16eb0af479b41e783ce00340cc8aa780b205440cd8aa7205a1bd43ac86d30df21d4438d815101b6066c06580c900b23cdc03782b7057a0b14002803b1f1608b482185b70c52303a553c15101b600340cd80c91e6e0adc15e8b8b20862e220f3c00d0316054406d8131033601645c3807701e240b437c86f70ea21d5c377870102ee05e40f38bed1dfa0ef65f5826f88b22fc20f3c0770336198c32b854d17ea06ec1b98be3200a0ef423580b0801b066c06580c9017a198c32b86a71ebe06cc0da800d16ea079c1378373206e2f8c5fa8ba1154e3e7c5ed8f27050e0a240178033030e12040c58bed00f63dd41f189a317ba418c821875116961b8c0444f7582a22a9c81b81cf0e1a1d443718ff301122d2a137cb75036a40cc81185d90e7209ba2ecc6a900f201ec5d18a230a02162460485770fc509be811903303ce2dd40da81b3033601641378bff1746036c0a885d901621bb47ba875700063efa2ecd0331746032c06486a9058e303c31485d90b12302460185770a022a727bacb7520662e8c0a880db1ee909be5ba81b3033602f402c86a720d209bc0a88ba917561ec415f803901f202c40c386e903161d6436e8089051a3f3a137d06903ce2dd40d9819b00b209bc0018ff502720afc7db507180b23d424ebc2bf056a3052137d02316ea05bc30c81b50366066c06580c900b21aa435390691eea02c415f82c104de2eac62886290bb216246268c470aee14044eb4f7580b23dd2834c0db20af037c5da5023a066079c5ba81b50366066c02c8c4f176e303406d8079057e408c05886e90dda1d643ab87070dee415c1f18c3d0492308a811c1b5204631cc77e8c6b095631ea0f3cb75001a06d40d9819b019602f40f38bf5189e2edc8198c0d187a01e415f824317ae3e9c811905f98e63bf462ec48118d6101422a8c5ca047032c06484b1096a31ac64086df8bb218a20f3cb75001a06cc0cd80cb019202f402c86a703ce40dc5f18ba102a2081c5538f9f17b63c9c1438289005e00cc0c3848103162fb403d90230eb61b7c0448b4b20862f741f182b91ead408e375870901620efc0e74f9f801a2a9c1038b75174205440d98be3206e066c02c8079057e3d42553c0391fe62d2a0f3c1e70e7312ec1118f4483cf2dd40d9805903ce1ce43ac86d31f3e00ec8118aa71755408e7cf803b03ce1ce43ac86d320662dd402c902317462a9e06d8aa6a0b70b1c607502383ce1cec3ab86ed033601640348079057e408c05880db1f063f3e1248ba49f3f079c39d87570dda06cc0cd805920b6090c7e78bc7173e01e415f8f9ea0b7079c39d87570dda40cc0d9819b17fa091c03c8bc72047016415f8ba91f3f036c0584bcb87c60bba0f3c1e71f3e091c06580bd00d22f4477e8481080a2f2a7e7d03317fa090c5df4f9f96ea01640d9834103ce3e7c8198fcf1f413e7e06580c9018602f46248efd0902311c01983fb0a023e7c11f4fcf80f22dd40cd82bf1f4e09445d441e7a0662dd40b786190366066c03d81e70be62ffc5d182c717fa090c7d38bbe83cf0d045ba80591f9e079c2db8f59204617645e78243185d408e5ec82431881079e06580c9018608fc31481e717b13f3e03d903316ea06cc0cd80cb0192408c314807b206601642db8f590bb2311c5d78fcf1805408e6288bb9181e3f3e15f8fa696eb00340b786191ebe2da48198b6b0ba62de42f982231701174e06580bd1dfa12045bb840508aa2dd2111c0cb019202a62e98628801b06d40d98f5f0336032402c80a9001a2d945b98b7f01b60b0c829822320b602c437687570e321ea606480bd0d4e3d741148fcf16d5088e7af81b3001a2dcc1618b6501b602a4331865704460dcc0b7861900b21aa41fb8b6d07c61ea482f400d80d2003481180db1f062e92811c0a9036a066c02c906905863cdc0a88bb71fe62d1403a906f0e3a1d2c811506f819202f43538f5d045241b67e78ba29e6f01647dd874b0e3a08a400780051e6d003605481b50336032405e80590d4e41a4161906d001a2edc0a88fbb0e961c747ae82291f9e30327ddc0590db61bec7dd506d81b6034c3d8cff31689003683482c30152066c06580c900b21ec43a886ef0e3608a4117800d0b6e02c4314906b89763d123d8d069058602a47af81b30cc6195c111837302de18640cd80cb0192016483590630f6241b417f8625137e2ee43068ecd1f633ec4117506d8d4e25dc79388db04da2e8a835c0a91ebe06cc331865704460dcc4d1506981523d7c0d986630cae088c1b981b500b2) (ReplayFast.packedGroup 6 0x1b74391813f16d60e7c2f98276845b079c0068b6300ee2d9406d8b730336016435482df07ee402c3668b810c2e1be20f3c0c9017a1a9c0eb81dd050e2daa098c059000206e40dd8b73001a2d8c5b48b6501b604c403b82c30cc6195c1b9819b01960324354871d0e2a1d2c3ac86f10e4e079c82783f705de402c3158ecd0c4a2e020f3c1b9000200345b18b6903762dcc161819b0e3a1d2c38c87570e621b9409f8b6b073e0f1209fc00d03722d8c03b8b6501b6032405e86a70506410c1448b75168104c603b82c30336032c06480bd0d4e1ea438e87190e961d5c378873101620f0c1cf8b6b050e00cc2408b7909522df2000c19b019201643318657026200040f3813f05460ee4161834906e61c2c41e80d3045a41bc5a2871920861d5c5d18731078120f60cd834905861c2c03b80cb01920164116906f0e3a1d2c37880b10e5e2ee483386248e5f12d425c9064845b0d2438583b90d520fdc50b822d12f1184e309822e8e170b0c006819b019202f480387190eae1cc41e342a3854600045d546fb8196032481e46f9858a016406e80b10dd21bb43ac87570e4e1c64177822b0c1a289a366c2b70196032431486250b6e18ac11586139dee0bba151c0c900021b345db813f03ce00340658b830546184c15b82bd058a2e945d18bb91eda0c0c31246138196032405e80590d4e2ea41f68ba501ba184c5dc86290c4a16dc31582ef0e561d5c38c822b1f9641b237ac2871745184e30580a0827f000400686130d9a04fc5c146cd83762eaa09fc0c9026200043098bb707c2079c06580bd0cc6195c35382a306e604fc37a82b7057a0b14366904e8deb3eec07880770336032c06480c300b2313406f84ad01621bac376875b0eae1b1437f87410e3208ac2db862918a2170c6238efd189215340bc818b0dea0fec22446f5816e02f402c801508de00dc01c8483013a2d5209fcfbb01e2066c02c86f504521c743a586fb027e14046238efd189215344d146f58196032405e86a7056e0af41628c150d9b2ffc62886cd05050a8e0f380010196032435383d706820a8c15b82bd058a2e945d18bb91eda1b3617f86248547016407886cd176212cc03b819b05451b360cd80cb019202f43538efd09022ebc0198501050e04fc5d186f9057a3d347ae461383ce0004098800d0cc6195c1dc834906e6268c802822d1705132e1318c3c845b0d24161822c877b07741cf828904e108b603b83bd175e2ed40cd805901be12ac11643bd80ee066c02c8efd176211ac151cbb501be08b605886ed0eae1c6483741e780022e820e7c6a713460eec4f1400183ce0a8c00081cf045a0d047fc8be0845b079c151800103762fd40068b8702a2036c0cd8059205a1bd43ac870703aa15dc5f841cf8546079c00080cb0192028431485d10779001622c8bea800306ec0a880db00b220f45a981cf0e161c343ab87510dae1bdc38c86ef0e5a01bc0a8819b00b2000c09d815101960324061805900023e2c61182bd1f9614042db844d1835000601c8005000200dc06d819b0196032402c82b709960bbc058822b031618ac30986250d99073e41e81bb02a2036c0cd805903aa073c0c5822d0dea1be43ac87510da61c9c377871b00de00dc00080050072132c61185771841132e0cd80cb016e032405e82b705d20bbc058822b051218ac309809b0c4a2d82116c19b01b605440e7818b03aa2d4c35486a7045a0d041eb883d07f206ec0068059173201dc078892f02761cbc453874b18461bc415b80b1099631ea5cccb85173615d44538b99027603bc028833d02d204925a9c6a90d4e08b41a083d7107a0fe40a880db001a066c06480bd00b21c2436986d70eb21d5c37a870b0e5607540e7892f17160adc174828905160a0c5c4492f831606ec0cd80f1031a04ec4538c2316be0adc17482891e8d229e2ac8fdd10ed20f611683410376054406d819b1ff230f441e8bc50e121b5c3ab870b03aa15dc61a483d801a2e3403b815101b6066c02c829b16a62ff47bd82bd016212b425984b7074230c2384c0591f6d0a8e553819b05461c240a880db05863cda384c2a3026200340de81e702a2036c0cd80c900b22e1c5f180f1205a3f3c80f86f71696062c3ab87311e8e403c5ed82bf07830e7c1e142a3826200340de81e702a2036c0cd80c900b21a9c7ba8b8717c601dc078834517c23f3c5a583c103163d1c144900f17b60afc1cf892f114e0a8c41e8bbd02d2076c5f982710e4a1c8c3ab875b0dee1c2409d851503a924be0068b8717c62f6c1cf8be10d521aac35383f705560cf4199892ea01f0a2402c9043053e2f745de82b900760ba40378ff58d861caa1e0cfcf169600345c381e702a2036c0cd80c9017a1a9c0e787010e1a0f041cf875117b61cb4141904305120ba45ee4fcf801a2e1c03b81e702a2036c0cd80c9017a1a9c0c681cf0e021c341cf875117b61b8c141828900720222453c0770336032c064904305462f6c5de82bf073e076c7a38289060609c4312872317f21d6c17590388e0303c403b88a702ed079e35383e103ce0d041eb8f750e013eee06480bd0d4e075c0ee900e9eeb0d24553cc4d0196030c22c845f188e310c223c403088d229e37f875b0e1207442b8821e8e030f8435381e706820f5c0a880db001a066c02c8b8717c601dc07883bb17c2210c453818b02ee)) (q (ReplayFast.packedGroup 6 0x3ffa09fc00d000240cc7d7819b00b2202a098c00120661aa4355813f026200241fb82070d9a091c15546f582a240b236bcfe318da12c463a46cd800240cc36b814f02a21bd446e897905161b3246ed04916d51bd662781b916e51b5e315800120661b5c37a88dd051a2a9c4bcc3e311d123760068085033200048198b8917fe1c060c683e311591b5e02c803b00de1b5c3ab872b05da2f2c1458bfe8deb0004819800d033602dc37a81b911ba2d9c5e38b85168e3ea45df839f0e01237612380008e731ba405846cd80021b340dc86f597ae090c61e46cd82a22d9c1218b7087430f8c1cf88dc827f000439c862b001a00048198faf033601640988009040e02c409f86e90eb21c9c5e59010840f275c15c8bfe827f02c440586e90eb21c9c5e58bff05162f1a098c223000300340cd80cb01920164098813f036e0e84312862b12f200045c38ba117c62fd4103807701b602c437487590e4e1b345e58bdc8d9b1bec1d0400181920e8409880bd00b21a9c00086f5176e036c37d8c2307c61b340eb81dd050e303237ac979019603241d086290b6e00340cd80bd00b21a9c37a8b8301b62d4c5e282870066075c24085d300f62e525e2cfaf17122e660ee85d296a712cc25b8fbc8deb25e406580c9074218a42db819b00b201dc5a986f520ae40842e946f5819202f435381d703ba1bd25a9c0db00ee00044bc80cb01920e84312862b0336016437d8b9916a602c41f18f5305dd2e6606580c90c5202f435384b3096e2dd41f186cd03ae07741438a2296eb174460d4b53819603241d086290df6174460d8459184100064bc80cb01920e8431485b7027e06dc0988001033601647948bab1f76313c03b80db20a2174a4bcc0cb01920e84312813f036e02f4353897905860adc15e8bff107a30524bcc0cb01920e84312813f036e02f43538be3057e0ae45ed8bdd107b0bfc14143a1827e06dc1d086f98df20b141638be28df32fe41618c50874341a409f81b7026200340cd80cb019202f402c86a90d4e0e845fc8b9d177231446408f4500ee02c437486ed0eb21d5c369870f0e321be46078287050600cc0eb81e9051212045ec8c7500761c242a685d30452080c0ab85b70682168c6208c7f039e1a8c50b85ed06120fda37cc00d173a01dc0cd80591e8a02c4375875b0e461bfc06580b7017a0e7c0ee827105123d040bd854d18ea3bf42408c6d080a0f1622a8c5e874341a409f81b7026200341d08bf5189e2e6c1e28c0d073e1be425a84b90f533f0c63946f9878a30340ee800d173601dc0cd80cb017a016405886eb0eb61c8c13b85f320bd0f160068b9b00ee066c06580c9018602f402c86a7050e00cc0eb848118e612d42e985b70b86112463543a1a0d204fc0db86a90f520fdc1d0883d078a1be45d08be317da229c5ee492f87c6285a37cc6f90d5206dc1fb80c9017a1a9c0eb81d91f760a1c7c58ba3180a229e1f1854d142d1be625d819b00b201dc05886ed0eae1c6435481b707ee174c11485c3068224bc45386f9176215340e7492f8b6e032c06480c3017a1a9c6238bff050e00cc22748a78df20f8c45381ce8df301dc25d8a170df2229e2a68c1c907b1aa409f81b707ee12ec006819b019202f43538b87171e2e0c5c58b8907c60a1c3e681d70df10e86354813f036e1ea41fb84bb001a066c03c83a1170e2e3c5c18b8b03ba0f8c37c47a9897641a400680cb017a1ea430c8b87107a3d8477e84811726101422a8b90907b00340cd80cb0192030c05e80590d4e0a1c821803303ae2d0c03a85d30b6e170c2248b928f5312ec834813f0336032406180bd00b21a9c03b80b10dd21bb43ac87570da61c641d087a917422e8c82e82870e1200bc837814f068205223d4c4bb20d2066c02c807701620e841e286ef0ea21d2437487590da61b7406480bd0d4e1ea42a68c050506410c1448b7516b11ea6834819b0ac615dc604800d0192410c14d8199116e07140c68709168d0f1606580c9017a1a9c2338481006610141438c0108aa288a1d0c4bb20d2066c02c807701621bbc3a88733027e06dc32f8657078a3bf42ed813f036e12ec0cd805900ee02c437787510e660f1477e83a1176a11645d743a1826204fc3548589036e12ec0cd805900ee02c437787510e660f1477e86a70f520e7c4f889e70aee0e842e18bf08f533134398c459188d0f160cd870b078a3122385c6a7073e278c1e489f70a9a152c2f88bed0dcb0d2c30bc3430c95079e35381e7175508b62f989de83cf2ec41cf85f30a9a277a09fc131000200340cd80c9017a01643538b6316d22dfc03b81e720a608b45b58287006604fc5c082c50c2e174c06e80d320b22db230bc0cb018616dc2e1844f16ed04fe000800d16c604c45bf80bd01961a9c064822d16d62da4141905303ce01dc0cd80590c5218942db813f0ba60adc17f8b6c8ba73d94115422d800204c45bf905316d2079c0068b6300ee066c06580c900b20af42e98b810c5216dc115871d0e961bc411645d3800204c45bf800d16c6174c5bc83c58a9a0a8e2f98ac6845b02c409fc0db16c904c600081b903762dcc5b2813116e20f8c1318b6c826300040dc8b6903ce00345b1807703762dcc1618b6501b6198c32b83730336032c0648059026208ac2db822d0c522db45c085c316ee3bf45bc84b501621ba437587590eb6) (q (ReplayFast.packedGroup 6 0x410c4bc4c51816a3142047c30b0106023c0668481080a3d348198bbf08aa30027a6c30b0106023c066848100661a9c38582c91e9a0a127bac0dd1f913d360ba865706163bf432f85db01061204202847d078a25e635486ab0d4e129431e809912f205c44fb89f10c1a27ea1e2c3c518d9023e37a808f20662efc63ad0331fc916fe2df864a8deb037406980df181230848218b5c811f05d41dc86f90cae0c2c77e865f0bb6020c83581a900ee016435486ab0d4e02c437487590dba1bd43858283050e0a24019847f0906023c0b889f713e218344fd863d20861c9462ec0390119023e241828900b202c437487590dba195c32f85db0d521aac04787252086026431e897991922314460c60d11811c965ae845916ad1c2e7f28bbe8deb020c03b86a7181e0a0c1438289006607a423f8bd909063e1c01d808d16c1152e05886ed0eae1c642e9822f03c20d2c325430b82ea15342a5906b035201dc02c8c7101be0c2c15980b10dde1d4439986f5180a1c2c7f78c488e1715346388c750d521aac353839f0e160b2c4bc470b8a9a1c2c63a46f5a0d601dc0d48c7101be016415980b10de21d2c3a980bf18ea1aa435586a705a640541648c4917da18f460e862d13f6186c1ce85f18b8216ec325430b8a9a31c406f817518ea152c83581a900ee000402c86a70616132460282c101621bac37686ef0eb61d5c3a887230dee1c6439985f10e4a31241ef834106c231fc37a8bb08e4b0e7c39249798c7a307431689fa8e4b31c435486a70b122ec4372c57713cd17c616080010d4e2fb42f88c4907be0d044bc45f197da077416081a900ee0e7c13b83c90be21b92264c0590d4e020480a828717da009401981d7058a174c2db844904e90c2e2a68c7101be05d463a906b035201dc00080590d4e132421e830b180a0b0405886ed0dde1d5c3a887190e661c945e283df068225e45f68355186125e602c8f5c8e4b153463a8c710d521aac1cf870b0e4a093431e47258d4e27ec316824d18391c2e0d482c10e150c2e06380c102ea153463a906b035201dc00080590d4e40541438bed005e075c0f482c517a202c401d86e90dda1d643ab86d30e3201bc114814f068205141ef8c7f069231220bac30b02ea020c77e84c118b91b0e361872482eb0c2c639854f02ea01dc02c8c7b01be12a44bc82b305b20b6c16a8bf5189e30340ee81a701621bac376875b0eae1c8c38c82771eba17d4372497992f23d6a62cc2ef1dee3d724bcc30b18f6131422c8c6a87b30fb461e430b86160b6c7db830b05b20acc06680bf0a9615340d4817500ee0f644bc8efd0902101462c845908be315262ccc6708aa31624bcc05918e22fb406f84ad03ba02c42e986eb0dda1d6c3ab87230e3209dc11485950dc90f6618582d50a9a3d32185c30b1eb50be617c83ed07b10c2e0ba830b0a9a13142608c631f4225e21d0c28d07410c2e18582bf1f5a15340d4807700b231c406f84ad01621bb43ab87191eea18a42db845918c61b7c7e58bec9eeb153463884c508b2318a7a9c14f028d0c2e2a681a900ee0c2c7ce8f4d9ea6288a185c6a7180a020480a82871e9a075c7c5417582e605c40ba830b1eea3ea416d8f91189d3ea65bf80010d4e3e4462783df07b60d041f088dd176d3dd67ba8fa905b63ede626845917893ea67d48fad89823d6a7d4cf750a9a0c2c0ba817100021a9c63f8c4905b60f7c1ed834107c223745d8430b82ea05cc1858f91189e0b6c7d68c3c9f2301dc353839f181a020480a82d51f3a0a1c5fa8c7303ae07a41618bd7007631ec02c80df0952174c05885b70dd618a43ad84c50d8a3f5c635430b8d4e018c7ba8fa9178a0b6c00083db1f5a15347d080830982033c312830b1f213ea67ba8fa905b611646264fa98d5615347d08083098211f42408405094a018c00080cf01d211646268fad1f213e8662482db1f5a30c27bac54d02e601dc353839f1eea2efc040901505aa0a1c0eb8f8b1f3b1a9c04082d5050e00cc26084809f1701646318c7117da131406f84ad058618a47bdc5b70ba53dd61cf8f538a9a1a9c7a6808309821204019845918120b541434f4d88b231c27a2c6df18cd3d061cf89e2800341a40004f29a0662ff2379c6f301613b361cf86a70be627da63fcb7f0a9a2de2121c243057e0b0462386df18a1090e8198bff18061b7c12146c98eae1b225cfc243173d2f166238c4f1dfa15346244bbf944615346064b9f97fe0b046284b4789022a9e22a84051885003602c815102750006000824d001925e635389e313b615342808b7888eb18647b08b9c88db17cc23a434d8a9a22da121c2bf20b5088e15f839f0022004c0be846d04ed0036006800104a2304a006c00104460032098c39f138d00360068001026200248198bab17462e0c1cf8131000240cc35586a71752090c5cf82ab0516238a1a2c34d068a192a366cefd18e504fe28080aa8263000406580c902621894004813f07c6405a09fc1310002032c064862500121aa41fb813f0d9a40cc103800d1f5e066c02c8f9d001a00048198faf033601647ab860f144d1b361718a2705c61a9c4e38001206609b47d0413f8d52000406580c90262189400483f7027e1b3451448dd82a2407a366d03307c640045ff413f800240cc06580c90262189400482070d520fdc51483e318a204fc25784b50972) (ReplayFast.packedGroup 6 0x2403b805901820334253883d189e311c0d48efd098a312437c8c5101621ba437587590eb61b743a08c55000e3e141518bfe9f0b1a9c17b828316aa0a24243808c98ab11b42378bff090e0bdc5aa483d894e1164004807700b21a9c0d38c550df202c437586ef0eb61d443a08749107a3bf47c28f411f0f1aac7c38563099e11bc51f8a2305ee12827c3cc73181a11bc17b848716bd3e1622c8059001231542538077034e1be4058883d0dde1d443a48f850dda1d5c38c80c707f6004c22585b704553e160d384a71ed72fd42b18577174120f606680c10012197c32b86a718da176c4f18ac715820e7c3068c03107a2b2262ac1a7094e033406080770d4e13042628c6317d60b0c05886e90dd61d643ad86dd0dfe1c8c3a083bd08de001c1118b5798060bdc1418b57051202321dec2c30176030403b8483090a121c62a8b5705ee013c60183bd013d3d362ed8f3d8b862b0279bcb5505ee2ffa31cc5b70c721882772c0c70cc6195c07b814d028e05941b54c7598a22dd616d80011f29184e0588fb3027505d600080590d4e0b6c1ed83df0c4a18a41f083410c5616dc2e88b750c262faa004c009000205d42b74c4382de1a9c0ce874f17560d841ef4be7810612020bac1750012130c2638be7188e028400080cd0d4e05d400484c318862f9e0ba8009098e116462680a100020334353817508b231345e7c3db07da30d25ccc62d10152d761a489718be625c2385c4c318cd05d68348174873b31c463e85f307391b7e5ae82f718110e7621e865f0cae1a9c1ce8bf082eb00240008f8502e917c60418481080a009c23e86ab05961c2c0674175801200040ba84a70add0b6616c86de8b7f0f8c4e241758be2002400081750b7e3b345e745bf82ea002400081e30add09d6165903c83cb01647bd41e38986131c63641758be22f9c76681e30c160e7c638824d02ea30720f1cbe7087a17c415f8077034e016405886eb0eb61c8c0f18bed04ea2e620f1c60b0cae10f432f85db073e0afc03b86a70a9e17cc13b89ed03ca078c2df4c5d898e02a616c80a897e7131c81f4be780121164000856f154f131c63e45f180122a9c2f84bbd89563022553c0011f0917c6004800109962a9c00480010be240cc63a8c5c93f700042b745f193f600240008ee5177a17c45e7cf2f18c517c600481a700ee2f3c2a785f0979f00047978bea8be30b1c02c80b100023dac04080010d4e0a0c143828903ae07a479786ed0eae1c6437487590e1e0b1c02c8bcf007608041158229062217c25dec2c7034e01dc02c80b100023cdc7b580810dd21d6438786d300b21a9c14182870512007401781d703d22ef401d806f0402053c197845b08aa2fcc79e8be69e6f020402c80010d4e170c2b780cd050e075c2e94ee580023f9462ecf2f180527ee00484cb13f52a9e79786d693f700044fd8f2f18d927ee22c8c7c92f31bb43ab87190dd21d643698c0f010240545fc83b90df2000402c86a71f3e0b240ec8709050e08a40a78025005e0d041a4814517011b961a48f368c2f185c63184a918cd185e25884ab18e1170615c82c317b916ee16a8fec8a9701643538beb1806020416a8fd0899700041ecc4c70add0f262e185d282eb1aa435586a70c5a18f44fd4009801205d41e2cefd18d6116463d4175801205d406e84cb18450e762ed834b8b8627b217bc2c9208505d60048c7305ee313c0ba800901420c2e00086a7059a0f641ed42f782ea002464082f720663b3460642f780122fd40ba8c81096a01dc0d38059058e02c437787510e66153c17b83c91dca0d2c1a185ef0c950bde03b81a7058e0e742f8854a84df1a04325408f81020b1c05886ed0eae1c64353880b05120a140eb85d3045217042dd8616801341a40478175061609bc17b83c500123eda1e2c17520d6023c185826f05ee31441e289791dfa1aa435386e4878b01dc0d482c102e20f144bccc4d0e4b3ddc61a43c58596016405886e90eb21c1c77e83c485ef0e7c12682f70e4a094461a47258d4e3bf435486ab0c7a27ec316845918350bde1288c4084df05d4185808f04de0bdc04180cd090210147f0872517890bde77e826b07720e7c16e86570cbe176c35386f513e227dc30682f713f509be834817520d601dc0d4808f04de3144160805901621bb43ab871906163bf435486a712f22a9c372c459175e16243724aa780ee06a41608059016205c45534c43988e0f6c1f68c2e92f325e46334aa78dd21d6438383c5800211641e28577175d25e6160800100b21a9c5f88c4d03ba170c1ef834104610f163538c4707b60f840e98bae84df05d4185808f035201dc1cf83c50d4e27dc32b8efd0cbe176c4f8860d13f61aa4355826f0c791c2e07484a484df1a9c32b8efd0cbe176c4f8870b0b8609ba385c263185d0f161e280df18f90f165fc81dd057e3bf4041906b00b202c4375875b0e4609c437a8c25078a0a342028b61092e11fa37ac2631881023e00086a7011e1bd48198bbf17fe0b5c1ef83db06820d841f08b6b174603c428088dd02e2276a37ac08f0616020c38586f5019a0b4c2408aa717891c9622a8c428deb1c2c0ba808f18a20c2c00086a70dea1c9437c82bb058a0f6c5ee83ed17c11c9604186a7050e00cc23f848305060a2432b8efd0cbe176c83581a900ee016405886e90eb21b7462e8725092e))))) (q (q (q (ReplayFast.packedGroup 6 0x3bf437c80cd018201dc02c86a704463144624862d1586202c2f9828905062ffa111c009009a001435486ab0c7a033406086a704460a1c14181d705120f143928bf8878b01dc02c80b10dda1d5c38c80091eae08a41a081ce844701dc02c80b10dd61d6c3a087230dfe001435486ab009a18f422c800902de1a9c3928f43181e411411189e109a211ba13ac72518d905d600286a90d56013431e8009182a30943f7827513f6308c0ba81a700ee016416380b10de21d2c3a986ef0ea21d24004856309aa186a13ac005010240545ee82c7034e002403b80590d4e033414381d70ba605d6563860d1591013622c80010d4e013416d83df02ea02a41aa8c7882eb001413a83c502ea3fac15b85bb17d50f1600086a705b60f7c1a0807700b2131c2628beb18d60adc0d489ef0162221c6014275983613142dd82d902ea0f145fd404d88b20024353804d206602a4262873a809b11643c68001168e09d422c878d168e002403b80590a96311c5f18efd0b760adc6248bff0162077437581e50eb618a430f86ff0e8202fc05c862b10160a24146828b16aa2f1c026809f0136120c0c5847304da05ea2a5c0090d4e3d0403b805908b21e3415c80b10dda1d5c38c8b470a96300c03385d108be11242018c008a970b542dd86290b6e152a5a3c00900ee016435380c1019a131c262873117d6311c16180b10dd21bb43ac87570e4e1c645a385b70c4218ac40582ef0512073c14183411eba300a5a3cbeb00b23f2c2a5478d800a00243538c1b098a16ec3c6483d989217cc56147ef8d4e1e3681a89e28e4b18b456445f1819a030435382870506075c1448f9888db3fac1e2c2bd17b90be62ca85f884873b9460540058002001481982cb0486129c17c846d1e8a17c462884b5078917c68358009000208b47978c6688db0be425384b1078b17c463842f9894e12ac25784a91e860b642f88c628487090c002872505f10c2e2638c7a85f3090c62680090d4e3d041218005054740cc6044243800a0b2c0008243034e310a13ac56f0e61090e1218c55000a000416586a707be0d841a083db1eee0ee4185903300122dc46288bcf0c4a0be418187ef04da1e32121c30b000a000413a824301520a8c6278f2f188d0a8e8198009000215bc116c6a718d630346408efd073e08b4639424380ee01641858005059609d412180b120660024794883d054509d61858005206601dc02c8b4704ea2e7c05886eb0eb61d040029033000215bc0048077190230341e2846d18e509d613a8004968f0c2c0029033001201dc02c8f29173e02c4375875b0e8220f45ff8c5108da31240418b46907b1bbc3a88749000a40cc004883c8fa3121c3e84f29800a0b2c81e830b800a0b2c81980010d4e0c2c1dc83df1eee310c1a0836108b231e405a8b7180ee01645fe82c101621bb43ab86f716e240b40a88ba898f31314617446d880211b262ac0051eee3ca25e7c6a713c50a8e5ff8c4718a23bf41518c4892f340cc41ec6a713c6158c1cf857717451cee6238f4118051cc60d381a9189d0c2e185800520662ff4614870f801213263538f4086170924002c001000a0c2c25384c9207e02d4835870b89723cfa264c4a7095615bc3d4430b8e16132400280010ade0c2a264c4c90e17001435382cd00022f3a264c4c9000a1a9c166800107b60fb41858f2f185d0c2e38786a90b121c2c185470f80020b3435383db07da2ea2385c0090dbf15dc55c44c9800a000416686a707b60fb4264819d175113262648005016a1a9c166800107b60fb45f08001000a0b3435383df068201dc02c82c50b861b32264c001000a0b3435383db07da132461a46cd9f6202c2264c005098a1a9c166800107b60fb422c8c2e800b0014626800900021324253856f094e1b7c8358c81097212d43668f8a8dbf129c81f44c9899200144fd80090cbe195c26184c7154e1c2c7a68bf0899300145f881a700ee0164002870f207e1be405880090d4e1cc463e8f411dfa10f40d3807718f61b7c51182c909911b7e033800900021fd436f80cf0592302236fc16f01d21b7c5da8199069b06341a647318012000432f86570bb63e2c79e873a8e1f069c002800900ee016435380c1019a1cc437c80b10dd21d6436e86d30e1e278c1cf8c090dbe0a6c143828300722f5400e802f03ae0a2438482010112053c197818b02491cee00486a71e8225e2398c0cd034e001403b800100b213042628c7118f62fc463382c301621bb43ab873b0c723d645be845b1dca31e2002c005107a00042b784c30e612d5e3ad8740800b001425384ab095e12a481f8f42800b20f400080050add11f604082c9019d0ef6041847c800b20f426184c70df2001403b81a700b202c4375875b0e821c8c37487590dba12fc26180cd01820024353845903c6318c1de847308de17cc0038b56907b002403b805908b220f43d48f6b189e2f8c62381a900ce3bf4624903f0df2314405886eb0eb61d047bd8c548f5312b425487a89ed7069c41e8459001201dc0008059207e1be405886ef0ea21d247c58f6b1dfa01dc0d38059016200243538f911e821bbc3a887490dd61d6c3a081a7001201dc7c34f9180ce01dc0d380591ef70fec0098f7b08913e2e32f86570d4e31b42ed8ac113c62b1c3f8860d073e2b2460182c91f0b1a9c0408283060b0c14067483d88b2) (ReplayFast.packedGroup 6 0xe7c056826104522c52056c00f03ba05f45f6854d17e902a6354826307e9029e00082611649001637787510e92129c6028b89180630246068ba30a9a15dc2b084fb0485000635380010152078c00282d707be0d8480c874e800b02a400086a706aa020c00281890062120406684bf07b60f7c1f0834101dd00161aa808308e6078c05380ad0152001400086a7170e2e2c1518b8905a60f6c1ef828707c20d04019827509010a8e239800517162e1c1aa80a90142078c05380ad0152000435382db09820f6c1ef862507c20d0431582a286ab0d5423980a9014202a400086a705b60f6c1ef83e106820f64077c6a700fe00040c480ef1e92062c7af81e308da23740d68bb688db2d940d18b7e86ab11cc0f180a7015a02a4002800100b21a9c5c38b8b06aa02047b682d3050e0a241ed83df03ae3e221aac00503c6029c05680a900021a9c3d48b8905b60f6c1ef83e106820a8c315870b0c49078e3a9800101520d5423684730152078c050446d8ea602a4236800106ab1a9c16b83df06aa00145c6446d8152198c32b846d09663d7c7ba84cba05241341f6836e8967036c0028b8288db02a400086630cae1a9c25982b307b60f7c1f08341099601fc7af8f4903120dbc0c5802f01de0fb4143846d0be1132e35380a900020acc1ed8005170e0adc8018b8a89671d4c23980a9077200145c58b95170e12cc25a8c74896700145ca807b0152000402c86a7016227bc37687a917121d5c16d87190fda0f7a239c0a9000a000433186570d4e0b341ed83df07da1e441b740a9800a000435384b301523bf4041800500021a9c26580a90106000435387ef031200c43c6848083cb14044cf41e39dfa001400084c117ce00c42028f33172211545c940a9815215240f180a903ca1be43a9800500022e743d48b8b172a2e4c5c3807b096a11cc797822288e7037404080050c32016435380b10dd21bb43ac87570da61c642a58b6306921b34114860d03ae11ca2a5c0dd01ee019c040800500b2152c384806f170a00dc01e81e9006a100c5c8454b8002019c7a941e5815207942a4d0330ea61ea2224c74117010d0e60e8bfb0be630920f2c1e301521be43a9843d0dae00145ce8b95170e07940d08b8283cb170c03d80051716037402c85d303b23fec5c240a98a9602a40f1854b08921d4c2e0800500022e545c3856f000a2e4c2dd8b8903ba18642fa807b1716037402c86a704462e6c5a985d301620794376861f0eae18ac38c880b1eba09b433f834313c6152432547ef800a11645cb420793ae081c5fd470b898a2e5c22c8b9283c7001400086a70966078c00280010d4e112438580831dfa12045c9803103111c2e224870b03c6000480c87ee8ea71a9c03f87528fdf001400086a717261ea4033808105920a0c17e80ce8893000422c901908911ea600284748be32dac46e8ba2889300145cb41e3800a078c06080010d4e17c20f1c24d000a11640f182230e161be43d441e3819a030400286190002078c79784bf089217cc63147a981820004353901b01be129c06680c1000a186402c86a717262e7477e8f61172a0a6c17b828300f62e145a18289016200ec2438fe701191e3635380c10ea7000480d47418be62daa39dcc0f0b862f6a392c6ab00fe01f40418b4309421f445ca470f85862f6a259c4b3171d1c2e81f854b800a131406080010d4e152c22c85f1a0362e5a2a5c00500021a9c265d01b172504fe1a4813e896701fc80d4449800a00043538b9318063f040c44223835606bc5bf8f5f173500265f18c510cbe195c2ed8c470b862af2002d069000a002411180a08547016462c42238446002425382db1eb5073e1f189c28013088c2538001001241442b78c4e80131c3c004404d839e285a004c223009a00140048001054641ac1e2870b0d5231441fb892f1771111e1c0836a878b3dcc61242a3844608b45de8a230966132c606422d894e3e742dd861684470014111822d014109d602c85f0845b088c0028b7484470134626870f009a0a8c02682230e1e3132111c04d189a01345f88447078a01dc02c82750df202c411180090d4e1c94040822d0a96031406685b70e761d04563860d10160a24224803305091d0637487590e4e2b1c3068bcb175d1cee2268c6c8e4b088c00280090d520fdc4978ba28a97020405886e90eb21c9c35386cd0ba60d040eb81cf050a0a24174422d8102088c353822c88e70a14144880a888f00240268275088d08b6143822d0505111e32b865f087a176c5f88f3d18f90f160d3819d175509d613a800513ae088c02680090cc6195c35486a717e231340ee81a7073e0f141458bd504ba0dac1f981cf138509d6111804d0d4e2fc46048c4d0586020416a82870506069c116c1d705120f12111c04d000a3082026c04d095612bc25487a909963d0a0bac39f069225b2026c005009a02840268175000a1aa4355863d00121c94026800908b2001435486ab0c7a05d413a80670446117c2238c5e844705d400286a90d56013431e84590012088c8198b9f08e6069c116447398a2311c5ff862d1dfa20f2116c07700b202c437787510e9240cc00286a90d56013431e8459001211cc2618979045911ce3538c6d180618b41cf89e0844705d400286a90d56013431e8459001209d426187310012116402680050d521aac31e817504ea)) (q (ReplayFast.packedGroup 6 0xa2400285c1034e01dc0be8bed183a2ec402e83e301c208b47ab417d800a029c16a8f710d56020416a86a705060a1c0f482b103ae009414485c1034e01dc000822d02fa131c06780e7087a2c720bec6a907ee17040d38077074210f407380cf098a16247ea82a317e22e840be8bf4854701dc0d385c105461bb43ab87190dd21d64393822b0b6e18843158223176e03845e5443d80022c545868f8300ba0f8c7ab43a18d522e94611854d0b121b7c61040a7814e032c0648f5a86ab2e841d08b4a83cb1aa400283f703c9029e00280a706950d3607284ad01610d2e602839f183a1aa41fb8bb107c61a9c4e3430b8d561a9c156819906160e7c1a5834d0a9a2edc1d08b5e869b1a9c4e188df07c60a345a2434b8d4e2e945a78c23031a1534452430b97f62d345d18c0d031a0f8c2a688a8839f00043538b19163a2c342b4839f039d06261cf818917e9029e0538bdb073e00145ee86a90d4e0fdc5d083e3138615341ec8bf485eb12a436342238a9a099c09fc6630cae1aa41b583f30099029e00280a70b821aa41fb813f07b205ee073805d034e01dc0f2839f03ba0a8c375875b0dfe1c8c13882891f8a088c0c5817b02ee03c463f42a384ea30845da8c7b01c2415213ac4a9016203947e3422380c203dc0ad814683cb1aa42c48bfb17463034604817d87c615342bb8a10827f1aa400283f70d5612840cc83d90d560ab435486a70b1204fc1cf81e50a9a22944e589dd1386237c04381c7168904fe354858917f62d345d18c0d1812121c1f185771401029e0008b19073e0f640be40058d4e001405e80c90336029c5c78b95170e01ec02e82c30df611d45ce829b05ee0a0c25a8b8516860a2401f813f001203545c1413f890e2e5a053c13f014e000459782611861029e11186f90cc6195c13a8373014e0a6c17b819904ca01dc0008b15160e2cfc5868b11160601741a484b5007e063406a889f1fd211a444e40a78cc6195c13a83730446029a13ac00503720994121c0010ad22cec58684c916320bdc0cc834d1605088e37d800483cb1a9c5af8bb718f6063424388a282fb1aa42c480010d4e15a459d8b33161a15dc4ee413f800203ba053c265014d02a61cf8970814f000458c839f027d00167fb800101de01dc05386a7000a0204164828305120bdc14d81a704ca00045978001167e12d458a805d015105d626f8ede82e7136c32540a78d4e001404082c9050e0bdc00086630cae1aac2508175098e13140538b9b17262e3c5ca8b09170e2e5c5a18173090e0dcc5b183490a0225fa053c00502ea131426386ab05ee1284353808105920a1c1358001014e2c946248c4d1e6e313c6238173090e15345b98501146905d6353808105920a1c0128f850c49029e03b80a7000a020416486a705060a2414382f705363f545f9861702ea05cc0be8bed16f2318c6388b5918e60b0c1a480f10a020364055417d97e6195c33183731faa01dc17b86a701020b2414381d705060a2414d817d01e207942a682fb0099079663d8c6b17ae2d7c200803f090e036404680150d921b820bec6ab094231fc5be8b41090e28fa0bac00101522cba0b9c02f004a198c32b826106d60532054c001162a2ccc5888b03058600fc24380d9001340ec04640058cbe195c3538005014e11d40d3873118922f8c5ff8c511e5e17cc2ed8c470012170c0b989ec814f029c5c78bf30445029e5f98730800b000400280a708ea02a407786630cae0dcc353839f02ea2fb45bc834912ed05d6331865706e60e7c132813f80021a9c58a8b0716ba2cfa054c0a708ea198c32b800506e62ffc5ed8b6b069202a421e8f2f177e268a054c65f0cae300c2ed873b1371029e3318657000a0dcc00086ab059e029c30c8b8f172a2c245c38b63172e0184075834901521314067807d02fa1c92054cb8716c60d245f98b9303ca2e6a053c0050152029c033843d098a3cbc16786630cae0dcc355817501d6033c03e84a1027e31245e28c4d0fa22d5209fc6a7073e1e9c3dc87bd0f6a31fc234834917d9029e331865706e6029c7d78bf302ea04fc1308c28827f2fcc81f839f094e3f543548589179e31fc13a80f117da318c6398243027d09d625386a70a9a31fc5fa8bb7061603c41a480e312de02c437586ed0eb61d5c37f86f702ee071409c41758cc6195c1b980010d4e2c545838b250ad205d2054c2cf0cc6195c1b980010d562c645ff8c0517b62dac03080eb069202a426280cf00fa1ebc3d6817d894211a43d540a996d62fcc6018c0d0a0215344cb4005815200140be847483c70bd4067417d84ca000432f86570d4e2c545928b2f167e0e7c2f989df0ad23cbc2ed834b16550016053817d172e2e0c0718005207d05f681f80a9014e131c002817d0486078c5db80e30615090e63880e31761078e1cf81898a9a2f3a0becc4d01c62eaa056c001161a038c59940a980022c641308bfc814f029c15f82bd17c5029e3878bfe800b13147ea84c7094e3ebc00080b1000a02a405380ad161209845c640ad898e000405680ef84ca2c92056c341000201342b482611862153461e40a7894e13147ea80b10dda1d5c38c80c1059e029c8038b86814f129c2628fd501621bb43ab8719098e198c32b80a706d63d745f18bed17ea153402640a7894e13147ea80b10dda1d5c38c86eb0eb61bfc2638001014e) (ReplayFast.packedGroup 6 0x79e0a781d683cb40c403741d781ee0526031814883ab1b04359414b80c6052a0e7c6070555062615c80e107c60ba20bec607093905ee1a684ad0aee1ba43ac87070e8a075417184d6827f019c22740ef85220802058c6a30a8902b63a58734809b00143318657009a3d7c265404d800a01347fc817a81531cdc3a1404d84ca04c41308341009a001435382cd07da0f6c0dd82df077200042b483e51425013602680050d4e0b341f683db03760d5c3a7807b01520a6c17b8f6d051209840008b09161a15a45888b0301e200fc0c680d5011205e436e87590df902a600286a7059a0fb41ed80bd06ae1d3c1308001162a2c6415e85f3015a2cfa026c00506ae00041308b06800b04fc618813f18520014077813f026201ec0b786630cae3d7c1b686190d520fcc026846b016240cc12282070152081c6098ba90356016c07083e31f563d5a054c07b1ebe2d945b681cf07c602a2058c005027e03bc098825f0161058603a80d7052200fc044413f800a03bc09f8001165e093c5f6825b17a2076462485c11ebe2de402d834904521c543ac87270cc6195c1b98c1d02de186435486a707ee2ec407083e312d60ba413682891e4e301209fc267031102c635483f71ebe04fc331865706e601ec0b786190b8201342358469039e06ac80c80c902c22e945d0834920de1c743a586f10162035c3d84161835617047af813f1fe605f40b081d707c616e47ab41d7969e2f045fd828f007e00220e7cf5f16ca2db45b381a101c20f8c7ab828905163c9c5b5418980f605bc30c8f5f00021aa45928b1d160e0ae402d81ab07ee3e0c586818907c63c9c1448f5708d624ba054d03300be1f245bb80a9089106260008b1d161a0f8c0008b19163a1aac7f98b03055a0a3447440ef800203bc124824b164105ee132813180022c82077c00101de00147af86630cae0dcc1328130827f016c02e8b68826305bc30c8f5f00fe000458a8b2f161a2c1c02e82c300f606841a480ad167e12d42f98b191e4e0a6c17b828916222c0c06a803f001211a44d140ad80f6017400086a7059e2ccc05684a901621bb43ab8719026208c40eb81dd050e2c62098c2cf0c710016000800502622c241278b8c826304c480b800482631aa409f83f7000a40cc353817b183a2ec460283e3026105f607080d5169d05ee002813f0d520fdc129903300022c740e78c5d031104fe002800102fa0014000817b027e0014125903300022cfc7668b18827f0014165813f098e40f209fc005000204fc0bec24b164904fe0028001027e05ee1258b2e827f001412582428153131416c4005800a2e3400082671611001600280012025029e16a8628811f130c2ed4005814e00142e086630cae1aa41fb817b011e2fb460e8bb100ba0f8c070817d18e606e41b981e716f1023e0bd80c9017a1aa400283f7014e0004353808f0aae06e4054828302c204fc5868267175104fe14486630cae0dcc026854f0b82069c03b813f07c60384805846b044617bc0f28b69068a25ea111cbf903cb01747ab413f8cc6195c1b9804d0a9e1a9c5ee904f12f6401476f8977009a05c44508099130902a6331865706e61aa41fb85c10d4e04fc0f28ba117462ee45b283490151079602681a700ee0f8c070900b08d6112402d80b10dde1d4439981e50be62f6c0f3c34912f507960d38bf9181e0d241e0413f8d4e0d0c81a904a811f1aa400283f7014e00040f2808f163a2f745d283c51846017409f41e58d5200141fb80a703ca073c1cf822b04462ee40f38bb684470f8c111422b8d4e270c4e2854d0be63202111c6a706860f1461187bb027d05ee354800507ee029c2e081a700ee05ec5f68c1d176201741f180e1069605f4639856f094e08aa0becbb1034e01dc353906b0162285c4e386e902e21d6438381d30aee31c20bdc6a9000a0fdc05385c1034e01dc0bd817d011e088c5d08bb90ade017439780810d4e03341418bb5051203945cc42238b820f8c1118bf90d521aac31e827517e1088e07083e3034e01dc11184b50ade08ae02e80810d4e033414182891ead088e1f181a700ee15bc02e80810d4e0334553828305123d3a047c6a9000a0fdc053822b04460f8c0478bf905d62fd42a687c7027d088e1118bb6811f1aa41fb822d125e038402e84b50d520fdc09f854f096a01740d3807718f618b4047422d914e3202115c001161a15a4497417d8d520fdc2e081a700ee000458e8bdd174a0f14612805d027e308c0be856e83930174115417d80ba2e9404086a7019a130c1438c211836075c07183c882c3020435586a71f1a0a0a09fc5c1034e01dc33186570a9a04fc0268a1706e6058443b81cd0392158c0588ffd0e9105ee354800507ee029c2e081a700ee1aac16e817d02f60624030822d00fa039c06784c30c7a3f54151839f06160bd4375875b0e4609c40ee8ecd17f109c61388277051617cc12f8bd88547303c5d18c0907c609d63168a28845b001405386a907ee05f435586a7055a06641168355000a029c35483f702fa0664116817b0ade077402e839f0b82069c03b84c305461d6c375827506170e7463342a3873e01dc3918ecd04e20a345b0422d97461c045a6418980021a9c59f8b19161a17cc1cf85be82f7001435483f703ca0c2c0e785c102f606220bec6a7068640d44fb40a7814e1a9c16a80810506))) (q (q (ReplayFast.packedGroup 6 0x357c66581511b592d0e15b84489683199433481f6967f0c8c17a4b3b83622cde0b1814696670764597c2c503912cae16e812a808b01140738072964b07b409f4b21898a04fa58ec0bb017218a258cc405067d2c5602d81ad1fb12c46209866a84630af41184b0d86f60fd2043c08703292c2635386b2960f1a141c182ca9607191c19a4ac3883e2af62c885a4954f10742d24a358c7e1a3a05ac0b505b61882514c1990096027a511c58f0b49284e35784a4942318342ca85f69403181c04c82ac93f7013c05149ef9cc6334422a8e6c93db32bc6fe84551bfd27764ee877e93c301f4040860504360aba4eec07d01020bec4ebc2110551272e35c853905951dfe3bf87c292d715644b5478783fa0a4a3bfc77f0f0e207a33fc67f0b2a192a4e3c9c71a02121467e49c7890e12246b9496b826e358a3d7c4d30af51eb628c857c8f0f1ae44b580bf017a0f7c1fa477f92d61e1c45489c30efe1eb40b8808100fe362c13687ae938b10842d2478b88d23b123c3c7870cf61a3428d878a938719ec347499786220cca4b5c8a912d525fe0fe89f292f3020c03e84a08e33148c38c497788d217da4b8c4db0a2613aa4b7c59104da25b623485fa8a4b137429284ea92d700a400c8391070e0492497c5cb0cd51f3e0b88d8c8f671ecc1dd87ce874b0c641d249098b22169a46fc25707f1237633986b2874b05c41d248a980fa01fc0cc48a7805202f40a648a58a463b4a451c52311431374275489f809e027a1d1c26d074507ce0f981f50cd5227633581f5076d221e0788612907b36d40c68d988fdf076410047ed890a122c69347d19cbe117c73a47c9898a09d23e3c0310f563b4409347bd89ba154a2d4c5910b511eee02a83648f730b8c1f247b588c6117c6ba4177834a03c40bb47a7807e1e9a3d8d02f011104160828f308c27016c30947ab8b3a1ea6343866a8f4f121c148808d0e520bb23cdc62d05dd1d1e0d880ff029912f625e874687ab06cc1d682d307a91e5e342837905951e461dc826b05350a9615280e9013d1e361e5832305351d6e16683de8eb3131c771475789b6143427547558b1e169a3a9c2fb07f11d4610882d8825f1ae43594129825e006c094474f85a60f723a5c6b90e930e541654747881604fa3a1c6b50d6510ee03a8079052f07f414b44318862007c21d474189aa18ca39fc66705d51cee18e83b68e730c241f847378d761aca39ac6bb0b151cce21482ea8e631444275472f861e0cca392c07700f61bba391c649074d1c8635e830907f11c7635e86b28e3313ac320868c8e2b105c2d247138b36166401a430585e60c12388c64d0d650a5617182948e1f085c16c470d8cde1aca385c6790d191c1e33886b28e0307a414046f980f601d437c46ff80f601e437846fd8cea1a3237dc2fb07e51be6269848e8def01dc03a8191838e0642378c5910bf51bbe26e85548ddb01ec25a836c8dd7013c04e46e9877a1c845f346df8dd2069436f46e98dd234ec0d68d9a8dd306ac0d381af1a791b7e0d481a71ad91b5e30384a28d9b02ec05c8624827306ac1a4813884e7037415e81dd04e51b2e0db81468d931684335440f881e103433542bfa0c20afa363c55903a11b160ec87090f2e08a2361c31b05b11a960dc81448c73163c2d4461981a600e4037461787b617c61ee85ef86460eda2ecc1bb0b7d174e093812f01f60b622e0c0f702990d96237843686bb0d941ae866a8b7f0b6c77645bb898609d22dcc1b706e116d636581d08ad3130c77945638916022a2b0c31307450a9e15386b28a9f100c779454b806610d22a4c6a30a8513e62ba84fd03a2407409d44cb831604b2264c2db0c4d12ce0dd856684e70a3401c8272890307ac110447f880604fa23dc1b7029511d616d83da88e716cc21b4471880610da139c2730d8601ba237c409080e19aa1a2c06f0f360d12236c3110661113e15b844b81ae00fc148844a86e303dc0a3436986d219741b8444d8512120c04f417b81ca05ea225c0751f71002603a8008889301742e9444580ba1b3221ec0d51fd10fb60cf8fa68793155c2ec43c585722f2a1e1c6a71dfd00360cf800c8783067c7df43b5857a24221d9c0010ad101be02c806e82ef01dc0bb422980ba08a2046c075011909ce03c827282f301dc0bc408980ea02221d8c07b08e10e8602f844484630174118422f80ba08ba09dc05b027504f602d813c8273016c09c439f80f611ba045c07501150e763ab871286db1d6439c43578eb21cfa1aac7370ea90d3639b874686971d4438640158eb600521a3c75b0e210056362801483cb036c02c81e4857f0e7c0d382bf07850d16078805b1ef10d0e0408f08814701f4051409f80fa027a19fc08308f50c2e041847e847f019411f428781020a1a13fc08104fd0a0604082808507020414142f781023b72142c08105090bd635383b2828b018c0a2414d80c60532039c06100e5027603e809c813701f404d414780c6051a175c66f0b690b7633884f885b319cc19f42cb8cda1a92151c6a707690a6e35383b0820f01fc083418380fe060a0c3c07f030d09de033844a84eb019c226404d88ce0132138c001068d09863398eee84b70194763424f80022cea125c001166d09260008b2e848b0004595424380022c72116c001163108ae0008b068447000459242078c061aca0aec15d03ad) (ReplayFast.packedGroup 6 0x7843e5858289f713f42ab806108ae13ec2c286c50fc113f603380610aae018c6748ceb192615cc27e85850fc1184e2de855700ce018c309876308c635dc0aa84fd0eda0e5c3f285850a5a1f823b1c0670eea155c0318eaf1c8e35e425682b704ba2e7c2c28dc30aee1d8c1f646138b7a019403184b708b6116470b8d7f1c9209740d6850101ba184c6f8876100d607645a1843f01e51f2e06280c30d7e0f72309c4b700ae06b428087610007037415b836d0c261b4c001806e8ecb14043f346c58aea32922dac0af00ce018c03082630b6a019c03180610d8a39a46ae84fd02aa05b43b646c580c6018422d8d610a0205b45c6876c8b7b019c2de86c508b61d7e22c8e7483c3018c0308ca719de325c2bb85010fc104d60ee844881eb07f419b40af826a03d40f080af0b151c3601c8344815f019c057870d0d8a019c1318e4508c6391a386c45908b62e5c73a40af80ca02bc22c845b1c2e1afc06280c300c6371c6bf83c106820d241ee8e96815f019c36280af0ee91b1673485c588c6399a057c0af056e171406e80670d8a09746f646c582aa118c36281ab0dc91b1635f80c50186019c74683dd07021de2057c2b70b8a037435f80c50186019c057870d1b86055423186c506820d241ee8e8c8e1b0adc3b283ec8b8b019c0318d7908c635da057c2b701ba1afc05785c50ebe1c343e5475f8d7e031406180670ebe370c0aa86e50d8a1fde746834107b91d7e03380631a891c3615b80dd0d7e0314061806700c60f8c74683dd06820f0436281571af1171635d84cd102d078607a81e089970adc0cf805706920f8c114875f1ec907860f084ca8b7b019c0308cc7199a115c66545b5998e32346668c9f02da17122c0c2911015140e30086b28997019c0308cf319da115c67840f581ea018426581e119e2333c22881690d46339c27b8542809b013412444cb81ea01840338ced03c3031c061856e81eb142c09a85bd00ce018c07a845f08aa078429b85351aee37040a8877683c3115422f841700ce018c0118017171635dc0b4812b024e370419e818b01b605440cf85b51bd503d600081350b7a019c01380170a06160407a81690a6e078421b8b670e1908160138017086e168c06d806700ca018c01184591aba37fc0cf84731bae00ec0ec87090daa1b641a3834b040a074419784ca81eb04d42de85030b0200040338027002e03d45b081e196d2397207ac1350b7a140c2c080f503c2142c3fb80db0002019c0318023002e04ac0938673067a062c3598b6716f211646b78b751bc92de606d80631ae6379c5bac19f0b6903d60008067004e005c3b98b6509ee10dc219816901e92d966d684591b511dce6de84591b7d140e03387730a052d8627b8437086603d630180f48ee7078403380630046005c06d87731d4a39ac6bd84f702d2067c0958127067a062c2da8dee8ee7078422c87728fef14d43bb42078cde081a3b9c0db00c6008c00b8eab1cee360427b8169033e11cc0938df3031616d62da870883c300040338063004e005c0f084f7086e10cc33786030d66160428181511af611646c045039b9211646e241e180ce018c0f08459170a35ba0f0cd7302a236fa09ac5bd173604d45d287f6826b140c09a8b650b7a2e6c28181e100c21dcc3fcccc508a2332a3b9c503026a2dd20f0c027002e1dcc27b81e08ee7115422c806700c62e2c6b981690ee605445bc4503973616f409a87f90a06116c5cc4503973616f409a87f900c601845b08c970a061f825d2c4430fc12e8e6758ea308be3aba5cdcba30a1616f409a8b9a9747031c061806716c2159c7594ba18c860cca5b0c5bd026a2d843fc477580ce019470a87751c252e7e6f684631bd52e6e3fc8b998e161f825b0c51b0fc107862ef843683bf07840ef864a8b8b054c27f876c8a07140c34645bd8ae22d8207ac023002e237409540f3856e015c81c8b43002a17142de80f301ea192a21ec07708792de609a8b791b7d2e5e1318e4897071af45844b6196c204d45c1857a972300e47a84b8f9ab605446d34b8d9ac205446d74b8b9cce2dde22a8e5c88e7009c00b847296c304d4033806116ee2d84663846316d239a45b2c4f70a791dde349877696c3031c0618b6108c62e2c0b48b6497172d842318135018e030c2a28b658ada2d925c2c1511b792e0e29685150fc92d865bb806100ce2d846764b818c0e2dfe04c84a496fb07645a14b7982d213dc2a34b7788b2115c09a80c7018601842b68cf3199e2dd60b4854496e710041cf4887834a221a5b8c4dd09d12db60fe85aa96ab2da46634b4f862219fa3aec41f09dd04d65aa86a30eba031c061856d169e018422c8cce826704d40998f7e96d3116422f8e5896cf009c00b85af086d2d565aa875d16c22d96033806119e62d8e22c8eb2844f1c24369822706d92d563ae8b65072e2d8422b8b4e8eeb019c032806108ae118c659475d96c60e5c5aa8b6300ce0194031806104c609742f28b6519de35fc70b8eaf1be2371c7248151056e1d743ba844107d92d965b2851d0a5e1f825b2c7730a2a1db25b1c06116c2333c5aa8b6100ce39ec22d8e6a96c3031c061856c96bf33340a98c8c96bb05446d84b558186031c2b686a31ced2d4e73585c31cfd2d3e0338e6a9697019c03180611aba331c0a88da8968f181410d873f8e7e0b625a2c06300c2)) (q (ReplayFast.packedGroup 6 0x2aaa5cec94508ce09ac3f3896912c617ec31f85270d192e4e2ac857c92533b4c4944a4f97421a3a3f3cb930bd21f9a3fccec515611f9e35b86b904d6119c5ce84a5010a2e943fc8a4f0fcd2e9651388c515ae2e7e0e38194973b119c20b8b9f0fce1bc45ce8aba973f2a1c20b8ac7173b13742764b9b95ae2e667628aac972f1a8c64f4b9589ba07825c9c66d16112e36543875715592e2e33686a70cd60bd434283dc97130e541fa4b8785fe18f25c2cad1157622fc5528ae30ab2071c2218dc496f32554762894a916322c4398cac709ba1cc25bac055086d2d9e175829f09492d865f38b4b8062007c09647d18fa233323a1c66d0e851c7613c86bd0606147c5f38027080a2d2c25283030a3e1a9c0418093019e1c741e6865505e92d2e1d683f68a3f130428f45c18b8205b2062c025018a0a1a097c66d025d2d163068a808d2319e434845c78886171a0f4c1e905d52cee3468b2f8cf2252a590c41f1e092c5617d82b0957f135457d4a7f8de22bba398caad0e622bf2527c75714131bc455248b194da22c47888a08914b2bbc56888a51365272e57e8ad7114a26f24a0c9630de2257240bc42d1027087417548078606147a401c42d094920060fc83368ff31bc456847f78bf6191c19947ef92ce28444af47e78de229e23f2c41f0b511f860e387dd89aa15fa0c7c1c7031d1f5628a8a6085a307bc168828685fb0bf415847d392821bc44a147cb89d61f1632483328f630b5431243a78bf6191c2c883a712611e8e769892c8f43148c4b4479f8a621a4a0dcc1b9029913e60d184f88f371074511478f81ca1e6a2dfc07d0b7d03ce01f80f28ef300ec3f7456381b2158a1e2c0e107891bfe0da84b6849f06d40c14245872a272a061c0ff1675019e03b807b172a3bf45c98079171240cc5c38f9d173a197c32b86fe80c31a9c0c38031030a032c5f381b30009008e061806100ce091406380230ade093a3b6c31d0535041e0da810685ef0b4417b46e580960272247c07700f2403221dc48f0dca01d403c843b10261db42fe8297100110ee372848f0ef210ea3c4c4c705aa033a3bcc07b00f2178c40787638b2a17ea37fc5c30bb6203a21dc43b0dfe120c304807b00f217ec2ca87628eeb130c2a746ff8c0a180437f88028edb204c300878e891f1b94247843b8876180c3eb443b900e10ec3ba86070ed91dde191836a8eeb1bfc3c747618d5e1d823b6c6ff0fa51d9629a82ca8ec7177c407448f80f601d4268848e8ec30b7432d82ca8dcb1b943d185fd0f421bfc3cf46e58f421b9440786ff0bbe1e7a372c7a100f62842370c31d05e91b46260862385aa188a118c4c7096507760ee82308d8b01440964621884216a230fc68704ed184e53f8421149d13f601c84fc8b7f018407385be8b7b3dbc09e45b58cd611bc2a4c59f0069147e35e863c8a071744590434383de0d0a27ec0d30f6201ba265c1f3050d12de25f856a88e703fc55f444b8d76140a21fc1b707b90ece30f80cd0c410e761a387168457144c28c851f14dd0896024807283c30c4432541778b862cba058c6b70d6502be38b822881131b74045406d9cfe39cc2f98e2280d70a440ec82b7089601ac1f086e1073a20343f78229065e0d041cc406b85220222031c2e307d5005e0cf81e4801b17fc39b4003800600340338061002e018a032cca1194a1144651401783c205a40588003001a019c030801719460184650845100c2329200bc003001a019c030801700c71fe4663401780ca000c00681e1015e005c031855700c2019c6428ce10b1233a435786bf0d76122c12e84a504c61f543e282b1197a0b8c3c4406380c2019c0318c930aae0314061858919d21afc25680e304ba098c6558cbd03b20adc2658cd50f960f6c1a08377073608a421f871703163e4c0cb81771939005e0578557002e1abc2c44017815e0034001806b0a02005a035c06300c232442288c94802f078400b80af00461acc350850b00d5008e2ab80c70186018c0308027004608ac5f38f330a020ecc3ee40178046005c339867102d204aa032c003001a019c0328061196632c42288cb48007019c032800300da117c1128e12887f008c00b812d0a6e0492112c06d08be000c0f080af0aae019c0318e671aee05a40d686a304c639142a282b701ba018c0338d77018a030c6e0858902a20f0435f86e50fed03ce148808c80db000c00681e100ce36f40338e5902d2018c6b781510ef1000e006806308aa03cc5c780f300da116422a80af096e003403280631ae6383c0d685010ec20974131800281e711640068067171607840b480af03c2003422a80f30a021db2079c50b00c6356c35181690eed000e6f38e4103b2000c21f8b42815713dc219406b8d261f9202bc6bb0b11003600681e109ee05a42a44003856e037402b80031fbe01ac7ed80f30742003c11280aa844f1b4426b420583b208a2008c26d1d9100360f084f700c202bc032806300ae081425b84fd1996357c70181ad0a0211cc6ec8b451b5a00ec06d806f0da63e047d1813d001a002c0088227074113f6057820500c2018c22c87651919081605780671cce36a42bb806100ce331c5a582051b5113ee22a8e5e83c302bc2ab806500c601842da85bd0c2613f425b84fb198233bc64b8cb701ca0adc280876104ba2c546568f6903b208a41a0834919b6) (q (ReplayFast.packedGroup 6 0x1cc623389f70d1a18fc33b867b0bf61cc44dc49f79e3e2b020edc5e703b5226e20d852116e11d3611d8a6883b7076c233874d1136293c577892514fe07f4135846d0dde27040b785ee91372ae45658abb121a204629181fd1d9d1d364ae895512d21bc45bc873184d60c8c398442d877a033418580330502032c0418467085a1bbc0b786171e1d186e57789250922296a216ca3f15761244486439b973223320edc42d03b6031e17980c7176d076e23383bd094e076c5778a5b0de209ac4fb41db8c560e6c0ed8ad1148a2ae426e88c50a222a720edc6490512148c3788f6705823c7c30d874d102240940ed8ece8c932aec52684dd1dbe1564552442d8c92226c4ae895512d2256c26e8523118a24ec2168bb785fe2802324c5e70c912ed60668033050119263248bb512c62ba407a891e976b179c0c582f30c922b1c5748a5509ba2ec621084ec975f2b2c56e84dd0a4213aa5d4c281053519262f38ba9158619225d5c62112492ea65278ba88ec71bc43b18ae28e631cc41db4ba995862ea22f8c1830be12ea62f3895c8be317c41514b9d86461e341e5868506fe0d0c1b54b9b8d0a0dfc1b54b99927612444ae4b8b95aa2a1a5c2c68706dd1dde1a1877696ff0b5414d4b7992b6148c3d14b618476111a588c1fd066118e60fe863895ab23f453c862183fa2422248c4210de212441478620957f10445884ab583fa11b2547c32307960bd2534c6870eed28d611d85da941b0b7c1554191838e0edc14d816f077206441f4808505be0ab2504c591138927de31082ff03f20aaa4efc6bb1611272e260863c928307e42d549338f8a13b2246c4cf091924c626d88c5884213a2458c6a706461eaa179c5e705e51e7e10982aa8be3060c2f842f380ae0bca38ec31109be192a179c2f301962d8228fca171d8a283a179c6a70e86031c28f871d05460edc19183dd05e60aac0fc879f150e242453c479f93962424452471d8d4e1d0c063851f03060cac14d83b9018e3bf4458871d05fe0aac0fc85e312122e1238ec2ff055607e44848a208dfb2de44ad451f8d4e1af418182ab055a147c1538be70caa00c41db829b0366060a33ac2ff0559163603b807503250c1628e888a853f176c2f6427981762f9a067c0cf004e025c13d81d509ee2e020eac0831da20b7420281bd821e00d2067c27b0106009c04b8ed10ce21a9c359826b08ce06f421482dd04f2033c5098537053e1ccc2c685fb15fa2ab476a888c819f06f413c8305019e075213cc27b0106009c04b8ed108521e7c16e40cf8d4e04bc49981bd04f6020c01380971da210a416e850b04f219c406786a7025e119c56e8ab31d8a2b2a23bc67b133d033e2a280cf02160ea401a84130df90c1613d8083004e025c768842905ba1a9c3a18545021629a20dec6a704d6119c0de8305016216142858940860b06f41358b7e8603071c5c941d58ce21a9c0ea41bd8d4e06f405885850a161a4c57e41bd860a19c435386b3118a1b04462871d126609ec013809704f21514067854515ae0ea413d8083004e025c76886a715fa277c33884130cd619d479140cf81060bd4195803508ee057c0b481bd07e20c0406748c58e3a1e7e33886a70d3a1aca38ec305126609ec0418027012e3b4416e840517ce00d4065810b0f3e24c438e8ad68f3f0cac13c86a7025e2e2c2f28f0a860b09ec0418027012e3b4433886a70d661aec182471d918a223455f81c50afd0c1635387430e3a24cc13d879f15fa09ec35380970e86009c0418545060a277e0858034860b142c13c86a70ce2020c209847702be059c18281bd07521bf637e866a860b033c18280ed812603b204bc42b012e1292439c0cb07b91e7e0138efd0106119c16e842b080a2f9c01a80bb021601cc4988afd0f3e21cc56b89df039a208e0e3882293bf329c6e384591b8521ce50c8ec514191e7e55a879f10e524c64988ad50a2a2aaa499c27b004e020c4fb8ed11265250653f870b141124ce4ef8941146a27dc33886a70d661b044998584946b27dc353802704d62a3c33886b30d7628d45bfc4670de22d9e5688aa51d8a2aea547c27b010610a407c8a69806a104c5b34a358ce21acc35d87ee93ef006c00f818301962f9a4efc3ad13be2f9c018801f080a0b740928169094a0a741f8494192822f9c4efc0cb12a303e40c14941803e10144a0494f86f60da2499c5371265250616e8539126703e409249318a5a146c54b43a78a2e3b4a063c3a70132031c3f3889711333cc40cc4897805e00c414380cd17cd1f9e06480cb0fcd1fde16981b307b51fbe563846717351f4e018801f025519262f58aee818f0e9c063842d04d6119c3fb450d8c921552063c50d08ce2b1c5cc8ad70d26142c2c24027804e031a286c42d0d4e1434353846717322b5c57e80b18cda02c2286ca69158a19b435986b7156a1f2c2868a8e8e6305bc377442d84f61cc404c8b7f084a10b4063c0c717cd10b60418425085a00d40c081988e6309ac2338940874f09ac23383a70fee1cc41d387d3118a09ac3f789f68fa71cc43e983a68fdf05c480647d38c9e277a1d3c731074e179c23389630bbe1fba1d3c26b08ce1f4c44c86f1074e24c44a78171112d22664998951113205c437747e7850e00cc5f347318fce09ac2338731151a2a1c51a85fa8e632e743f3826b08ce1fdc3984ba58a1e) (ReplayFast.packedGroup 6 0x24b42ad850694ff12fc1de4a6f87860b62434c50f0a5221a252ac5150a5e21624fbc4df0ab2141a4d3c74f016e28a23a7c3b70e9e0bd24ccc60d114926263068ad2906b291441a8ab8804f17a401349598d5e0fe2458c4d11d95226e0e683ea90072b2c44d8a5a804f200c0138baf151920d626e8ed69007009c3f786928f5319bc2cb87a88ff3180c04a88028fe314844d3448d8a4e26220f4c0bd03d1008603f802109191f160ef829a84571f14290852d10c608ac53247ef8f8a14842968a8c8f8b1f142938adc8f8b297428d8a6e8eef1a3433bc67b0cee26e23b1c14706d11bfe2cd820b05d515f626f85068abb04542ae89591292146441a45758b2a18342fc456b8a5e145441940278bd2009a2adc9550ab2252a013c121022a009c4b4855b0abb15744ad425587ea09541fb455d8a62145c419455b8d2625a2246c2f5054602040ef44138a66146c434435186a23a642bc8dba86a315d42b98db6865336e474b85771d39077e194832b0069072e34686790cf62662013c6ff0ec6009c20b8429084e10bc0e587f5147e2b2c3f884cf1526124c28a80850332043c08a84f509ee05fc01a8877028e166c6bf8649026e268a0e5c1cb03be105c28a835083bf145455641cb8852105c0e581df06a312342148a3a83bf22c42be41cb885229542678412804f1d8c35380270eee28fc565856b15262b24269811510ee14645638a930fe615fc2bd855b0aba07340e58a17173a268c1888681026e0d3c1a887c50586077c33f84488eef1ddc08a87ef0a160b7426c87f90a5e21c23fcc5590a323b7c42b47ef955a146444647778fde1fe43bb88b1147611a45598ab11422177455448b18ab23b1426f902b08d205bc5478985022a141c42b47778afa28ec50789050eee2ac22bec5591d8a15f42348a05039a045442b47f995f6295426984128fdf1a9c2b58a5b15fa11a47628ab2804f009c783448d88d212323b1c6930a2e14c408a88708827104c2bd46ff95ae2ae401386a704fa2b742b58adb1e0e29142348a1114fd17f6306862e8ad717f43a143a78d0e2d8213ec2ad1539009e0418027097e1bfc2b581e9819206ec7874027865e009a04bc66f0c062c22013c1e90fde025c233827d012e1fbc0f4802708ce1d8c7628acb074e268a3b1c997133d009e233802704fb177413e8a1115823b14554427d8ff22b22013c0270cde1a9c23386c10d66180c1858411080a22c43b18aff14222be20f4c0970fde27dc013846703d2177456d8a1115a507a656e89c31351009e3c68027077a2ed418540278852180c0138a8f0f1a06040f4827d16f127de2f489f694ff177456949f78cde1a9c36086b30c060c2c20884050ec62b724a9c3b9167d229617186308eef0b8c26986328dfb07f43aa45f18d4e00d419485b48a1b1e341e5877688430a4419b44138ab22ab2156c6790d1d0756025809a812f015c04b87ee819f180458440c7956a26ea04bc5eb00ae1bf44b486fd012e0ef426084670a1a031c21085e7019e09ac53f40cf8c020bfc06580cd055a033c0cb8616819f0ab40cb82a2818f025c1de84c10a1a108418580310196033437e84670be209ac53f8097077a1304286842101960c2c01880cd0c021014209846705d607e458188a4812f1bf404b895912a6119c7628948812f033c28685ff018e025c01381d51701143637e850c914727dc378450d8a1a179c577833591460cd446ac1fd1249228e18889c08a1b119c19185e715de1bc41358925076e07f40b783350a1a2b2a33ac6870b3e19aa067c0c7169e17fc37e88d51756033c33a84a5010a228a5c1c04b14a303a404d48a391962b745cf8a2a8dfb1bf452885e7114625725bcc083023e00d4202819709492d9e1db82f513970b4c14046fd94a2119c06389cb0df92d3e33885ff1705294652880c706161014208876294a32944063859108ce1bc41358b4f0e2a1d8a5a7c46709b219a41db816f0aaa29a6534868e83ab075413d8bb694d319e45494a51818e23544e5c5ff0ce2277a46ac4670bce2d9a462c6770cf22aa20eac4f703a922962f8826b0bf51d8e16e850b0ec519d62ff84970ce9228e49d8591154d2046202880780a610d23b1cba10d191cc60fc8908818f17ac06346498cda1a9c19186850cd507a60f482808843180440340c7818e108454645e187ba0a6a210c0c7084110b626f8a648843178c7968a8087373b4c0fe88d483b7137426d8a90818f031c357858903b50bce2108b7083b7031c2ff85fd085a17840ed80c7085a17fc30085fd08ce0e6c1de85e1019603342338649102213743b18b9d05e612444c28b4f14a119263248ad0885b031c2ff85fd0e62031c30085fd0bfe10b230dc59103c2234a216c467077a03341858033050210b43c688a510222314451861a918b244c2488a44902324342488a3e818f17ac06341db95d229543cd8af4818f015c0ed80c70bce20420f4c59b03d120465748963123e2bf44088ad68e632b1c3988ae8818f179c0ed8ae9018e2b1c398cafd15ae295426e85231189076e2f581da85e7246c3cd88ee83b7179c0ed82f313961aec2c1850b0bc61cc45d58aee9397076c35d85830a1625744aa86e989ba13a620f84e885e7076c35d89cb170e1304374809905e5272e35d83bd05fe272a3b1c76304d61bbc0b78617054527de0b7826b076d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc741878927127e19ec7aa894c8737022428b852307360454296852f11150e6e06385170a6216a4191830f07360cc22d4c5310a2e022407a891c8a63145c063831d011214c44b045238a2e031c191831d072a16a429185f59286263c55a88f68b53031c19183950a2e154e76989bc8a630c8c494452583fa16a228bc52504fa031c191830f0bea2c442a985170a621d1a2fac5250abb09f40638323063a02242ae87a28a4b149413e80c70646188433f85528a4b09f40638323063a022438c852484fb022413e8591018e0c8c2fa88d912061a0438e890a8beb09f4063830f162109f6063831d0dc1031e2fa80c704f915262ce85488beb02240638adc892319d401a40c7818e1cc429885170bea124407a8747822a20aa398c693018d17d639885f50112157406387310bea022438c4731818e17d459d450d86f6143238cc5170f4224f233fc5170a4623c2063c67f01121c640638a8f02de1cc219ac33512d11c66044867f072a1c640b780890e6340ac559471985ea28ac1dc8f13022a224a063c0890bea19fc37080c70b2224240fe88d9170e240a063c0c712391b8604489688d2b04dc69f467f81122b2a2fac121092115f61048215006915ae4de8ab512c5154e76988da89230e5438c84908a4b1e8c76980f511b5124647e8491128a07f4767851714cd1246535849102de40ac53344918786124408989951dc22192283c62112890e56044802715de0224492808915fa02241ca843d8c4225a21cac08915ba0e54044843c89230ddc130443d9596044c2928892872b0224546429784d617e2137c9090c620a2c2fc424581ca18b415d880a83ff24c451e41e18f7220ba044c08903c2009c568408983c22b5c0f08089173a09140f0811302422a7443f897114e102260f081ff01120c8c55c8a9d148a137c234826e81130784044824483ff0784044824506461a9c2728a1d1572244c54e81ff09be09be4518554848b244c4d48ab512b507fe4ad8adb03fa0efa044c121063a02241bc873105b102260f0831d011207fc0b789a683ff20d4538408983c2244c0f086a709ca2874137876d04d6120c2c8818b048a17ec2fc8adb00c61844761829503421fec0ff80d50dda0222137c6a709ca0ee4122c7b915b507ee4c48ada83c307845ce802703f60a5c5528abb15d225744d984df0ab20c4433f8ae30a0e1a0c4428757048a29e20fdc1fb03c22e741ca811504de2b1c55689bd13ee2232137c591087a124426f826f0c42236a248c905156a267a21ec90d156a268a1cacb9d171a1ae42c88491087a154c1ca83f905be15ac3de816f0eae2cac482456b94ce2e1c4ca45538aa613742928871107609be188826e8aa7299c4ca857d10c912462c8843d0ab21884482443d9526268c535817386221a040b9432b8c760fe20fdc1e1173a07ec4a5895509be15ac58141fb824207ec549875714d50a5e0f08b9d004e044c1c58297043e2aec55289b312d6221214bc747029200bc1958b6683f707840898a6f02de04848158a670a4a21c20f0c02703c207ec55d8a4d15d21e2c55241fb83c207ec14b843d0aa511ae20f8a32887b11ac21e84910bd62bea248c4691d8a18844a5446b88d619b449d85f5147623bc0fe902b08da05bc5a78984852f078414b8553022617d4248888d0f1621c2248c1cd092215643d64491955a241423484910242299a2faca3b10ae156478c455383f6147a2a8c24706dd147e2f58ac8852f0a5c0f08a05144e11a428f429783f617ac50a41fb83c20a5c23581fb0aa60b8c2a885f512c62ab40fe902b052611b40b7826b0bde26f22fac2e308d23b142488a67022a226c4384551927628ec0fe902b1d8611b40b7826b0bde26120fdc29703f6243214bc1e108d6044c0f08551052e154e477843d923e1e2c48242978c560a5c0b7843d0dc115465498877147e073428c84d389a615fa235ca05141e285c3c58a26887b0ee43dc43bf88ce0b8c14c80850b52105c24f41fb887a25520f0c1fb004e07840b78aa520562aea0fdc1fb03c205bc1df811308d62554815894a88d710f48158621155910f63108ac683f707840b786a709ca0efc14b81fa877f2414815890c852f0a5c03181cd10ee40ac4384297959240ac55841fb942e40ac50741e18d2a0a5c01381130d4e1394241866d144225745768ae9122e20145528abb0ab2137c2a9855108d607845a789b283c30b8c34081e108da1ee41f585f503f60efc21e82948d2b0a5c08986950d4e1394336889d169f0c8c342811516c1227644e8997137e236c1718b2b83fa0a640428198913b25ec50b8a0f1732289a325c5910c951a564a5856b822a1d5c4a24297852e0c741878333106e252c28c855b126a3c5441b4297852e0bd41dc802717690a5e5b386a709ca0a5c0cc866d113a00bc00e83c30ad62d3c595849b0d2a2c222b5c6a709ca0a5c3368699113913962ff8742852f087c5b38033005e139409084f30bca15ac1db826b0332021414b891b123e248c30685f88ad70ecc2b5855b12c63b045d78966976b28847898884975f18344af489d8d4e22745b34bab8662191c2d345f98b2217e25d0c4c1157e2f9a5cfc5eb0c112e662c88b878622137c1374b618d4e2d9c1db802f16c12de6207813e96c300cc27281f2969f0e3c1304a6f863a0e2c5374b3f809604aa581c94b106e) (ReplayFast.packedGroup 6 0x743e24593905a1014002441980a60b72101c4c70e59004e1488013000e1c5c7e6834701e6080c2c984190b4929861bb86c294b30b0c11746f38342038c3794a5585aa0a1a396c2db0c49074e0e9834b0e5928ee5af815702a2358250aca1502ae05446ab4a159916054c6604a0583e609fa4efc28d056a0ba24d3c1a11a75263e4418abd1115261e00d8986931301e403b8d02930f00c421a498580f20ad41458f5686531adc2c541b186a20ca207fc0ff036125ae0238ef892cb011c09548ad8296052405b801b00e5209e4138a1d109607144564827904e22f40e1887e904f07340e3882692c3011413449578c020aaa110c055044125360848034928f1a3431f85a6913719cc44d49439da20b7249fc21712790df61be83f0927b0dd4361490d8b2224342d3493b80aa210a49bce050692394a1a7c319069d1c36069870c92630e041b449299ac62d74667492782e240aa0b6c39102d9247e333865906dd243e65785c3198d24362fc81f904d60aaa483c67109e619aa482c6b917111e3e15d878e8daf026436b48ff8d7e162240bc607102d1cce30187328b7f06ec2df40f381ae03ca419c6a71065234e34286b7070a234a3e3c0330f8d01ae069806a8267016c099417b834605ea443c077110d10864ef802687d710841f548f780a63c0409348ef808e01ca46ac2df0c65234e29d82ca91a3014c21943e985c60fa230bc0c901961892227ce391bb634742278e04894701f404184a2828305041b7402180fe020405e80bf0c2e0082451cab30a1e2a3238cc59b041608d419281f6891b123438c489d80a604aa415c82b1455226e18d87aa911b10a425248438106210a435c86b1c3634441478dd090d721ac14582911a1921ae683828d1b9d090e1218f3900090b26164828290c30b2413f41b18362051a42cce311a260a446e945638082158a42bc1b101fe0512011c023033201fc41980f91f1e014c0028843880a00d2401ca8d10062b7241ac2d3050d20ce019802f1e623df4065882d97ce0012365c36f0d960daa246c52d091909be05b826e8c530b6c314413f898604fa3d1c7a3124920ae4fe83bb138120165b28c9e878335846668e391c0a0f046d7420f821a083a3f8c6870e8e19aa209c52d08251f9671f8de3051638aa3d6c36f0207040c33547a395fa09b44fe47a1821a00d23c5c31f064200d23a3c3250e8d1db6488852111f51d1e19380348e63283c2ac8a168e3b026425047198fe2264a370ce531c720f8c6d746758776210a310c52114a917d643b85c78ab221c2298c4cf14b11496342852481f703ec07e866a8a4b0c9c1b5451781f20662288c6a31cb90cd626783348a0f2314347443d899e24da19ac41b0a423aa2156c2ad0a52143c43842ad94ce147443241e982e6142c28b8173066a19d40b9850b03d20cd415685251556147408a888a860b0c14555433582e60ab419a8121087a3caa19ac1730a1607a419a8525124910f63108506866b0cd40f4843d0dc205ca19ac121055b05cc15685c70a622bf2156c17303d20cd42fa82ad11fa144448242ad855a144407a894a855b0ab453345f582e607a42fa89250dc3142c29245f583d205cc2e3843d066b044c34883348b8f05cc285852503d115ae2e385f4866b142c0138335022616a219ac6b70f2d07a60b983351e5605cc19a81e9024215aa33ac51b155915ae08a86748a0f146c4a541e9866a07a4283891f0b2223f446688db121a19ec5ca450783d20cd40b9856b0a4e141a348c51b0a4e14cc42c46758a3619d4299886a8ceb14cc33a467f855a270c4c346758c4220ca298c5270a36298219ac1e9066a05cc28580270d4e14c4058461b8cd20b722e3c5290a1e21aa2d4c5c70a5216a22faca610a3a21822e3ca650a3a218a2d4c50f10dd07a60b9850b063a009c2c585850d5e07a43a7856f097e065c250455d8e021db228bc02709cb1afc2c541738d2613940b985168a631abc2c54525804e148e35b8b0682e7009c35b81730b15145e4b488d5066d142605c80b707b905ce0b980270a6a139457e80270a6a10f449244e9880609da272c12102e5136e35f83cb161910b61c38720859b0b341ee41738d2605ca0ffc57d05b105ce0ff817306460c742fa872f063a251c1cdc4db09d105ce191831d07361ba42c88955085a23fc0b988d0885b07f43f243bf8c1a171a1cdc31d0a0e23f2172c2e509ad0bce49081fd12c907fe0ff839b03972a340e582f314b50e6e01386a7173e02c20ffc1ff072907a60bf81e8872b2acc78d8a8c84fb0e2c1fa41ff804e07fc1ca8b9d073609f45438aad137a223426e8681026e142422185e515e909f613e839487371adc29d858a84fb2b0c0138ad504fa25121cac1ff072a1ba4543439583fe228435384e515160e5434188fd01122a021cac66d16c205bc47e8a0b14ce137c2aa83bf03f207f44a2838f05b109f635b838b1e960b62137c0bb0add07fe53584eb09b62a4a0e5c1ff1521031e26e842c811318341374027818e009c5688089018e009c3488aa48113009c063808915dd031e063830f063a0e6c0e589571622243a0e5c39b018e19a41ca827d0396142c16e8115082e145c29285331059145e2ae8394839709f41cd80c70646072a1cac517072a0e6c063832301ea23cc46989070cf6137430d4517872a16441cd80c70646)) (q (ReplayFast.packedGroup 6 0xc08e87a0820304040a343bf8b2a0efa642c259127932061c4873898ff086c15848c5918a1a3263ec6bf07f131ee22a8dc098f302641ba4937926e358263ac58f083e1692639c683059531c664484551a8931b61c88f2098d70b4c3404c67819a0f7a2adc55b12b52ffe25784bb096a3ada5c4ced912a1271e6d88d1f031a365a4d3c0bd0e760f6a23bc67908ed1b164e38bff19fe122c6be44c18d8a04b417541a7834e06940cf81ab1b0d069e260819d034e3502260c9a71a690cfe260833e8b7b06ac1a485bd17111e26040878898c7011c62fc25f0ba531761eb81df0e9d316612f8cca838339f46ed8e751cd207047024c09981223ca0dac1b5097e3ccc0188be698ab2fe42ed4c51862a199439945058a2a137c2ac8504989f0aa40428192979b13542fe472981e61ca47e94a198b2e12b245cc0550b6611c243cce511c6218b472b470b849a0b4415446318c62286445c81c310f11a0632e86550cc619a426543c78e1611dc34641198d022702085c10b023200d20d7c1af078d2e261618bcc93bf054c5c440d781ae277a011c6a7004507a62d181e882e7168c0b94b7389622dca423c651108d1d2635c8748989b059c477496b82b625aa4abc30312ad00860168020931301d44c447c7805a1f1a122c4af04891e9e06b87a6982714dc2724021803200822d4c6910b512f1e77e84a0901f00c40a44367806205241af8367081d04e6054858a801f3ed4406800f02711e3e02d81ab1fb107063c781c11a391e3e0ec817708b23334009844d84ca38e20e0c1d902ee1c7c2e184511cbe013c407880d0e560d3416284b908b22f1c6668e3901ce03943c7844d089207046d7480f8b8601d403d880f1a3a39c42ef8e7508a2397c21ac04f080a125c21a4bc788b20994666458181ae16021e3c2c7078d2e8e1f786b289f3054c27c4b5596aa2f1c22d845708a6338a5aacba316aa118422e8ce896ab3a842318ce091572d5473348478cb2199c32f8be29047047c08785488c7f1ae460946318c6207140e688aa8c63208c42346158d1a18fc55342e185c21854318434f87760d3a624cc29004d311e3518dac847b08f40fb4c43828e234c0a64c3d9dfa05f2618c5970e65253e11d894e91ab23541fc47498d061d22614c60716110d3e3408137069d1cde33887368f3f181417d879e984b10c421b804f09410a367128d21051a38ea611caf915fe183457e4baf975e330a5c8cdb31aca054466840d380ea01640698b908027076402e8291007e01d438b8013068e005418b820094bb045c4a648698d7e2372310c62110d2216c28e8a5c97f713dc5fe4b9d80a62e725e0cbfb178233da610c32d081d056609b8158983b014c27b8f010255306e6cf8d4d02a232ba16bc26905ae08fa60ac1b307b90de61bc86c298270e2c6054c0f83863c72605c2d90cba0b2a38ac71505b93026290851511e128be20f841d145d18a626386289807067c0e8401782a2005a600cb9b0b423c2c00e812484fb1ae413e4bff938e35c25fec0530fa610da5fdc0851782351c1488d5297f3103c7794bf5803a00bc0934bf3823a04342a44bf180a60d925f6c04b03312fae1368574814f029c314829a91370e3c3a844918636226c2484493883a124a5f1c40f04ed2f762f2854497b7209c6d74bd980660a125ebccb91c6e117c7194bc5842229821bac6070561090618d893d06ea09041f94b9b8062007c0924b658ab22ac251dc26d0886387239cc6bf07e91c7639c85ec857b1ae45b28b9a826b0af409a470594762f12381c6a71fde0f6a256c60505d505e635e88dc81b3181c01340a98d5e1272045c6070e39001e25680d9090e15340bc87050e0602a4371839f000e022a5eac60709492f462e887c885170ad41454bcf83e20d7c11f45038806140a5e6c3490451040e00f80728203040408142ed83420ae41b6400f801e08a2145c28b05d904d603c8134845f3bdc1174bcb85160ed20e9c18907c606840e9444d81ca12bc31684d7089a0bb2497c5cf125d2f1e5e38ce508b23aa25e3c45108aa33ba512c2d900a2049a4f8c60105fe2e52474ca2513e20eec4dc48e3936628841dd89ea91b723a446d83bb11c519d641d867510952f166d78c9f02aa34fa5e0cbc1051e0a2c67c4bc199ea0a346a44b8f971e33125dfc165163d2e260cf84ff02792cae5c48c768d8f013c33786710d8d04b6029812c8d8f1014595413b834a3bc4381834b02761b1c0bc4ad5809e2b525dec3b703660a6a5dcc99513aa0eec50549db93b6267c1dd8a0e976f0074019843692ef16544bb4bb58c0610a425149dd8e7627725d7cda502a235625cfc60312f117be040807f0bdd2e7627b84368e77020403f873a8e8712f4250432d806600c4196447d8c021d0a062c2af0562031423e48138c0a10bc4094b99855e03a6074809c972b08441554317862e0cca5c6c45917992e2622c8c68970f037c06e8c1e85df3fd41774b65849a0fca5b0c26507f12d7e230846318ad2d760ec8b4f856e072259dc25d163d2cae24b8438962308fc1344b038cda19c43f74ad58cde19c423845f58bea21fa506c3bb1d920f941358a0c86e703fc1b947ad86d60dbc0db87ad028d14462888ea8952309ec1db454b803a152a537c0dd0e1120b602580a28f8b117c721431588520b72015c31506650096019802b004a) (ReplayFast.packedGroup 6 0x5a4402cf4b04c106365b48451198905a635c816907121ae43a9811718da026c5418d6f136a09d40c68389100926d606689b495071ae40b481bb18ce12ca402c3f9138e09942bb8804831b311c6c9818d1a35289e22f8da6939709cc4b1405185b20144773430598462e52139ca27060a046c13989cb174a2a124e5c50b02360e2435c8f170c7e237c0b687d58faa14842878a968fab1f54536427384e6226e5428f1b15551d2e5908aaa84e7046c3a0827287ef333422a8e6884e70e243a5865d022e18fc35c814f18da226c12c824704be082404d8e3907ee38146668d1d04e6272c71047418bd20e2435c85e50a760fe416f874115e22b9463a8a828e831d0454b8a6d16422b32182ca27173a0c14285838b0d720b2c2b58d7d8cae2d1a5ceca270eb62bf257dc053173a00c409345b18b6216bc30dc61b05b11d6e3ad8afa9a671a1418d893d0d720e2c12083d1048e347a675c5bb08291d6e1c586b90eb62b5c46ac4d511a92e5e17d8ceb04221a042e9475b8d720e2c3ad863f18720b2c34184fb168f0e2c35c82cb0cb618fc78b82dd11ba16cc4ee82d10412341c211860889f70144093803104ee39a42f4825f086e13ea3adc535146e0e2c35c83f907ea0964130875b0376162251bc38b127a19f618d86850cfa03dc2a849e1972e329a137c26f0b091fc65e683bf146d1eae3d585490fe1086e4f0821b168e0b6408b8d329af714dc68a4d758a7a38126abc5a50c8a13b26a8c0bb0dc934563018bb508520c5437f8d149a970edc5de89509a6710943c547338e66320608f810f0e2531ae5c0884301152fc653d879b14592e561d98e7c97130bfc3008960935b11d43bb496185560ac412d89608b371ccc5da859a935716ec2c4499b935e26ac4d683bf1335289613b840d05b923ce18e8c808edb1aec31e41198cf204621d4c4f51a650dfe1d48c6a857b0dfc15e406b807201aa33ec31b144904ee078813a85db038417641d381c2074a003c1a9000d14b6296876c877f19f41df420f841e305227dc4fb1999033e35d80ce8a5b149c29688f2953f096463e42d199d60b424accefd09390bf61318c788127181c04982fc8bc32ef42f046818096011c385826885a30bec1c381230d020b444ac8b9493b30ac44ebc9a7055d272664a8c79134f0bc414346818ea20844134804500e6275c05c8680857335ac6a58d571aa2325c15c81d9073a1de2480cea91c8618b4756443988de014c21c439d873a0722426c41f083a213223ac475178a35c223ac5df08e919ee335846f09ea2342246c9c30919190620f841d139116063398bf08afb01d42c044758cf61a1c18d823b06ee0dac1dc890108ea24f43a6811b03f2251c320447586361a1c1bb823b06d60dbc0db847504c2409c0ad826888eb0ddc343823b06360dac23a80bf817e269a23ac37704120c6c343823b06d60dbc0db87030282045c08984910afa15245c4840d16ce11d42ed49018cf60c6c34383770b7308ec1b585b906dd19ee480867a928f146c2938a66920311dc346851b0a4e046c533467b8d26146c29988708c83251c34686430cf2276448083a3153d14ae34686410cf620ec295899499fb33f41304c8b871a1e2c64544e3870e19a42718d7389c207fa6b8c4770d1d2d0611b8b4093ab2a1c4ea8a0b002223f2645c94d005e07fa640c38d191505b61c68c810b8206dc0b64107820e19aa5a0c27b03ed281e670827b1681274634480fa9317394472784511c9923d64e8898b14e623d40088a069adf06cc0c247a1982a08243d04c1585b204743c54701863a09843808c1507851c0618e82610e020a6a6b6c26f0b113566213855d863e341a1e6c0c9079a15726a9c41b1491293620d8a4c82d305a41fa4d4981760c326a3c4150e8d351607d81268433138c10c4d4187960fc269fc0bb013534f610b8a609a770bec63e42198432082c01a4d3381fa227263fc60518fd166e2cc859b1a0d1c3638285f51a6633cc6c2870d1b3934d62ac8ad29a4f3c2c07d400d8d4e003204fc01b013d347e1b8836e8f8f007c3e34d078246341a68ccd1505ba108c0854d1589c2042a689cd5f02a2332a688c56f0b11341e08880349a070f2c1fa44918d0e08ec1c081410ce6045c2484141864e05023a6c3cb06f61d32680c0f706dd33fe18e8efb19fb08541e18cf981f2049a67ac39118f933ae18e83870ea133a604c8198962b0bec4b08b1499cf35ac66d81511b7107ce0f9828482b3071428c8158974319c43358ba109e21272244c48919ce121c2428d1499cf396c2458d188913346c73784891cb9285650a8da299cb1d1c1b74b41846e2d02671c0eb00e53156332866918a9078e18381e28f13070c0ac400380061e22085c003021531760018c5c9047000c4114a5d800629722a4c0030a912fce0018bf28923000c248493b800624ea3f8c0030fe11c4e001871283c7000c0f149438006250a4a6c0031299210e0018842841f000c10741bd800606f23c5c0030f151d1e00187468afb000c2be41df8006077a2f8c0030be116d600185b48f8f000c3e345d98006176201ac003006933860018ed0997b112c0b94cb3863a0e343a84cab985207a2650c1130a7d04be303812e801b19cc0064c9d8ce63b6a64ac60701320aba649c50b16e132463f7868c991704240ffc00303fd322621182dc8f43))) (q (q (ReplayFast.packedGroup 6 0x116472343f38ce6043408e833917f20fcc066828303ed18ee0408121022616a41c387d081030e1c04043f99666072415b8e4a83ff1384683416999aa114466c408182d2046c040875f016604441fc8033063e07fa1fcc169023602043af80b7060e02cc1f880b91a0e0fe41ef84e384be09821fcc169023602043af830707f202cc27185b11136151416e84270d5210b4339831b0f8e17b216bca8f07960b4607f836884e7087c0bc85f51d79090623184591a5d05e6429887b09a2213a040c16905a205e435f8241127a0b641398663063e21a468380810846356416b86088103020477e818c81031b14120826902f205a416c866310d218ec16881230cd20b74285886f0bbe2314040477f893e264a362c1790d7e09341fc43ef923232ba0b8c6c5115e27344768a3d04da05c469b432b847623c2139c73b0efd090654f817984820b64331827302f21af4195427382d2090416c831f02460b4449e82610efe341c14286630236075c13984f71ab2108c31f86090146217c46e89050c3621ac1f7824d126e1c1441d461b921623844888903124e2252139c24104e6186c0b449938912260a120c42d136a09044c949b582d2046c13989ad10be11d404042d182d2046c168427382d2046c2a282418d1605a41f0824104e5214e26784d510a526b635c8c7290bf104c42f408187c202041394993842e17b24c6c259113525ce4b98cb508c2383a4b9c46308ba32c219aca4314ae2a2419a8ad8923337fc22c8e0291370e2c45542d78612178c16b47c5995a37c422c8dec8eb7014c21b47418f8a39220b4c42d02d115ae65b8e1108be385a2a9ca271b5914ae6e68d09051e37da1c4ccb71c2a116470b416d9caa358c1a48e0682d305b40b4838718c505b60b483890aa6099463e416982d2226c49e816d0ad614ac0b681690ad61d6a0b6c89b127a154c0b6850b12e6177c3bb89188aa7226c49e81690faa1d0431f855291ab181446a474182d21d0429e4973920a246244dc3e1065e05a410b89728a5714ac57e45538aa6226a461c8c313ea0e945624973920a272a49fc4a507792466197816907c2272a00fc031003e049a0b4c1690d1624642d4890508ea24fc3bb491992320e240b4868b12e61b0c23a82650cee33d4648497384be246239fc603084a1cfa48cc16907122464361897302da142c4d6497387121b0c34587ef078d246610b8169120b1a2c23a85ec82d30f840b444478d0e111a478c31b0d0e0dac1e8831b0d0e347a46fc8fb1586245246ac11704c219cc10d8c7f0556027405c84ca919317541f9c40f03da2fe216bc2d707e522ae35c83f8810305a41208387010121be3048a51093d1d7e09180728b631afc79040818ebe1afc5b0875f0d7e04c446e886f0b62333473a85ed08b20204734486f8ebe1afc09888dd02360b4433984f7031a3bf4437849f0c12085c79a85df09e6098432e87c903e6308c41f888199a2117c731486f8d7e048c790809a831b22ac0c68b7719951d7e08d875f10bf217c297851510dd217e43e851d153520fe73c8e6f0be6387a402c4e305ba108c088855d8aba07fa2e2c5c51996115c66345c588b617123afc3870236151418285b702360204734875f199a011412f825304ca34746ed8e051c720f360ec8013169d020608d82d118723bf42e885d51ce239f42f98e21010219cc12b84e30cd60c740f9427d8c061c1a120c11b07161ae4120850b1afa0b2a120c2410716046c29a8c39168d090635c838b048218fc165868304be33343e88e7508b213a47344241848217941d983cd023634cc402827c879b046c168838b063a09841e183cd12a120162f289b504ea0e2c35c85e507f2099427b89ef11aa07ea1fbc90515b50906558827d02360b442f286b9071634cc4028f630236075c4da8275048222421cac6670829095e2ce859f1a0d090612b81371aaa3574221824084af25cc4db8a3b11ad09067d2891882d305a4156838704ae0e542a186bf060a177c1fb831b0d0e09041e8823b1a3d0fde0eb8d6109f60fdc5328137132513ee27d886287ef0fdc09b88c887ef2b0c4d843bf87ee397a1cac3bf072913ee5618884877f17a41df8f1b15862a921dfc38b172e33fc2f28a3703ae13ec42f883f026e0efa42fc3b3168a359227dc38b172e33fc27d483f939e0e2c2f28b9714be2fac47843bf877e263227dc83f071617945cb885f17d620a21caca8b072a17a45618aa0872b2a2c4b885e91586220212bc38704ae188429f8daf038b224c56e81c51195095e310853f0d720b2c605868309f505a60b4825711460e52464cac315450e5612b83949183076c27542ef84da23ea12bc38918fa1afc469853b1816095c0b6416982d20bbc2ef8a8d0e932b0c5774619899e295a177c3890a7a1fbc182416987121ae40b4863f0e920ecc46f82ef03f639f4668846108b6398c2748e6c85df0e240b4874907660bbc26a8e750a42145453342ef87121ae431f88df022e0e240a7861918da084412c824701360bba30cc5210a2a298a177ce7d199a38e47028d1d058a0374177861882d31ae41c481691e9624f20b4c1691182177445a8ac3117d23060b488bd076605a41c488c91182135473c41698bca05a2482cb65159105a6482816907661ae41c48805071207ec4da82751cda0e240b38e7908b233420b4c6b90712) (ReplayFast.packedGroup 6 0x7841eb85338b5235c44158e528a573a5471585f31d3d122654283a313a50a0e6b8882a83c303a414185e915f6021c14186b70bca07821ddc8e311d2163c2d2879b083e19044be83bb13fd11de4158c231cad0a0e074854282db1a4c41540e9810e03a4108816d055e0a0a20ac82b08ee14cc34642af8d6e302a141c0e902da1d4433482dd03ae1c1429584171ae2263a0b6c087002e14d40eb83d71ae220ac0b642739d2e336c22c8e8e81d3021c074811105060b7413982af03ae1c141948d7112150abe6ac870e850719a46b9427388461572074c4f701d2021c35d85e303c103a604384f709e6048c08880e9042e166c2ef871305d60b64357878b03e7162453f8cea83c326ac0c640e9810e075c29a801701d207e46b883d715fa05b448488e282e3175434440e9810e14d427b84f30246044416c878b0bda0b6433186730cba07cc0c380e882db2ebc44940e99ae22bf40eb818d081618ec5c1886f09421dfc0b8890a81371a4c44781e11091021e00b808701661cec05f88ef114e1dec5d787b30f85021e00b80870ea2084432e831f063a026c2e9804b01d20a0c16586810d5e275a074c53f0137021c3a88663042219a418e865d127a24fc18f81231a0e026c644816d0bca0b2c357896105e203a414382ae82db19a4139409b810e1d4418f8d070cc60844334831d0cba24f449f801707ae13dc10f809b0bea19d474c8e8908be337204dc4f70a8a1d4418e8017064205240c686630422026c2f2869d04ea32746a8409b87ae2ebc0c6840b17aa122410f892907ee1c2c2f2826911d20b7c31984d50fe221a2043c08701360c7467e409b810e026c631816c850708ac5ed416d802e0f5c0eb87050cea18844138db8813714fc043c0171ae205b4043831d04c20f0c380847b02de02e43af84150bd61c14412887d031e2122043c16d0ada17ac00b83d71ae2044409180871f36026c7a380b9028a0a0c3828675105e2094420887d1092222c13681c71b41021e088801702da15b42f580870d2e052446f40878246005c0b6856d0bd60f5c33982d9010e19a4331865d0f1614ac47780eb03e6322430a46979ae2210441c83190d2d021e0918111002e0f5c6b882d90cd20c3c3c585eb19121a5c04387050d4a06c44f28ab71436303c45d46979ae219d441788410746222a2b6c16d082b17ac2a243e9882a1fb41f44415939a28f46078a0287d320f4691416d802e05b418e87010222095e064818282db05b412f816d0412341c12b8209042a338400b83d7101e1c1433a83e884af05b410b82150ce613dc12b8657082a17b434b86b30c1206344b78d3f04e91056341854484af13dc0b6833b002e085c10482151a0e33840fc83d70ce6095c20a8223081e063220ac8e30eaa23a212bc67304ae22ba0b6c01707ae19cc16c86690cc6197418f8d0703e605b420a880511de011407580b701761b342b6898d11b621ac28e89da8a5719a46ac82dc882b19d41eb83e985ba108c0bc821f13250a3633a8d71105e2094447887d1092071c1f4416d85b20c7c0888d0709ee25cc47780b7028a05b2043c08711b505b602286630ce619a432e81f3002e03ac18f866717ba0f5c36680bb017208fc77a8275082a119c4c683d711b623a40b68bc1051a14ac3069008932717d474c498d90f20fdc72a497385b213dc18f897304d2263411f80cd04ea06324c6c63b031925ce00b84f7031a2f7413a80cd1a910e1e1c38cda92df127c25e818c927f08442f18b88927b19cc477804501d602e426548e784be2d522a9c553193d09ce018814910be15143828c8904e5060e0c1874e88f7215c23d82f491cb336c22a8e8e8c370c34588461590be21ac37088e50c361854473416d87ee05b44d289a11d8a2672493c9090eaa2bca485c88b10ea2104441885512de20ba482c90915dd2316462892491ef06b46cb417182e2122409b8a38838b087c0e248f18766096405048eb8c1a2b8a46fc25f0e09071644d8e7a810f232c0e2808714b52316611828c91872b042ac8aa8915f04c4335489b95ba2b2c2ac8ab2912b0ecc0e044cb89960aa2434c4891481214e6a98a748f6b107420f88ea8e8329cc20d8a468b271aac0028593127d18fe46189ba8c77175c134456b9abe39441a48e02885b25cc2b54241848234c21efc3df085a11842318e40885b32fc22e8cba87bf1d04660438b89ee23da1c3ce9708be3a1a152c2a502d305a422a845f1d190a967428cd308b23a02040c031086d005e1c380170102044c08e8073017202dc18383f104be24f413083de802f020400b842d054a044c1c581210a7e2a7c1c5873918fa22a435c893d182a098416c86690cc6199c0588ff10332126c24c85e519d61622152c42d071618ec63e8c8501020474216863b07162a7c1c5873918fa098416c866301620a947f881988c770204089801709f7048429f442d802e020408981210a85005e00b898d0c7d0cae6bf87b5192d005e31d8081070e005c19585b3084a2e7c60a432b802e02040898387085a17b419581d709f520160eb870489f7277440281130e0a241427d888a909f237c48e40178102044c1c384e510be18ec029842d0f8e04842d98f01086624f40a48403109e062c1f087c502f233bc6bf803b002e371a427c63b01020484089893d1e02052438247c7824210c2362ccc11c92)) (q (ReplayFast.packedGroup 6 0x144c1674169818a01c40b4831f0bd21f1c0b8832105b20abc47343218cd20e5218fc0171ae20f5c4158c230242044c2a3822b1d3d05a62f2859d0bbe05a20b8c071080a048420881710ea2084408986630cba24f429f8b5482e301c420281210066005c1eb8285055e044c18681d702e105a63e38168861b044c31042af80e20484650807082d304842ef81690bb6044c129854716a905a632e82d90a7a05a20fdc8a90f4103a610881131711031606280e9098a179413a41458106102c3d040c5802e0f5c0a280c5000a07ec2ff82ae83f707ec074c01707ae35c44158071022601c4090854101d10abe31b88dc828b05142f582ae859f2ee478189da855f05140fdc5e50765076e05c80bb0c4d05a63e388e6828b01c408981450ea21974334821103b6005c1eb80c5000a01c449e8017024208ac5aa83d7086209cc2ef8168828b005c03881db07ae031400281fb024219cc2f3822b08622d5447388ef05b202e405b810d0cd21974502814502e1086e167830c83f701c40ed8121045607ec36688ee83f7005c1eb828304e5076e03881210a8103160388113018a01c404187a1006629544f883b30bca031403880830f421d4432e8663080a084409084110a8e24f45aa40c580e2020c3d080c503ae00cc14284050242005c1eb862102e3005c5aa804504ca094c12f86e1126e21ac46740c589f601c2051ca8b168a2a1a043c8c315a501c6051873b00e223cc0188cb3063a005c04340a380e2028c06281170422086c302826d0ea20c7c32e86630cd2269c46a4169905605c43bb40c580e2028c108811b03b617ac15780c50642138c00b8751074a0ecc18f821107ae13b40b48265039e0a1c06480cd0ace1f541a881fb1cad05a61d283d70faa1704065827502d22af453c852115a113b600b84ed02b6099412989370dc225ea276c5c1019609d4139416d883e05b2271c0a30ea2076c06286630d3a3272190c5e503b5061e66e8e9108b23a620b6c8e3144623a2062c071014608440ed8751063e045c0b68c0b0d5e09b414380b90192033437280c482db005c03880a302361d440ed85eb0bca0e94218832107ae059c1528167051209d405d86e50a160e9421883d7029e061c27183a5076610c41eb816d0919138e6698d23107a13f20b6c16d0e8223ac429448d99be3a2c22f8e9a855f14ec15743c78d3a23721d2c8e3177231d447441db80e2046c6b88aef151a107c0ed426d97320aaa10ac53d0fde087c44d8e9c8397238c5dc81710eb9069e13783c714ed028e05185eb0bce069a051c071002e045c0e58d71014617a410b873f10560b64645830f102a1efc1d18794814701c4051811b002e0854136853b055e07e41d2899b14422ba44f58011122d0e9648485ab0b4e107c2c78a7a84db005c6b88c23124a2bfc4528a2a842b17940d3c01700e235c44158215023635c441581a703f224243a58a84834f0b6418784e3034d072e00b83d7039617a410b82d9063e35c4142882b0bbe09b20e5c1cb002e238c4d988bf13d60e9455d448995de270c4d941cb80e2028c08d81cb0912123415781f909d724242d5841f17e112366b88afd151a282452d448980e2046c00b85e51ae220ac137894105b20c3c6ab81a6839701c4051811b0a1614ec6b881ca83b7076c27641719056149c33f40a3814617ac0b880a30bd213ac576801711c612242f283b307ae2b4447a8521091a3a7a275c171002e0c64271c41f1aad122605185e909122bb42f284cb95a21354317848d91d62ba2244c01702e2142c3ae831993aa26520b6c16d0eba2a9c519421593d226c4573831904290fa657785ab0eaa184a051c0170146085c0fc8d711056241431f426d98460ecc3d18e2c81470b64187801702e2028c2f3826d1056069c31f82150fde1d721e3c41b083e292a137c41d083e28c2136c5e30cee123434640a384de0b6418f830f00e2045c0b8801707ae35c441583c715fe0a1405185df0e7e18fc61183b3129a38b43ca826d0f7d0f1e00b882b034e1d2431f40a38146290c6f08e971a5238a4147852c84df0b640b8850b061e0f1c00b882b1182069a10ac9e9074624520d3c48911f505c608d807082db19142c784eb150103a61158e528137032405b861a810f060c064870080e3021c07488ef04de03a4477807118be03a427180e911de02ec00b8509008a164c05c80eb0ce6026c3a882110cd21974265409b81d2026c12f82d8813703a447780b7030a021c45685350176005c28480450b2602e407586730cd21974502898901361cdc6b8882b0676069c728863510b238c472b87930489026e07488ef002e011405980710f1602dc0c2808701d605b433a85350a16026a0b6c0b7017613dc0b885090a6a02e40b6840b0c4a35c44158e5110f20fa44634171942634420b6c4f70a6a142c284816d131503a60438171065203a418e8261042a021c0b88535024e03e43a883c282e305c46b8889282e303a40b8831d08f61c120b8c54301d213dc0c6873b04c20824683831d0d4e19cc0b8840e81d303a400b83d7114e01fc2ae87050cea1dac3b487cf0ee11576074802d0182006401481271de613dc0c64415882a19d20f0c6b7059503a60f080e9002e0f5c2ae85e90bce177c6b883b31056308c2d48e9e8abb03a400f81e10eb615742f28277055a0efa2aec01701d2) (q (ReplayFast.packedGroup 6 0x48c08886731ae220ac14e8549044603a427a866b0baa052c13940e9818a3bf409c4071802e001c1c7838d00d6098c12e825101a60ce407880e90a9601c2074cd710246044439d86a70b6e19cc19781ff01d22324077c92f01dd05a609b89c081df052c07783890f8a1b144fd86eb03b20fe414485090e2e203413983470e561de40c48ca681df052c07740f1802e001c1c7838d00d6098c12e82510672034c6b8812302221cec2a486a70b6e19cc19780f100662d0403884f50be224bc2ea814b01de3d1c0c1414b9126147455940f183fe322468340d3829603c42d480d282972fd419c86730d4e05a40a581a701e210b41ef8b55056e17342e885d508f23514335804b09b2061c0b8888310c62ec442a41879d5237a469689010f4e3a9a0a5c0f1029505c62948a8c82971a9c5aa85cd0baa052c07d86af0c0e160c1278b6682d31a44349414b92b22d52035c007071e17b4003826700d501c639d831d0222005c33980e9046e05c2035c5b7000e0e3c00b86c1071a19cc131825d04a201c40b4806b18521b0433985b702d201ac6248bf5063a1b04624822b0a8e35c45b38cf901f2012c0a5818707aa21ac4274187853634ac7068e3f1bc60a0400981d9059e0fe20a5c6c118920ee414d8257050101ae115854704961b0419783d70296062c46e8d711056383471f8de319b601ac695849b070d052e1eb81cb1c1a38fc6dc8de319b60adc0ec803b03921c5c7cb8013068e1b4c695820114de0a240a88f47029635aa0b4c1210b6e1b04339832f02d21a9c39d831d0e0e0444091854510be05c427a849b0b6a24bc2ea80ee82e31a9c16e865b0306032c30b8c5482d31b041eb8169193a0a0c11141698a8a0f5c6b8828d1056217c0eb8ce680e3001c1c7838d00e208ac2a384310d260cd40d38ea881a70f5c0e5838680e30484038800704ba044412882630b6e0e3c00b86c1071a19cc19780d30d4e1cec18e8123140e1524497854510be19ac2ea80ef0dca1acc05c82a10bc1034e14481110b6e0cbc1eb84150a8a217c0a482b919b63a5c6dc815102f101c60038017071e1b043398609161235c457e8071157a107406940ef8f8a1b141c481d907f21c5c1a38169007e03ba0b4c241190d03c600f875a802335c44928d7115fa27f45158011138103a60918942818b03a406288e481d33a04669845b1d0d0316230845319a901c65258aeb122a22c450f400780e2031400381130bd604842a1873481a703a44e6409b881e07b45bc400782d2001c18e826100e2044c23d8017018a085c3a881210d4e19cc1e1870102fe02e406688ef0bda1adc058856f0c12161c655850b110a0ecc5c880a311422aea048cc711a85001e03881fb00e2044c00b83d7018a01c418686b7055e05a42f48007024205c41118673012216ec20786990b05024603880c5061a001c00b83d70d6e0abc2f4812105b205c4123803102922ebc41d8091055a24da048c5e90d6e0abc11181210d3216041524007818a01c418686b7055e048401881490bd200cc0b483b3002e0f5c0c586630cba0cec05882cb0a1607cc10a809b1e62024430d80cd056609d42b786df074a2ebc1528417080a126c177818701462ffc0038b7101a6219c692850119f5001e66b8c8f1936336464180f1000d07ce062830d0d6e01c43338669024217a40b4843103e50c360b483b3002e35c41eb847682e32ee4471841f02e10abe6b688ee82d301c42f281690242098408985df03ae35c415742cf819a1cb45bf42af84be16a42a187051106218c374887482d301c40898168853b35c440f416d9ae227020b4c0710bca005c09083d70a8614ca062c071018a0c743a88026828b033443940c580e203140fd40e99406260c476801114a503160a285eb0bc6179c6b880c5082e0a7457740c5828a0abc2ff8071006603a400b80c5050a35c40b485e70bd6178c1eb812115de0b3c546841f093a102c74082a502da170c1298e0a859f3a2c716841f059d0abe03881450bce17ac2f182ae85df3a4c74d845919bd0abe6b8812115de09bc14eca2302db2af457940e98bc603a20b4c0170bd60a0a0a2c14502d20a7421282af018a01c40b4812102da005c1eb8e5701460c343ae42cf950a0bbc4e9429d80e203140b4831f0bd20a74157c4cb15d90a760b6801707ae39340388145024200cc10a8017083e0c620b6c01700e235c441585e911c605a4090816d1771085610889c882d3005c0388d710bca20ac1eb85e5024208520a2c071018a05a42018121055e005c1eb840d063e17a416783bb053a0514002811304221d4432e893d0bd2048429f838714f214a4442429d802e01c40b4840d080604840628145055e0c7c2f482cf02260eec1eb800504221d4432e893d051200cc1908c0b0d5e25844ec824d053a100c1eb848d085a028c20f8ac31c4e288c1da43218776142c1eb848d0eba028a167c07102d205142018121055e00cc1428321002e0f5c03880c5063e17a409083bb059e07e412f84eb15a223d42908386859f0f5c09082d902260c3c1678aed15a2135474b852111e90b3e1678e8b1d0a3a1c7418e2702f214bc2f9852914d90c8603880c502d2051409082af002e0c7c2f4860907ae00141e342cf883e190420e87b5074628b2157c403002e0f5c2f287ef0a7a35c441583351d2d05c65dc89db0cea) (ReplayFast.packedGroup 6 0x41e0838c5104320c52108c6b907e9060e343818283ff1adc3b24101958e1414556409f82023c2c0a3409b86460f2c15e40958a4a1d8a026c6bf04221a142f2866d18fa1ce479081ff05f6093413281e30136027c04a88ff097e130c026856503ea126c10a891f1a8e0dba10ac66d18863c2c1ae421187961bec05942098d7e1c8463e873903fe078c47f8203098617b4343823b1046176a100c5351e2d07fe1e883f483f71afc39c8f2107a2027a0fac6850cda07ce33286690f5907b64268a2283d7041c08f81bc83130c9c07b81888397006c20c86690d95072620e846a8353076c10d41a59486186456c418984762e120c3c75d1289060e5c280f70d9505f619187aa804b09ec01241738cc6195476d417184ca097c63c4169845e0ba20a5c019005a10dc25141399212258a093c02f064a08d436541239772393a08dc11b11ee34e208dc1a50352358a08bc0e501ba332a089c6570e2104462a184e4813f28a404f8f30821b001c5278b2f0d1d0426428841b10b9003e1a4800e8153167c054410789c23222078c0070901003e161800e81df2af45118af481d30c8c1b982f481a702dc0bf889f033103160668f24817f177c283409f813e026a059c32307961e341a180c481530c9411e409b8a2e2262048ce691cea01ae22c8ccc80cb1344522405193b6110c474401183b2004c0bb400d88de07ac3644007800e004418e800d178a0ddc343823b170a298407b82090d96044c06940118022001c00b867300a2003418d868704762e142238143017e1c0c1ed8491019a0b6c62a40518022001c006831b0d0e16e2003c065071e001c006831b0d0a044c1bc810d0121001e006806b00a2026c03286850bd60c6c1c785e9000e005c33986c306de0dac104815f017e23c452e85810f2e2afc0544051801a01ac028806480d70194342831b071e044408d86cb048e0de2028c685071e026c028406580d601940fc8217124e2bba00ec0b300e5001e074801d002201ac003831b1a7a044c530810d03f20fa434280908137091c5304051800e0c6c028836e803b03a40088007003a17a4342831b0ce610c407781170212019410480f1160e1aa412f809b16a903c60328011000e007407480ef06361a140af855081df19f41bc40e98022001c00e86850636044408d86cb048e019200ec06b00ca085c577801d14b5031616882f4814f087c386409d8a362a4a048c2470d9501ae23a850680cb2984006401f88261a4a008c377001b001c1c7800d1ae20044078801f04d627c43d1401f93fa3b244e0401d8f362be2006c0110bce001c1c7801d1ae20034108801105fe31e433986a708960484401400d803a0844008860105fe0ac4025806b003e003404e8b1d0ed9007e00e82110022180417f82b1010a35c4003838f003e122456e8a5b099e124a00fc01d0246084439d801f1a0e108c00b8007071a0e3c6b8801113e209ac30082ff056201140be84671dfa0194577401f803a0844008860105fe0ac4025812300d61a9c003838d071e19cc00f81270b42274200ec0110bce00740908011003a19cc3538027000e0e3c2448cbd071a16a200ec06b002e007418e80a7019602440178182803b01ac003838d063a1a9c008838f0bce007435d80c50b161a244838d4b03ea034a062c6bb063a1a9c339801f17ea2d9c2d086890a86041c2c1406580ca1bc4318401d802e001c1c6838f04ba09446b8831d01a6007401780330306032c5f380c481a72d9c069895080cb01943b9845f18f5034e0648281177903162a2885f018a060c10f889b016e386475c8ec11b9637d46c28073058a01ec25a83ed19e501ae2f18011800e0e3c6b88aff002e001c1c78d7101d201ac10b80110c0a034a074c0f11ae2001c1c780ef18462be457e88a5124a03a41358574824709ec074411d84d60be2078c0171ae2001c1c78a2a81df177c03540e984220c7400b85e1076e02e417881cf0552065c37240d393fa28ac50689c0818b215c3a781b705e901ae003838f00d617b2038c0cd047d01ae0038267018a08440358071000e048417e8430818b01ac0388007071a0e3c00b826304ba19cc19c81210eb610c42038405048624bc2a185a903ae35c406283d717b220ac29587e5123903166b881e901a6220a035c071002e001c0358d7104220a2409085b7071e0cbc131825118f203141eb882b034e334c6ef8e0b1c7a1de40ec82b707390316003807100d608441c7810d023a0ce4090838d0ce61a9c39d8bf31682150c4648b5480d701c40038017071e0484035838d04a20312069c173142a2bac50f82e31229031619c833d1ae219cc06283d7053a20ac1118bf3054a17541f940c58d4e03145aa8d710a1605cc57740c58baa103c2a180f0812303340a28ba880e301c40038017071e0e3419c854309ee075c04883d71ae220ac11180c50b9a17544834091800e0e340388017071e150c0eb84f70222048c19c86a70e76152448385d51ae20242062c0c51ace323c22a8d688123224c06980911196070c51540d39ae203165598169112501c6003825104ba098c035838d071e005c19c80d300e20f5c0748d71105603bc019854b018a03c677984c30b0903be00b807107ae001c1c7838d00d60974128833904c6034c0748d711056088c08881230b6e19cc19788c9018a13d407740e987ae))))) (q (q (q (ReplayFast.packedGroup 6 0xd92004c0e71a1203ac6fc8e030956017c06880bb090e097c6e6803f0522002415a87b11bed041642d81c71041008e302866f0132041476d865302e6044c32f8023042607d2082c20904321aa467480f900fe19bc10a8189084a1b5c55f83af0fce041210acce901f201fc3fc8713042908661048ce900fe03e432c8817042608562568425006a09ec79887e70115084635387e71e6506561f5819484170f9416f880118f108261098c94840b0dec3a941f58cde0bac355866a83e716cc21841f189ee22720f5c0d709d209dc01881490655079611981f10bc1078e278843683c30dec6a041dd823e33820e9c53b09c903a61d380e883971ee43c88292803b006400e41c586a60e620c4c21d041a00d20c2c5c309722d0a0bec05f00f612c47ef4179856e08120b4c6a70bde05f209accc90237333c2a68c98820707f4003892a8103251c45140518d4e0f5c002846704460144138401b8036020206bc27504ee02ec08140bf8d0a0782053c05900be331a00fc01f00d9025615b80a681232224221887080db024403685e5017d01b604880bf012201b404d81f501ae04a404a8111808a02d628b8964812b025406b86210169035e34281cb05ba035c08786cb0646044402288ef033202dc08240d7973604943a38d00812315142f2806d0a8a1a1429f809b01ae046c023810f00e61b2c05c80b70646024208dc0d70a8a1a14036896b008e2e6c67240d7813601b42a281f5012a2fec0c64095908e09d432480cd019602461ed809480db01b434585450826094c11d823501ae046c3e982770121046e08f894309d2024206bc68b0a8a104c04d8bda817f217c0e2406d80da17ac42f8545038901b603680bf047617b43428253049a091c06b853f0c420b2c73a86af02f20ac459f80f70e09035e11a809b047617b405f8253049a035c087811f006a062c14486850cda087c059811b031a154c5eb840f06ce0d6c5d7892907c61cc40e9411b8d0a19b45fd846f06be1c1205fc235047609341238c79023604a430385ed0d0a19b4252804b19c202fa08dc1290bda1a14336842b075202fe05f812480db046c129806d0a7e188421887d0823708ec2f6868504a601b429f862105961abc10080b597fa0efa036c06d0ce208ec2f686850cd22f8c2708253016a08d4670823b0bda10ac279804b0ec21292036c06d004e08ec2f68c010c9102ce10f81790bea39da036c0b3047619c42f6868501ae02fc1d98239046a09fc129821f023e00d4088818d097a103c397806c822313a45fd85c50121035e11d825301ae04065cd827681af2e6c05ac807031902ce11c823504fe08ec2f6868504a619c405a811f03d61a7405f803508460ecc3428671043e035c335830f02021c1c24c80b28203108c4b740d7908e063205fc3271e1902d611a823b0bda1a141298671173609dc2d0866b0e8e10ac0c640b3866601b64b1855b00d9026e02680bf009a02cc2f4811106f60134059809b0b6223ba059c5e906f6151442f85df0bce0c1204dc37b009a02cc08085e904320b5c2ef85e7016a0824416809b04160964142811a81370dec2ef85e7016a20b42f482d704d20b2404d40b3847601342f480b30a8616a42f3850706f608ec2f48304816702cc11d8506816708ec026837b0202086406b80b30099026e1d98c231c4a377404d8d2081670dec080821901660bdc2f4823b0bce0934104882d02370ecc46241018bd20dec2a2885f020e179c0d28e7481af1c8405a40a780260812047c65b03e5021e2838c22809b029c1bd804d0d0e021c35f823b07a204040f180d7123e1624263808e81af029c1e88370809b021c02680d682030dec63e40d786f6027c63e40a7810e1afc586409f861217b204dc28f1249021e026837b07c2151442f809b0316021c1e883cb013e17b42db86870476049c053804506e22e141938965023e01cc183825f089d029e1bd8daf01ae381466680a701b60bec43081e31c42129c09a40d7833e06746b080ff1b29029e1a083710781027e1bd8720810f0dec043409b809a217c2a2837b07c20d0404d80451a3a029c1e783cb1b5e035404f85b70d0e08ec0938e0501ae0a2417d8e39056e05a206bc37b07c20d0413f8e2103ba203439580d70899029e1bd885f0a8a021e043871c8137013442f854506f6026c04fc7210bd9026e04383d106f61d341a0818906e20614092804b014d021e1bd823b1c0a1a1c093874d0b6e0f841a08e53129e0fc452c80ff05f6218438d8d95057e3882026c37b010e01340fd8128810f1a142f2866d04220f4411781e5013e0dec342836f0bd617941d98f170d723c84477818b01360f8410f810502362fec10a85f5010e0fdc5c8860d02022b5a10acccf1cc236c4494821483cb0dec35c875306f608bc342821107a219b42f2809f06de0c9c187809b030a087c1f0822b060e09940ea8125006e0794199855a83cb046c6678db1138e24a40f2422f849a08ae1bd88aa84230dec10840a984f602a2085c2dd084e042a10dc6651026338210cc605042619bc3cf8b1520661592100c4bd09d212720fdc68503fd02d635f8d030e7217a405a404d89ca08040268542816b07ec61180b504f908262f485df0c0610a40598b9b0dfe09dc61183b3050a2acc57c87a3088638ba100c2010411085e57e87a305f22be210ac03d03c9) (ReplayFast.packedGroup 6 0x14ec1448214843304ac29d80170b1a0a2429a82190ece08560888215016310ec05842198e4a25c43ef421580f2019c793822c8427084c40e8007042a01ec76287e8842b1f7c3ce8219042a1dbc4b887db0d721a9c21d8706842b08543f94219891e1eda10ac12b0a7201dc03d86ef1d8a1f62109c7eb0fc6137c03b807b0aa90826003843a83c314d40f041f58bfe18f20c4c18912b500fe01f807283d717e457e41e7806a077c54841e39c6a393c1f18da8823304645594125808e0492095c393025507462188437009e0dd20cec5b30f7504ae2f5800702563c5c496812b03c620dc2f4819d025607440f3895b179a258a0f3c12b12ba252c6098b211289078e095819d135a3c5c4a5814f026e110c28e81e183d6075c6bc41d1800e259c095c5eb03a204ac2f48aec83a304ac78b89970bd6074407a88d68257265c095402f805e261a0eaceaf1d7e170c70b412b8bd23c5c0958417033a288c4d9412b932e1ae478b899f0c560674165865b135a110c095850f05ba2652095ce690f9204ac73e407184ee09d40198070833b17a435c82cb0cb613940ce89ad15522b8c56985150eba0b74540419d83a2105c0ce89ad0bd22b8c5b6891a83a31ae43a9419d800e26b44af41898c9e279a082cd4f0b8635da078c1051089015602a80f0805f00bc0148d19003501b6342868b070617a403686a90595060e003839882f7101c0f14107976a041a0b0c03b20e1052617d81e0828f119c2fb41038206236209fc41b09dd04ee1ec863c82731664175411382be044a081c103136104b60b78952825726fc4dc860d137903564878cd08187053c31040ab975604e2046c3ad1069012e1e282ed0e4d00260048dfd015605ec70240099c0600246ff80ab011900260558e051c0605240258e0300a604ec00480ab1c0a01cc096815b03e902ae05580c3028e37f402984f7080611c44688603178d030e701800900961b940ea80ab018613dc61e40c38012313465780c308be37f2061c04b015604ec09640ab801231341f7404b8012012c6fe8e0308be32bc0558c4d1c0902ae0c1804b80960fbc701804b1bfe00240b0808d88ae3812025c08d1a12012c0958009080602ac65781610b0a01cc09f81150bbe11c2055c08d1a12367c0cb8d89033a04ac2b880ab0316380c07181d10696118c70284f7041102360958085011a37f40618caf1c0603541f784630d5e100c70284f7178e234206ac5890eea0fba061ce03011a37f400481611c0a02140cc80c308ae37fa061c05303120454039408d811a03546cf408d801202347028c4d018632ba046c41717be2f8428581e71a9a1184657808d02b6075c04782dc83cf062c0f386e30ac6380a0f3c18b025615c4055834b1806367a0a4c463195d023607b804702b60232095c1e702560522107c5e50b75079e702812b030737f40bdc45d1c0504ae0bd8e050256060c6ff417b80120584657812b123105860b382248257014c0b08bdf17c211c4095812d09d2165c07d86830fde35d2096c007025904ae0b08053080610cc2388b9f025604ee0b0805308e216b42018bdf17c203ec2ea82768257058402984710806083c219802303ce362403b8483015604ac09d8e050a063824109815b04ca367c2f485691a9a37e42968e0700b60aec0bd8e028427381465784631c0504ee0b0818b03ce362405580090eea31340af8e07195e35346cf80db0276082645c86d901b602ac3848dcc83cf05840c4c05308e201fc07c8713080610cc3018189032e177c3a1418980a611c420184330c06001c26041619c06058470281891bfe079c0facd4d00b6002422e84631bfa32bc12f82650a0623bc6e68df91c1204546cf80e5095e0aec3168579033e15f468486eb0906125c113807b1c01079e0b08e051c0600242318caf02b623ba0c4c1611c0a060e22b8e0282c313dc0a4cdfd028f380c0048c4d08be32ba055c0ab1b3d0496094812501fa0b72089c0f703e102ae0a780ab195e011c00480728157053c0348c1b01ee02ac0b08149028e060c065847f0225058603481571c0a306c0a7816082e7001c0944161800e03dc03481f113d902ae03481571c0a306c0a780ab063603dc0f881139bfa030e22f8e02815701a40f38c1a811b001c095403f81ce0662004ce0301760024702845d08ae37f42a78dfe801300245e880090176382401f854f1bf900fe0468e071c0612bc068845f195e03ac0738df91a12367c316848b007e15dc172408d9c0612bc00480d1017602dc3ba8efd1bfa3804779845f00f612140188caf01d6039c59b8d9f1bf234246a6803f0576016c0cf903a8013380c06883ef1bfe03ac073805f095611446fc8d091b3e37f403a808d1f9a002470482bb207206740cf8d8901863532004c0eb1bf2017c70184ab1b3e039c6848075011a1b741768dfb0dce0d3406880ab0012381c0898e010462080c2b8862b1dd1044e2028278801303ac6fc80e71a12380c6cf808d01561b9c1a684ab01a215dc0d184d70c560022055ce030176120c2438b191c010236024803f0906121c7008405015500fe079825f1b99002670184ab00be002470081670092039c68480751b3e03ac6fc80d104be373401f829102261b7404681610906062c1c54113880a03445ef8be105da0db46fd82b51bee0cfc368849506fe173c2e585df1742)) (q (ReplayFast.packedGroup 6 0x88c58d8165026e18ac0018033162e0a2c31486cf036a2c8a019c03305aa0a02001c165026e18ac11186b10512024c15580a50336000a0a5c0dd160219bc33884310906088c58d81370c561ac4250840516ea07445878729056e0ad45898343162d04ee2f1813681bb0374076c13704461ab43588bd10c790376337866d0ce203740768693034d03b633786710862087206ec0dd043a117c22a8c6481bb03b463486710cda14f4338866f01ba089c63040dd82ca2eb42b88c65026e088c35686b11832037424180590c5612a47748745033231140dd813a81db19bc338801b0d62052c02c8165026e088c356845903ea2ecc1158c2518de00cc25880ed17a608b40a78151208e2dea076c0331766088c60f8165026e18ac3378673044203b400285d9189508b65d98223183e2e1c02c8165026e18ac53780050db6312c36785d905b60a2c0768281180d08ae3378671044f10143ad416582ca04dc11186ad0d6218f45e8822b16561ab43368671044d08ae0b286ad0cda19c459a82278b1214f210ecc5318ae11645934213856e08ac589420384462e1c0728b1a82cb1ab42858583160504de1188213044619bc326866d0ce208b45988b1301ca0adc09b8b270862120c10e8269161e17b40ec85b7169e0f3438b871f101a3da45808b570e7a2b543638b2900962cb42558457080205f45b983a1166a157c59c85430406059459181b5160908761168b3a826f08b459d822d16621144594866f0cda17b42e88b3d095e16dc22e8b35046203941098b13044609a45878227043a04da116c2310426088c337866d170e08b45f7823316be31dc2f685b7186609741138bd316f62d747cb86d30e1205445d94233845a08cc632845b18ee08dc12e8c32846f19bc33685ed0b6e084c5f78223170e08c43388bd316ba3e5c3698709029e150a119c66f0ce210c41098bef04621ac42018ad516ea1d0c5ad8bd30b6e0f32116c231042619bc338845f08b208b45f28be908622b5445c850309062d245dd8bf7057618b4394422d88b2117c116825d185619c445c8c2c845b08c422f866f0cda19c42f68233045a2f24201875a846716dc22c846308be088c5c3866d0ce22d747cb86d30e12053c119854318b508ce0a7866d0ce208bc2a18c68845f19c433784310d6208ba118c223183e2c6c111845f182e19bc33886b108b210c460c822f95aa2f1a10ecb05033e2c2a109c25104260434336821c842708ac2eb8251042508b65c68bd28457094458f42278cda19c40b285428447088c11386b11dfa08ac5e38ad5093908ae33786710862098c615826308be30ca113c263185a098c22c8c328447098c1328b1e843b0ecc6118c3e84332ba43068aec842b2b7c4758ae0842730cc22c8c2c8137001c04d407b80f6256a106c27b041a09b2108c383003d04160828d8283a32dd40e8420983b202ea0f0c385028104e621381388153086c10680a8815f180c4464015802a02ba025c6510cde0a7a002c00500950616002818482c300140b041b5800a1e3a0ccc00505d9064e002907083170014379417f800a091209bc00516f904ce0028132802b001400a412f800a40e2085c0051fbd03660028fd88177001422440b1800a1112052c0051015027600283ec811b02ec79d859280f7135421e40798436042a03bc145096501d6351818c80cf14d4095406194d22b2c03c806700c2023450b406194d22b2c03b89a311a62ae403d8ac900ea018453581150fc222da046ca69159601dc095853915262c84535407b94d217ac565407780ee29a4565407780ee29ac03080798bd22aea03bc07700f22ae41c985e50e422b0403d8ac880ef01dc28f40798a6a01e203bca1700ee14d455c85e5158201ee5e68ac680ef18ac0038a930cda21dc03a87f500f22ae403681cd134601dc09b834f02b2041c4f188b7157632ac0eb869f1ac101e62f2852315262b04221887700ea268c09b81e080ef2ae4564807509a628fa03ac07510ee1474549407580ea019c4d14075813a2b2c4698ab90a2a2a4a033c007132e2552030c061000e2552030c41f12650136003804c80a70734538400b8936066407c81f0800b001434786790fd100160058053025e1f3437b87fd065e207400280610161014e00287848017001c3d24005903a04bc03380050f9a1e6403a80790bd60a5440c400580ee001403d80d9004a12dc005402582fe33a2005c07b19d201ec3368c49000a062c052800b00ea01e401283ad1402343c166808d1a1611cc3508d0519ee13e46864025804a060403d8b8100a631aa06cc0d90941023603a8079070a342a03dc6a708fa023203bc7f300ee01ec03c85550e461f02002c0050d6a0264046c7fd0fae1be440c40058cda001410486b280cf084c108800580f601d403c86a700ce00145a6819316b1001603388330d4e02640da808d050e001406683bc836b019c7af807b00f22dac60283c9036a3032109c6b700f601e410880671e4e30140da85888423001c058412f84262074095853b0a6a005c097811100f601e405886a700ce08b41248193912e0842097c213103a086403082150256142c0c9812f027e08720c9c07700ea064c3be406180c2019a10ec07700ea064c3c0421984262074095853500ee01d410e4215825614d403b80750432085410ec1930f05085609580170a6a) (ReplayFast.packedGroup 6 0x5bc76b824300420ee4105402180c203a40458295021a008414d830f064604643258226804305d404c806100420a54086826b044e16440478120811703f414d826b052a04340128061018e089c0b78ed70b2217ec233808b048503f603080c7063a086401283af061e01840b7822706623b5c0fc8c950485009614a810d00c20094151826b044e1644674812081d3137c11e402599d205d414a8099004a06ec030810d01d205142b740e9844e164419183b704d60482012c295021a33a4113802501bb107412140258d4e05d40b5802501d2045404c811f052a33a40878007051603f4030803f02d20c8c0e2814504860ef423481f503e203720b4c10d076e1d3c1358169010e17e2074cce901d104864b6824281fb02dc1e981b702ea33a404c8295021a03a4090811511de0a2c0c185850486307420e8b8e81d30a540868007043209bc4998232804b0184353817502d6026401082950cb6199433483b704d609ec14b8617004a2fb407e81dd055a079c0cd81eb01d2176c12881a6852f19a41db826b0cca196c353817502d6026414a874f055e03a40f582970c1628d214bc10d052e089a0f5c10d010e07aa157c66902ea026401083b704f6077477542ad88220c2a0bac061055a090c11381ef02ea08f2156cce902de018411b902b04790a5603085e7044e008c2ef829505110aae2ef82270512021c17c4235846a39ba154c60709410a9e2878f1a854b23bc09842a1800e08c60c78218845b03d410e409f8016027c1bd816d000e002c4cb8218813f027c63e41038c9e090204fc0070016086400582fb013e265c32783370bbe043408180f50e9a08c20a5cc8d1ac2116c6ae4111843208b4199409f813e002c1848111010e052c1318e7904ca16bc440414b8dea03b2088c75911fd027e005809e82132134084400b8bd217ac0338393000e0a8404c811118fa1ce4098814b00161822150c06702e50a7e086829d81ea086214ac08712ee090a149c37b01361c841d98c40846b39dc2a68d9283eb39c466481571b5507be11b8559047907960f781e483c3101c0fa40e78d0a0782046c0e70119079611a81e4831f265c0b6412d831e04b47884291800e0862147cda90d46370a116c313062208b20d3c1a701b90a36234824280971c8402583030d7a180431e860b04d6179c0f5810c841b0904327821880f3181429b8d1500f21064106410d821a2bba145c10d11250466086811883d704340f54103821a040a144c10d15f1085e0868216850b0434182426f821a09ba141c10d05e5069608681a4834f04340d340c7821a031a140c10d103d09fe086881a84fb04345574279821a2522139c10d127109c60868a0284db043452b4261821a231a12bc10d124109560868910849f043456c4249821a28aa122c10d15fd090e0868a5a848304344fe423d821a2aca11bc10d15b908ce0868a8c84630434470422f821a27e2116c10d12e908ae08688ca83d304344814097821a07a404b8aee844f043457e422389aa14542bf421d821a249210cc10d12d1085608681a51cf1084e1d687f6841f086410a42058d4e0c8c05d41bd89b6009a047c27b1702108c0de40758cc2023a005c12b0d56019c0e9800b022201d204ccd3b07261afc1028d710132018447f855715fa296c6b88175156508260e88964832b070c0ca41bd885606f2101c27b0e3102a62f783230d4e02a43d441f589ea1d6a03ac6b700ea162206ece611cb615346c74075841e01d204ac9970129015606e88068007000c02a41d18006349a0cec00303390036001800c836b000c6104169800605a2047c003011d066e00184388333000c33d419780062f8a067c003019d05ae001844a82cb000c624414b80062e8a09dc0031db504de001842081f7000c07d40ed80061592074c003081d039600182a681bb000c23740bb800619aa005c0030016159204cc0030d7e181c02b8edb013233a44198f8f04aa2762052c6ab040230ba049c23b0d0e0c8c0744057800630a2025c25d12ad000e0498c330006115c22e8c2d045e30aa001c05704461ab4358863d0096000c337866d0bda099c129825f0b6e02ec0b18c368097029406e805704461ab4358863d00ae000c326866d0095037606e80030cde193432a866d0ce21ac43ba8efd093a150c0b5825306de35c40d38c2a81bb015c00182230cde1ab433686b10c7a17b4133825304be16dc02b8223178630fc5b78c3b1866304400482bb097606b407282088177000c11180451786304400483cd16a1012e129804a814b000c1338c3680af015c049c2670005015e02b809317a230b2049cc330cda19c422b853d186d015e1118c111866039402b80030cde19b42f6825304be16dc2e88009178630b415b83cd03b212ac22b8b51017630dc0228163174e067c5b740578d5a015c61685d11355015e1118003182230cc072862b0ae219bc33886b100be12ac2288c2b0862012421b848300ae2e9c20284d709421d142df8199184d00ce0cb8b4a800703b4001803308b6118c6324033800604dc11186ad0d6218f4598845708ba2ca42818b26800703740768b2900062c9c2288b308007037459a81650cde19c400d8003160a2efc82340038cde19c421880dd01da2ca402f8223163604dc35686b10276052c02786c70c7a2cc421b82031676084c5878b2d0952))) (q (q (ReplayFast.packedGroup 6 0x256c04f80150b1e14e432d8714815f163c057895b002a14e42d2841705ba196c04fc397013d02be01289670446252a055c101051d027e0ff80148137002c533809714e2282c0e38015044617ac5454097812e299c00a8007128a265404d85e9072e29e42f28a8108862ad447e809f0f3628ca04fc01500161adc02b860704020f5c091409b8016282c432851d0f11025e00a8007012e234c0944097802a29c42f58a671516002c28a87e1141502261c18014801700541c9800a802f288c05484d515a1002e04b8017083e002c03387571549005e00a86b90ea6005c47e809b0096005c54086fd0111025e00a86b90ea6009400b804b0112025c04f8a7d11f2019c37e8a74813f005c04b8a67002a002c26a8097002e012c095850b01522a0204dc5e914f1025e00a812b0a1613ba005c0150bd20054005801714e204ac28582a709de107c54a408b9baa32a422f8dd881130224003806712b9002e00a81d30015022600a8007011220dc0e9895b019e001c00b89448113005400b812b029e027c29f408792b6269455a8ace802f005409584f7002d019e2f48014802f0054095801704ca1a8c4554017802a179409586a300ce005c29c81010319019e00a86b902561a8c29c8f2111de005404580670256021c35185e50d321ae47908089002e063413b8197036a05941fa8753075628a2045c01502561a8c04485391152026a044c015025614e435c8f210549021e00a84f7025502162e3887e81032edc0c640539416014c078404d802a04ac413404b8bca0052013ceb11d7a116c67840258bd60052011c0150a6a00861948015800e0054003804b00c2008410e8023048a3b2c26882428043008c010821c8047179c0114021841a0084040827d004e098401181070a160c041278d7b004a0a2a010c023010200840fc8c3105122664113402185c6008c0408299010a02ba00ac21900420054081404b80420922012c1c300c606544b34023809602ec010801504810086040808b004600840038110804300840038089012d008e0118687004a05242864025809a009411386070046177c08680dd1579009601180250bbe0434003808712ce0a0c4f9822e810f001c01185df021a02ac13c808712b502ae055808701ea07a2055c9e712fe0952043c4d5018e14542bd404d804a01340d2806106f6021a044c5df0045021e0f7821f1ced013601185df12f20dec043804d0a8a217c61c40878096001c17d8219021a02ac0fc81cf04d60df41dc85610481012e086821d000e0a72012c5e30047008c025821d004a179c0114025800e043414486fd0431008e00380e90112039c01183b3010e01840698025042d039e2a280e6804703a401180c783de0182011c08701120a2c0748281047a08dc12282930a32031c3d78243004617b2063c23d046e08ac0ac816c81130224074808707660e4410a4089810e020414482270b2a02242148603028e1272044c0e9010e089c1448007021a022417d86071219022648482830112031c31740e781ce0202074c08b0101039e08385ec804b00945cd40d3844e0c2c0f7821f051a3aea067c5210eb9025e086822d04310206119823d01023c6a013c097004d02ee32782908153110c232409388b6370203cc9e1194a115c6514043846a003609a84591cd636442a68e64800717942d9838502621a1400186650cce0032001c0430b66091c073832512761a141c281310cd20aa400140438b660e14098868503c202ea015cd35155100860038219002a05240c74015802a033c003823704620924010812d045500561508323002a00840868249045609141138341000e0864021826b0bf215d4043860f0c2208ec04983b907ca0f9c17381c3037e02c4015828a80870084124822b076e0a6c0b783b907ca0b7c19b81f9189d00ae1c08008802b0a4400a84e70bce01e200ac5e7044e063c119824506820ccc19b8933062e00ac323864303f2010c20b8a19049209fc14480871422172417083ff002901e61198007043209141138021045609241408605065e08c419182030152086c144857504d60a6c0c883b9046e0f9c03c81c30515031e12b84d504a902662318cc6811f397466584551ccd022e609809e804f022c01382a08117179c04c40278646009c17a83b9011e2a3c074402782de031c1198061004202643538027040e179c0de86c10f7a1bbc2ab8467093a105c6498584804f05bc0038021026e1a9c01380ed044e0184063823309ba023c76b827104e6022c13640c7915202642f380c703f204e464082eb085e03f40698181006a0aac135871881a7026401088a9018e07e43998c8105d6179c07e80d3027210bc0ef80070d4e0bd408a810f06e206640f8828b007e187c343836306b20a241d982850296055406a40fd8132031c0fc8139004222a464082eb085e077c39986a701fa0bd401380ed01a6317207ec6a70042026406381f9027222a464082eb085e060401380ed044e00d40ef85e70bbe0a2404381e5023a07da063c0070d4e031c0768024818f02642f3808f04320924122846d02da0c8c06340e9848a1ee41244099800e0262063c2e30395026614f808e812f1abc0108096811f008410e408b86460b8c3dc83b9053609ac3c3810d0bbe0a242ba8226804b009c010c227000e08640ba809904920094030823d09be) (ReplayFast.packedGroup 6 0x4e02580bf0026026422e84571cb202ac13a40998026012c036c067004a397c2288e69013e09d426280651cf9004e025809904a60024036825f04ca019c01284e90126004c22b88948027038c02e83411c6a375c15b8179101a004c68b84351cca12a4085819f02b6357204cc0dd00d613a404c8e6880db02fc025800700da030400e809c81bb037422e84631989037672f845f199902ae22b8e59098639842b9801680d7115c035409d813a333422f84591cbe11fc734409d88ba118c22b8cc508fe331a049cdaf08ae36a200ac01508c611640554027804e024c676845719e5024e2318b6280f3000c12e80250042182c0018011012618bc0298079011e21b40e68a988127000c6778e171d6a35fc6f88eaf0962098c72482b7013a014a03cc51d0a2a21ea029cca50126371a015c053005607540a9810480a73af40a98d808017002c029401580f20052062c00b0189036e005821280ef002c03b406d80da005206bc1fb002901460058050817f02fc00a40d3801606a2068c00b0289033e00589da819b002c33a40c78016209a05ec649002902ee29d801481731a7c00a40b78d6e005204dc69b002902563428014811f002c507407d8016282a037c00b07ad0166005884a80af1a8c00a404f801625ea023c00b144100fe0058a1c807b14e400a403b8a6a005201ac09b116500461cb8014801f026c41040058a2a005a001c015186a001c00880050a7200d4007803b009e023c34e85e903e62edc11080e5000500ee01a8c59002a011c71b80b90076002415b80350022001429c803f0bca22e413a85bb1cba129c73b803d0326068c6d6400f806a097c00a8047001e00d400880050a7230d4003869d0d3217942f48275031a07cc0ce8bb716ea088402b832c808f096401a400f8016129c71b800f028a3942007c0b90076002415b805d000a004401f80950216003c0af8d5e8077091c01ac0150bd6005400880050a7217942f4803517a213a402c8e78806b005401a804f0bca3764665803b03b2011c6d6405980ca3972027c00502ce0042023cccb1cce00fc06d806f0da63e5c02340358012094c00a8dd90022001429c803f1996016434c824d0bca17a471b811714de1b4c36a83571f9a02dc733818d003610c45db848301e6346c03e804f086a00d40bd8e6f07f6102425883b101760ecc12d883e817708e41028287076620fa05bcc350f923bf403881971cf239bc11c8bcf06b60aec3768d5f03563942002c0150bca0054002809f0bd602dc05d8e7909d239742f480648177131431340b7819a09d2032c20f083e028a002c0151cea399c22d8453199639741328e3700ca17a4129825f086a00246ec8e6f000a02dc0bc80bb1ca20b6c1698e791c3e20fc2e18bca816f00547338e7508b6332c00885e904a6097c6ec84531cba10d47378005019200240ec802f04ca38dc1a08dad029a03840048d5f0ad6067c16d81851cf1001600580bd068212c473a845b1996099471b8009056e00fc6d680e1000a357c2b584ff110e0f740d98d92800b002c07084b103b20adc02f843f1ca202dc00281770c5d02f673a845b1996099471b8009002205e438d8ef11b5a277c0ad8d5e81770adc05b80b981c236b205bc80d02fa02560d08dac80cb005473a845b199617ac1328d1b1c6e097c6ec825300120764009804782ee0ecc73c4011802a011c73a804b00ca399c22d845319963974022822504ca346c2f5825304be076c71b80091bb2004473c40658096019406b8cca80cb012c0238e7508c213a472e4047802a001c61a80411cba1a64023803f0bd217942dd84bd1cee019429a85f480cb042424f81d1167d011e003803f106e30d4020818d008a097c1328d1b04a6376471b8095001101060f88bfb002a1a642d680fa807f36b4003803f1996053c0ab8d131cea044c07b818d208e3bf407f823500c100fe00a8007008e01940a780410a6a259409480f9007d010600a814f016e011c6718e37008a346c47780d11abe019429f84f71cba01042f2825304be035c0048dd91cce07641e682b700260ff42208133045102de0a7809186e202dc4774065802a001c6d6814f1cea054c6af837103ae0ca405e806c80c713542984017802a17ac0038017082e019c0488ad0802f002c56d806715a228744ad87fb002e244c0fe88a505c6018c1f28ecb058e13340c583550b4e163c2c8861c802f005456d806715a2005c05d811501722e040328a45083a144205dc06714e22b4420f8091802a17945118ad2802f256c45e801701361f2c2878a9c802f002c45e8a1d002e024204fc4e91449005e00a8adb153a14e40338ad10bca0e5c04f8ad3002e110c20b841d1cd21d841008a44813f00542f28ad30bd22b6c5688a2308ba17f456b40918016027c413809101762b4c00a87ff132e06244d486a70bba084205dc0b90afe13545588b9300c102e605c88710a2a21fa05cc51d018d024600588270b6e040405d80b90122110c063c52f153902e600588270b6e040405d80c7019e0054005850b003a089403680b9016e03ac1ee826703c5033e65184631b81031e28581251b7a118465140bb8156110c55887dd153902ae1478014813f005404f8837015e070c4a5804b12be147422180aa815f002c49a409f802a179400a809f0bd2257204fc0150016257c49a80af038e)) (q (ReplayFast.packedGroup 6 0x4ec46b40118016000c00c8013004a019c007801115da2ad43ae8001006a31e447c40118002002c001802500ce004453a813f149100460008025001628bc00184ef1515002e001801900260054007800b0002003c03387cb14f1002e0008067000a003463a807d002229c426a8ecb0afe0734005882918f210c40848ea8802300040088ab51329000e00780030a5231d4033800d1109000e000806714f21bf4000806714f20064009800d0022030c604800318f207b2008c001003623f463c81c91445003e000800d00ce20dc4ae8945001314a43ae4003801e0006006802300020054025809f0042013400440018046087c00086a700420054025809f0046007c001801d00ce059402a830f00122044006800503ae0044012800700c2009c00b80790056021200bc33300f500060028015002e15c4000806f043e06c2000c061002e033c28a85590ae2087c6e58017019e145400080211b0a33cc0a8800d0199005e011801680030574000402184ce000200fc0b90001007604d800080330974000401580ae0002009c263000100461288000801b00440004009802a014a002c0890001000e000805716a9000601280130002012c00280bb0006094c004801d06d2247c05e80190019007600280bb01210036009800101ae012c00280bb00ce094c1328095000e0da405082088007003400e841f00ce012c1d9820f19a2117c001401d803a019c0258007003e2bdc57689230c72259a00fc01d0096007c0698bd1009600a403380211236288c48b402180ce012c07a8aa515c600840234029800e02bc4af88cd1296008617184431c69007e0008067000a02ec003801f17f6398a00fc067009600b200ec001016e00a400e8171003d0076000804b076600340338021003a00b6077820e8053004c00080d7000a02ec0b94021883e293200fc1310275007600980d7016e3104731813b08610036009800101ae001c4a2800d0026000405b80670096035c5338a791502110c1d980a3188239b409d84e90392398a00dc09711690036009800101ae019c5c5400980ea004a000c04b001a0094004801d0006116400084e900360ecc736401b801a0024033801d000213a410f8003095e004c00284591aba037c01e814f068239ac0d6801f00360d140c98d910582036c70e401b80362edc001845900d2001c01b8039086e210c68b80330061007e00184af01be11640a780131262393c12382c702c2375a000c00301be117c00980690002053c04a818d1ab609d45e881970b76129c73183231cc203140d689311c9a091c163816101150076002815f0019002610f8009004a0eca00cc0c50991002600c825f003200346678cd100ce091c12c8cb9003a004c00482b700ba02540a08cd1199e12ec09883410286327c07081a3025e02c45ab80d51dfa13a413b8197199233141fd8323000612141cf8f31023500660098341003209946548ccf19a2093425d800900ba07641628229101a327c0d1810b01c6000a00cc005001a00640b38cd08033019c0098095068200640988ccf04d232e425d82bb003a0d7c1b08c9f032e330c07081a3014e0f8c06c80ad035d00760128005001a00f40a78c8d003a0194662401d835a016c15d84bb00260d042748cc70a0204f47da81170215006600681670009003601780030042168c0098095000e049c10f801f00c201fc00c8029005a020c00e8b25001900be098808d11dd00860338ae30026001c55288090886009400f80a50089004e01280050076019c02580bb007a004c554804115c5004e0098067000a00ec01e804b005e0084001818d0036053406580c90372189c00a803f001202ec04e8b52807f012c0098005007601c401e802100ce00fc0a680c9010208fa01fc067000a00ec038803d0042006c0c6403b83ae004a018c04300c100860098021000900be13b82750062032c0a6402182c622b2009c067005e004c00b8021039a00ec34a8025002e00fc4df403b80260094017803b0041011600b8063000500ee00b81cd000a142c3ee8ab0804300140108aa50a1621c401e875d14cd00860228013002e00ec02580050a16110c024803d110a20ec55a8831004a224401084d50c0e02a410084171702031c6d44049802601240128017007e2a2a024c0130eae005a022c02f00260014285800712ba24b40228837007a061a022c017000e073434a894a8083011420f8040808b00142858f03008329c453e803f89aa000a01dc03b009600142858ae3111200f4540839b155100ee017804b002626e45548017039a1a52017c08f000a142c017804700b200f41cd807c805f013c009803f13ee0182010c005007a02ca009c007000a00ec00980bb0251004e025800500260144010800701760102010c04b004202dc4d54021831a004e00280bb008a00ec00380b4800b000c009806700960094003806d004213a4049802f08ae118c2bc8cc704ca094c71a800900ba00140f180771cd6068c02480d1099239b2024c62d010e05fa002c005011d00be025806d09d2024c071801300ce0094734805f095601ac132804904be094c71c8ddb038200240ec81db00e6053c01780990992188c72986e11c4206844c240998196131c068814d1cf6394c6b085010b7901b6025809900d902762bb80168133012c22e84571cb209d42dd85850155) (q (ReplayFast.packedGroup 1 0x140018000800b00340018ae300122222000c0011501000e0008067000a003c00a801f004a0084001824b001600444d789910b1e107c4e286391302) (ReplayFast.packedGroup 0 0x380670096)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32976 : (runProg 6 (evenMask 217) (s32976,get4 s32976 0) p32976).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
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
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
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
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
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
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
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
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h46 h54 h58 h61 h63 h64 h74 h80 h84 h94 h104 h107 h109 h110 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u20 := (R u84 Z970 84)
  have u100 := (R u36 Z1818 36)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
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
  have good : Claims4 f s32976 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4679 u117 117),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z885 u20 20),Z5601,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u1 Z1672 1),Z6464,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2813 126),(R Z7591 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4891,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1072 u117 117),(R (R Z5782 u63 63) u127 127),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R (R Z1923 u109 109) u117 117),Z6708,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u57 Z3034 57),Z7769,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z5279 u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1222,Z5954,Z1222,Z1222⟩,⟨Z2207,(R Z6912 u104 104),Z2207,Z2207⟩,Z3445⟩,⟨⟨Z631,Z5461,Z631,Z631⟩,⟨(R u84 Z1428 84),Z6232,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2486,(R Z7284 u104 104),Z2486,Z2486⟩,Z4079⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4741,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z915,(R (R Z5642 u63 63) u127 127),Z915,Z915⟩,⟨Z1729,(R Z6516 u104 104),Z1729,Z1729⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z7648 u28 28),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨Z297,(R (R Z4965 u63 63) u127 127),Z297,Z297⟩,⟨Z1112,(R Z5804 u107 107),Z1112,Z1112⟩,⟨(R (R Z1974 u104 104) u110 110),(R Z6785 u80 80),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨Z3116,(R Z7798 u104 104),Z3116,Z3116⟩⟩,⟨⟨(R u74 Z485 74),Z5310,(R u74 Z485 74),(R u74 Z485 74)⟩,⟨(R u121 Z1271 121),(R Z5992 u28 28),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u36 Z2253 36),(R Z7000 u28 28),(R u36 Z2253 36),(R u36 Z2253 36)⟩,Z3517⟩,⟨⟨(R u7 Z713 7),(R Z5485 u109 109),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1464,(R Z6300 u80 80),Z1464,Z1464⟩,⟨(R Z2556 u117 117),(R Z7425 u80 80),(R Z2556 u117 117),(R Z2556 u117 117)⟩,(R Z4299 u117 117)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4824,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z997 84),(R Z5734 u117 117),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u36 Z1771 36),(R Z6568 u28 28),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u57 Z2940 57),(R Z7707 u104 104),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z5050 u63 63) u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1145 7),(R (R (R Z5831 u63 63) u109 109) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2019 71),Z6835,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z3315 u127 127),Z7850,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z522,Z5376,Z522,Z522⟩,⟨Z1341,Z6036,Z1341,Z1341⟩,⟨(R Z2291 u107 107),(R Z7193 u80 80),(R Z2291 u107 107),(R Z2291 u107 107)⟩,Z3663⟩,⟨⟨Z768,(R (R Z5508 u63 63) u127 127),Z768,Z768⟩,⟨Z1564,Z6360,Z1564,Z1564⟩,⟨Z2631,(R (R Z7469 u80 80) u104 104),Z2631,Z2631⟩,(R (R Z4419 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4864 u117 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1013 84),(R (R Z5757 u107 107) u117 117),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u36 Z1833 36),Z6630,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u121 Z2959 121),(R Z7745 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z342 7),Z5233,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1191,Z5854,Z1191,Z1191⟩,⟨(R u121 Z2117 121),Z6856,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3375⟩,⟨⟨Z580,(R Z5413 u117 117),Z580,Z580⟩,⟨Z1384,Z6100,Z1384,Z1384⟩,⟨Z2423,(R Z7253 u28 28),Z2423,Z2423⟩,(R Z3939 u107 107)⟩,⟨⟨(R u1 Z827 1),(R Z5563 u109 109),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1606,(R Z6412 u28 28),Z1606,Z1606⟩,⟨(R u116 Z2697 116),(R Z7534 u104 104),(R u116 Z2697 116),(R u116 Z2697 116)⟩,(R Z4594 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4692 u63 63) u127 127),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u84 Z892 84),(R Z5613 u117 117),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u65 Z1695 65),(R Z6476 u104 104),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2821 u117 117),(R Z7596 u28 28),(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨Z268,(R (R Z4897 u63 63) u127 127),Z268,Z268⟩,⟨Z1076,Z5786,Z1076,Z1076⟩,⟨Z1931,(R Z6749 u80 80),Z1931,Z1931⟩,⟨(R (R Z3069 u107 107) u127 127),Z7773,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R u74 Z469 74),(R (R Z5288 u109 109) u117 117),(R u74 Z469 74),(R u74 Z469 74)⟩,⟨(R u84 Z1226 84),Z5968,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R Z2213 u171 171),(R Z6961 u28 28),(R Z2213 u171 171),(R Z2213 u171 171)⟩,Z3470⟩,⟨⟨(R Z651 u109 109),Z5466,(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1432,Z6248,Z1432,Z1432⟩,⟨(R (R (R Z2504 u80 80) u104 104) u110 110),(R Z7322 u28 28),(R (R (R Z2504 u80 80) u104 104) u110 110),(R (R (R Z2504 u80 80) u104 104) u110 110)⟩,Z4210⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4774,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z938 u20 20),(R (R Z5651 u63 63) u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1755,(R Z6536 u28 28),Z1755,Z1755⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z7655 u104 104),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4983 u109 109),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1123 u94 94),(R (R (R Z5810 u63 63) u107 107) u127 127),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1981 7),(R Z6796 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z3195 126),(R Z7808 u104 104),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u74 Z489 74),(R Z5323 u117 117),(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u121 Z1279 121),Z6002,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u36 Z2257 36),(R Z7004 u104 104),(R u36 Z2257 36),(R u36 Z2257 36)⟩,Z3546⟩,⟨⟨(R u7 Z720 7),(R (R Z5493 u63 63) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1484,(R (R Z6312 u28 28) u80 80),Z1484,Z1484⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R Z7446 u28 28) u80 80),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,Z4319⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4836,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1001 84),Z5740,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R Z1814 u100 100),Z6580,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u57 Z2947 57),(R Z7723 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z5055 u63 63) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1158 71),(R (R (R Z5836 u63 63) u109 109) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2024 u104 104),(R Z6842 u28 28),(R Z2024 u104 104),(R Z2024 u104 104)⟩,Z3321⟩,⟨⟨(R Z543 u107 107),(R Z5388 u107 107),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨Z1358,Z6050,Z1358,Z1358⟩,⟨Z2306,Z7204,Z2306,Z2306⟩,Z3754⟩,⟨⟨Z775,Z5532,Z775,Z775⟩,⟨(R Z1579 u63 63),Z6370,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R (R Z2635 u52 52) u179 179),(R (R Z7480 u80 80) u104 104),(R (R Z2635 u52 52) u179 179),(R (R Z2635 u52 52) u179 179)⟩,(R Z4453 u117 117)⟩⟩,⟨⟨⟨Z141,(R Z4869 u107 107),Z141,Z141⟩,⟨(R u84 Z1017 84),(R (R Z5764 u109 109) u117 117),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1879,Z6638,Z1879,Z1879⟩,⟨(R u121 Z2963 121),(R Z7750 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z5246 u63 63) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1203 u20 20),(R (R (R Z5859 u63 63) u117 117) u127 127),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z6864 u104 104),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3382⟩,⟨⟨(R u74 Z588 74),(R (R Z5417 u63 63) u127 127),(R u74 Z588 74),(R u74 Z588 74)⟩,⟨Z1388,Z6184,Z1388,Z1388⟩,⟨(R (R (R Z2450 u107 107) u109 109) u127 127),Z7258,(R (R (R Z2450 u107 107) u109 109) u127 127),(R (R (R Z2450 u107 107) u109 109) u127 127)⟩,Z3976⟩,⟨⟨(R u65 Z843 65),Z5575,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z6422,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨(R u116 (R u84 Z2707 84) 116),Z7542,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,(R (R (R Z4619 u63 63) u107 107) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4709 u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z901 84),(R Z5625 u109 109),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u65 Z1703 65),(R Z6494 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2829,Z7608,Z2829,Z2829⟩⟩,⟨⟨Z288,(R (R Z4902 u63 63) u127 127),Z288,Z288⟩,⟨Z1088,(R (R Z5794 u107 107) u109 109),Z1088,Z1088⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6756,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),Z7779,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u74 Z476 74),Z5296,(R u74 Z476 74),(R u74 Z476 74)⟩,⟨(R u57 Z1239 57),Z5976,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2245,Z6988,Z2245,Z2245⟩,Z3489⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z5470,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R u84 Z1437 84),Z6264,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u57 Z2512 57),(R Z7355 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,(R Z4240 u117 117)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4783 u63 63) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z943,Z5715,Z943,Z943⟩,⟨(R Z1759 u100 100),(R Z6548 u28 28),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R Z7688 u28 28),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u7 Z317 7),(R Z5017 u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1128 u94 94),(R (R (R Z5815 u63 63) u107 107) u127 127),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u7 Z1990 7),Z6810,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3204 126),(R Z7824 u104 104),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z493,Z5334,Z493,Z493⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z6010 u104 104),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2261,(R Z7027 u104 104),Z2261,Z2261⟩,Z3609⟩,⟨⟨(R u71 Z742 71),Z5497,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1495 u94 94),(R Z6328 u80 80),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u116 Z2599 116),(R (R Z7450 u28 28) u80 80),(R u116 Z2599 116),(R u116 Z2599 116)⟩,(R (R Z4367 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4853,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R (R Z5746 u63 63) u127 127),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R u36 Z1819 36),Z6600,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u121 Z2951 121),(R (R Z7736 u28 28) u104 104),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z334,(R Z5214 u109 109),Z334,Z334⟩,⟨(R u71 Z1167 71),(R (R Z5842 u63 63) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u36 Z2042 36),(R Z6847 u28 28),(R u36 Z2042 36),(R u36 Z2042 36)⟩,Z3328⟩,⟨⟨Z551,(R (R Z5393 u109 109) u117 117),Z551,Z551⟩,⟨(R (R Z1365 u28 28) u155 155),(R Z6062 u28 28),(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z7223,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3823⟩,⟨⟨Z780,Z5545,Z780,Z780⟩,⟨Z1585,Z6380,Z1585,Z1585⟩,⟨(R u116 Z2645 116),Z7518,(R u116 Z2645 116),(R u116 Z2645 116)⟩,(R Z4524 u109 109)⟩⟩,⟨⟨⟨(R u84 Z179 84),(R (R (R Z4875 u63 63) u107 107) u127 127),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1044,(R (R Z5773 u63 63) u127 127),Z1044,Z1044⟩,⟨Z1894,(R Z6656 u104 104),Z1894,Z1894⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7755 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z5268 u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1209 84),(R Z5863 u117 117),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2164,(R Z6875 u104 104),Z2164,Z2164⟩,Z3388⟩,⟨⟨Z609,(R Z5427 u117 117),Z609,Z609⟩,⟨Z1392,(R Z6196 u28 28),Z1392,Z1392⟩,⟨Z2454,Z7266,Z2454,Z2454⟩,(R Z4020 u109 109)⟩,⟨⟨(R u65 Z851 65),(R (R Z5580 u63 63) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1653 u80 80) u94 94),(R Z6432 u104 104),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨Z2732,(R Z7557 u104 104),Z2732,Z2732⟩,(R (R (R Z4646 u63 63) u109 109) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4727 u63 63) u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z906 84),(R Z5634 u117 117),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1718,Z6506,Z1718,Z1718⟩,⟨Z2848,Z7627,Z2848,Z2848⟩⟩,⟨⟨Z293,(R Z4948 u117 117),Z293,Z293⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z5799 u107 107),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z1960,(R Z6769 u28 28),Z1960,Z1960⟩,⟨(R u116 Z3105 116),(R Z7788 u104 104),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u74 Z481 74),Z5304,(R u74 Z481 74),(R u74 Z481 74)⟩,⟨(R u57 Z1248 57),Z5984,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2249,(R Z6995 u28 28),Z2249,Z2249⟩,Z3501⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),(R Z5474 u107 107),(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨Z1443,Z6280,Z1443,Z1443⟩,⟨(R u121 Z2541 121),Z7362,(R u121 Z2541 121),(R u121 Z2541 121)⟩,(R (R Z4251 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4811,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z948 84),(R Z5723 u107 107),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1763,(R Z6556 u28 28),Z1763,Z1763⟩,⟨(R u116 Z2911 116),(R Z7693 u28 28),(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u71 Z321 71),(R Z5038 u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1137 7),(R (R (R Z5822 u63 63) u109 109) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1996 7),(R Z6829 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3303 126),Z7837,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z514,Z5371,Z514,Z514⟩,⟨(R u74 Z1317 74),Z6018,(R u74 Z1317 74),(R u74 Z1317 74)⟩,⟨Z2284,(R Z7178 u28 28),Z2284,Z2284⟩,Z3642⟩,⟨⟨(R u71 Z749 71),(R (R Z5502 u63 63) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1553,(R Z6348 u80 80),Z1553,Z1553⟩,⟨Z2625,(R Z7457 u80 80),Z2625,Z2625⟩,(R Z4392 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4859 u107 107),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R (R Z5751 u63 63) u127 127),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u36 Z1825 36),(R Z6612 u104 104),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u121 Z2955 121),(R Z7741 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z338 7),Z5220,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1174 71),Z5850,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2083,(R Z6851 u104 104),Z2083,Z2083⟩,Z3355⟩,⟨⟨(R (R (R Z569 u10 10) u28 28) u140 140),Z5401,(R (R (R Z569 u10 10) u28 28) u140 140),(R (R (R Z569 u10 10) u28 28) u140 140)⟩,⟨Z1374,Z6080,Z1374,Z1374⟩,⟨Z2402,(R Z7248 u28 28),Z2402,Z2402⟩,Z3866⟩,⟨⟨(R u1 Z814 1),(R Z5553 u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1602 u127 127),Z6400,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2658,(R (R Z7526 u28 28) u104 104),Z2658,Z2658⟩,(R Z4555 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4885 u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1051,(R (R Z5778 u63 63) u127 127),Z1051,Z1051⟩,⟨(R Z1919 u109 109),(R Z6676 u104 104),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u57 Z3021 57),(R (R Z7762 u28 28) u104 104),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z5274,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨Z1217,(R (R Z5868 u63 63) u127 127),Z1217,Z1217⟩,⟨(R Z2183 u110 110),Z6906,(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3427⟩,⟨⟨Z621,(R Z5439 u117 117),Z621,Z621⟩,⟨Z1424,Z6212,Z1424,Z1424⟩,⟨Z2472,Z7274,Z2472,Z2472⟩,(R (R Z4046 u63 63) u127 127)⟩,⟨⟨Z864,Z5584,Z864,Z864⟩,⟨(R (R Z1658 u80 80) u94 94),Z6448,(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z7578 u28 28),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,Z4666⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4683,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z887 u20 20),Z5606,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u65 Z1689 65),Z6468,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 Z2815 126),(R (R Z7592 u28 28) u104 104),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4892,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1073 u117 117),(R Z5783 u117 117),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1924,Z6722,Z1924,Z1924⟩,⟨(R u121 Z3046 121),Z7770,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z5283 u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1223,Z5956,Z1223,Z1223⟩,⟨Z2209,Z6920,Z2209,Z2209⟩,Z3446⟩,⟨⟨(R Z647 u109 109),Z5462,(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u84 Z1429 84),(R Z6236 u80 80),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R Z2501 u104 104) u110 110),(R Z7286 u104 104),(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,Z4083⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4747 u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z917,(R Z5643 u117 117),Z917,Z917⟩,⟨Z1743,Z6524,Z1743,Z1743⟩,⟨(R Z2874 u117 117),(R Z7649 u28 28),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨Z298,Z4968,Z298,Z298⟩,⟨Z1114,(R Z5805 u107 107),Z1114,Z1114⟩,⟨(R Z1975 u110 110),(R Z6786 u80 80),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u116 Z3117 116),Z7799,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u74 Z486 74),(R (R Z5311 u63 63) u127 127),(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u121 Z1274 121),Z5994,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2254,Z7001,Z2254,Z2254⟩,Z3519⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5487 u63 63) u109 109) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z6304 u80 80),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨Z2560,(R Z7440 u80 80),Z2560,Z2560⟩,Z4303⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4825 u63 63) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z998 84),Z5736,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u36 Z1773 36),Z6572,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u57 Z2941 57),Z7708,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z327 71),(R Z5052 u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1146 7),(R (R Z5832 u109 109) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2021 71),(R Z6839 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3318⟩,⟨⟨Z525,(R Z5378 u117 117),Z525,Z525⟩,⟨Z1352,Z6040,Z1352,Z1352⟩,⟨(R (R Z2292 u100 100) u107 107),(R Z7194 u80 80),(R (R Z2292 u100 100) u107 107),(R (R Z2292 u100 100) u107 107)⟩,Z3670⟩,⟨⟨Z770,(R Z5513 u109 109),Z770,Z770⟩,⟨Z1574,(R Z6362 u28 28),Z1574,Z1574⟩,⟨Z2632,(R Z7470 u80 80),Z2632,Z2632⟩,(R (R Z4420 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4866,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R Z5758 u107 107),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R u36 Z1836 36),Z6632,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u121 Z2960 121),(R Z7747 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z5234 u63 63) u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1197,(R (R Z5856 u63 63) u127 127),Z1197,Z1197⟩,⟨(R u121 Z2119 121),(R Z6858 u104 104),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3376⟩,⟨⟨Z581,(R (R (R Z5414 u63 63) u117 117) u127 127),Z581,Z581⟩,⟨Z1385,Z6172,Z1385,Z1385⟩,⟨(R Z2425 u63 63),(R Z7254 u28 28),(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3947⟩,⟨⟨(R u1 Z828 1),(R (R (R Z5565 u63 63) u109 109) u127 127),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1614,Z6416,Z1614,Z1614⟩,⟨(R u116 (R u84 Z2699 84) 116),Z7535,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,(R Z4595 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4693 u117 117),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z894 84),(R (R Z5616 u63 63) u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u65 Z1698 65),Z6480,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2825,Z7597,Z2825,Z2825⟩⟩,⟨⟨Z269,(R Z4899 u117 117),Z269,Z269⟩,⟨Z1077,(R (R Z5787 u63 63) u127 127),Z1077,Z1077⟩,⟨Z1937,Z6753,Z1937,Z1937⟩,⟨Z3071,Z7775,Z3071,Z3071⟩⟩,⟨⟨(R u74 Z470 74),(R Z5290 u109 109),(R u74 Z470 74),(R u74 Z470 74)⟩,⟨Z1228,(R Z5970 u80 80),Z1228,Z1228⟩,⟨Z2242,(R Z6972 u28 28),Z2242,Z2242⟩,Z3471⟩,⟨⟨Z652,Z5467,Z652,Z652⟩,⟨Z1433,Z6252,Z1433,Z1433⟩,⟨(R (R (R Z2506 u80 80) u104 104) u110 110),(R Z7333 u28 28),(R (R (R Z2506 u80 80) u104 104) u110 110),(R (R (R Z2506 u80 80) u104 104) u110 110)⟩,(R Z4220 u107 107)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4775 u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z940 u20 20),(R (R Z5652 u63 63) u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1756,(R Z6538 u28 28),Z1756,Z1756⟩,⟨Z2878,Z7656,Z2878,Z2878⟩⟩,⟨⟨(R u7 Z313 7),(R Z4987 u117 117),(R u7 Z313 7),(R u7 Z313 7)⟩,⟨(R Z1124 u94 94),(R (R Z5812 u107 107) u117 117),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u7 Z1984 7),Z6799,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z3197 126),(R Z7809 u104 104),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u74 Z490 74),Z5325,(R u74 Z490 74),(R u74 Z490 74)⟩,⟨(R u121 Z1280 121),Z6004,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2258,Z7005,Z2258,Z2258⟩,Z3547⟩,⟨⟨(R u7 Z722 7),Z5494,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1485,(R Z6316 u80 80),Z1485,Z1485⟩,⟨(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R Z7447 u28 28) u80 80),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178)⟩,Z4328⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R (R Z4837 u63 63) u127 127),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u84 Z1002 84),Z5741,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z6582 u104 104),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z7729,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z5056 u63 63) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1161 71),(R (R (R Z5837 u63 63) u109 109) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u36 Z2035 36),(R (R Z6843 u28 28) u104 104),(R u36 Z2035 36),(R u36 Z2035 36)⟩,Z3322⟩,⟨⟨(R Z544 u107 107),(R (R (R Z5389 u63 63) u107 107) u127 127),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨Z1359,Z6052,Z1359,Z1359⟩,⟨Z2308,Z7211,Z2308,Z2308⟩,Z3756⟩,⟨⟨Z776,(R Z5534 u109 109),Z776,Z776⟩,⟨Z1580,Z6372,Z1580,Z1580⟩,⟨(R u116 Z2640 116),(R Z7483 u80 80),(R u116 Z2640 116),(R u116 Z2640 116)⟩,(R (R Z4466 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u36 Z156 36),(R (R Z4872 u107 107) u117 117),(R u36 Z156 36),(R u36 Z156 36)⟩,⟨Z1023,(R (R (R Z5767 u63 63) u109 109) u127 127),Z1023,Z1023⟩,⟨Z1885,Z6644,Z1885,Z1885⟩,⟨(R u121 Z2964 121),(R Z7751 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z366 71),Z5258,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1204 u20 20),Z5860,(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R (R (R (R Z2159 u10 10) u46 46) u58 58) u170 170),Z6865,(R (R (R (R Z2159 u10 10) u46 46) u58 58) u170 170),(R (R (R (R Z2159 u10 10) u46 46) u58 58) u170 170)⟩,Z3384⟩,⟨⟨Z592,Z5418,Z592,Z592⟩,⟨Z1389,Z6188,Z1389,Z1389⟩,⟨(R (R Z2451 u109 109) u127 127),Z7261,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,Z3996⟩,⟨⟨(R u65 Z845 65),(R (R Z5576 u63 63) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z6424,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u116 (R u84 Z2710 84) 116),(R Z7547 u104 104),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,(R Z4623 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4711 u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z903 84),(R (R Z5628 u109 109) u117 117),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u65 Z1704 65),(R Z6496 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2831,(R Z7613 u104 104),Z2831,Z2831⟩⟩,⟨⟨Z289,(R (R Z4903 u63 63) u127 127),Z289,Z289⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R (R Z5795 u63 63) u107 107) u109 109) u127 127),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z6757,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),Z7781,(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u74 Z478 74),(R (R Z5297 u63 63) u127 127),(R u74 Z478 74),(R u74 Z478 74)⟩,⟨(R u57 Z1242 57),Z5978,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2246,(R Z6992 u28 28),Z2246,Z2246⟩,Z3491⟩,⟨⟨(R (R (R (R Z677 u10 10) u30 30) u46 46) u142 142),Z5471,(R (R (R (R Z677 u10 10) u30 30) u46 46) u142 142),(R (R (R (R Z677 u10 10) u30 30) u46 46) u142 142)⟩,⟨(R u84 Z1438 84),Z6268,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u57 Z2515 57),(R (R Z7357 u28 28) u104 104),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z4245⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4790 u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z944 84),(R (R Z5716 u63 63) u127 127),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R Z1760 u100 100),(R (R Z6550 u28 28) u104 104),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),(R Z7689 u28 28),(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z318 71),Z5018,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1129,(R (R (R Z5816 u63 63) u107 107) u127 127),Z1129,Z1129⟩,⟨(R u7 Z1992 7),Z6811,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),Z7827,(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨Z496,(R Z5336 u117 117),Z496,Z496⟩,⟨(R (R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58) u154 154),(R Z6012 u104 104),(R (R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u36 Z2262 36),Z7031,(R u36 Z2262 36),(R u36 Z2262 36)⟩,Z3610⟩,⟨⟨(R u71 Z745 71),(R (R Z5498 u63 63) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1496 u94 94),(R (R Z6330 u80 80) u104 104),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u116 Z2602 116),(R (R Z7452 u28 28) u80 80),(R u116 Z2602 116),(R u116 Z2602 116)⟩,(R (R Z4368 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4856,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z5748 u117 117),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u36 Z1820 36),Z6602,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u121 Z2952 121),(R Z7737 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z335 7),Z5215,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1169 71),(R (R Z5846 u63 63) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2044,Z6848,Z2044,Z2044⟩,Z3351⟩,⟨⟨Z553,(R Z5395 u109 109),Z553,Z553⟩,⟨Z1368,(R Z6064 u28 28),Z1368,Z1368⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z7227,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3824⟩,⟨⟨Z782,Z5549,Z782,Z782⟩,⟨Z1591,(R Z6382 u104 104),Z1591,Z1591⟩,⟨(R u116 Z2646 116),(R Z7522 u28 28),(R u116 Z2646 116),(R u116 Z2646 116)⟩,(R Z4539 u117 117)⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R Z4879 u109 109) u117 117),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1046,(R Z5775 u117 117),Z1046,Z1046⟩,⟨Z1895,Z6664,Z1895,Z1895⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7756 u28 28),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u1 Z401 1),Z5270,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1212,(R Z5864 u117 117),Z1212,Z1212⟩,⟨(R u74 Z2166 74),Z6878,(R u74 Z2166 74),(R u74 Z2166 74)⟩,Z3390⟩,⟨⟨Z615,Z5428,Z615,Z615⟩,⟨Z1393,Z6200,Z1393,Z1393⟩,⟨Z2459,(R Z7267 u104 104),Z2459,Z2459⟩,Z4022⟩,⟨⟨(R u65 Z854 65),(R Z5581 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1654 u94 94),Z6436,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2735,(R Z7558 u104 104),Z2735,Z2735⟩,(R (R (R Z4647 u63 63) u109 109) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4729 u63 63) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z908,Z5636,Z908,Z908⟩,⟨(R u36 Z1723 36),Z6508,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R Z2850 u63 63),Z7639,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z294,(R (R Z4951 u63 63) u127 127),Z294,Z294⟩,⟨Z1103,(R Z5800 u107 107),Z1103,Z1103⟩,⟨Z1969,Z6770,Z1969,Z1969⟩,⟨(R u116 Z3106 116),(R Z7790 u104 104),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u74 Z482 74),(R (R Z5306 u63 63) u127 127),(R u74 Z482 74),(R u74 Z482 74)⟩,⟨(R u121 Z1265 121),Z5986,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u36 Z2250 36),(R (R Z6996 u28 28) u104 104),(R u36 Z2250 36),(R u36 Z2250 36)⟩,Z3503⟩,⟨⟨Z705,(R Z5475 u107 107),Z705,Z705⟩,⟨Z1447,Z6284,Z1447,Z1447⟩,⟨(R u121 Z2542 121),Z7367,(R u121 Z2542 121),(R u121 Z2542 121)⟩,(R (R Z4252 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4812 u63 63) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z952 84),(R (R (R Z5724 u63 63) u107 107) u127 127),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1764 u100 100),(R Z6558 u28 28),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u116 Z2917 116),(R Z7696 u28 28),(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨(R u71 Z322 71),Z5040,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1139 7),(R (R (R Z5827 u63 63) u109 109) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1997 7),Z6831,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3304 126),Z7841,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z515,(R (R Z5372 u63 63) u127 127),Z515,Z515⟩,⟨(R u74 Z1322 74),Z6020,(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨Z2287,Z7179,Z2287,Z2287⟩,Z3645⟩,⟨⟨(R u71 Z751 71),(R Z5504 u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1554,Z6350,Z1554,Z1554⟩,⟨Z2626,(R Z7458 u80 80),Z2626,Z2626⟩,(R Z4405 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4861,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1010 84),(R (R Z5752 u63 63) u127 127),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u36 Z1827 36),Z6614,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u121 Z2956 121),(R Z7742 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z5221 u63 63) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1175 71),(R (R Z5851 u63 63) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2086 57),Z6852,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3357⟩,⟨⟨(R u74 Z574 74),(R (R Z5402 u63 63) u127 127),(R u74 Z574 74),(R u74 Z574 74)⟩,⟨Z1378,(R Z6082 u104 104),Z1378,Z1378⟩,⟨Z2406,(R Z7249 u28 28),Z2406,Z2406⟩,Z3868⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5558 u63 63) u107 107) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1603 u127 127),Z6404,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2665,(R Z7527 u28 28),Z2665,Z2665⟩,(R Z4559 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4886,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1054,(R Z5779 u117 117),Z1054,Z1054⟩,⟨(R Z1920 u117 117),(R Z6680 u104 104),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z3022 57),(R Z7763 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z5275,(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨(R u84 Z1219 84),(R (R (R Z5870 u63 63) u117 117) u127 127),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2194,Z6908,Z2194,Z2194⟩,Z3428⟩,⟨⟨Z623,(R (R Z5442 u63 63) u127 127),Z623,Z623⟩,⟨(R u84 Z1425 84),(R Z6214 u104 104),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),Z7275,(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,(R (R Z4048 u63 63) u127 127)⟩,⟨⟨Z881,(R (R Z5585 u63 63) u127 127),Z881,Z881⟩,⟨Z1659,Z6452,Z1659,Z1659⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z7588 u28 28),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,(R (R Z4669 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4689 u63 63) u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z888 u20 20),(R (R Z5607 u63 63) u127 127),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u65 Z1692 65),Z6472,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2816 126),(R Z7593 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z247,(R (R Z4893 u63 63) u127 127),Z247,Z247⟩,⟨(R Z1074 u117 117),(R Z5784 u117 117),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1925,Z6724,Z1925,Z1925⟩,⟨(R u121 Z3048 121),(R Z7771 u104 104),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5284 u63 63) u107 107) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1224,Z5962,Z1224,Z1224⟩,⟨(R Z2210 u171 171),(R Z6934 u80 80),(R Z2210 u171 171),(R Z2210 u171 171)⟩,Z3449⟩,⟨⟨(R Z649 u109 109),(R (R Z5463 u63 63) u127 127),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨Z1430,Z6240,Z1430,Z1430⟩,⟨(R (R (R Z2502 u80 80) u104 104) u110 110),Z7287,(R (R (R Z2502 u80 80) u104 104) u110 110),(R (R (R Z2502 u80 80) u104 104) u110 110)⟩,(R (R Z4119 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4749,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z932,(R (R Z5646 u63 63) u127 127),Z932,Z932⟩,⟨Z1744,Z6532,Z1744,Z1744⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z7651 u28 28),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4971 u109 109),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1118,(R (R (R Z5806 u63 63) u107 107) u127 127),Z1118,Z1118⟩,⟨(R (R Z1976 u104 104) u110 110),(R (R Z6788 u80 80) u104 104),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨Z3120,Z7800,Z3120,Z3120⟩⟩,⟨⟨(R u74 Z487 74),(R (R Z5312 u63 63) u127 127),(R u74 Z487 74),(R u74 Z487 74)⟩,⟨(R u121 Z1276 121),Z5996,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2255,Z7002,Z2255,Z2255⟩,Z3521⟩,⟨⟨(R u7 Z716 7),Z5491,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z6308 u80 80),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R Z7444 u28 28) u80 80),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178)⟩,(R (R Z4311 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4828,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z999 84),(R (R Z5737 u63 63) u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1791,Z6574,Z1791,Z1791⟩,⟨(R u57 Z2945 57),(R Z7713 u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z5053 u63 63) u117 117) u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1148 7),(R (R Z5833 u109 109) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2022 71),(R Z6840 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3319⟩,⟨⟨Z540,(R (R Z5381 u63 63) u127 127),Z540,Z540⟩,⟨Z1353,(R Z6044 u80 80),Z1353,Z1353⟩,⟨(R (R Z2293 u100 100) u107 107),(R Z7195 u80 80),(R (R Z2293 u100 100) u107 107),(R (R Z2293 u100 100) u107 107)⟩,Z3689⟩,⟨⟨Z771,(R Z5517 u117 117),Z771,Z771⟩,⟨(R Z1577 u63 63),(R Z6364 u28 28),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2633,(R Z7471 u80 80),Z2633,Z2633⟩,Z4426⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4867 u63 63) u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z5759 u107 107),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R (R (R u36 Z1839 36) u52 52) u164 164),(R Z6634 u104 104),(R (R (R u36 Z1839 36) u52 52) u164 164),(R (R (R u36 Z1839 36) u52 52) u164 164)⟩,⟨(R u121 Z2961 121),(R Z7748 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z344 7),Z5236,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1198,(R Z5857 u117 117),Z1198,Z1198⟩,⟨(R (R Z2131 u107 107) u109 109),Z6859,(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,Z3378⟩,⟨⟨Z582,Z5415,Z582,Z582⟩,⟨Z1386,(R Z6176 u80 80),Z1386,Z1386⟩,⟨(R (R (R Z2448 u107 107) u109 109) u127 127),(R Z7256 u28 28),(R (R (R Z2448 u107 107) u109 109) u127 127),(R (R (R Z2448 u107 107) u109 109) u127 127)⟩,(R (R Z3971 u63 63) u127 127)⟩,⟨⟨(R u1 Z830 1),Z5570,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z6418,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u116 (R u84 Z2701 84) 116),Z7539,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,(R Z4614 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4695 u117 117),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z897,(R (R Z5621 u107 107) u117 117),Z897,Z897⟩,⟨(R u65 Z1700 65),Z6484,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2826,Z7601,Z2826,Z2826⟩⟩,⟨⟨Z270,(R (R (R Z4900 u63 63) u117 117) u127 127),Z270,Z270⟩,⟨Z1079,(R (R Z5788 u63 63) u127 127),Z1079,Z1079⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),(R Z6754 u28 28),(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),(R Z7777 u104 104),(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u74 Z472 74),(R (R (R Z5291 u63 63) u109 109) u127 127),(R u74 Z472 74),(R u74 Z472 74)⟩,⟨Z1232,(R Z5972 u80 80),Z1232,Z1232⟩,⟨Z2243,Z6978,Z2243,Z2243⟩,Z3472⟩,⟨⟨Z654,Z5468,Z654,Z654⟩,⟨(R u84 Z1434 84),(R Z6256 u28 28),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2507,(R Z7353 u28 28),Z2507,Z2507⟩,(R Z4224 u109 109)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4777,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z941 u20 20),(R Z5713 u117 117),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1757,(R Z6542 u28 28),Z1757,Z1757⟩,⟨Z2888,Z7659,Z2888,Z2888⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4990 u63 63) u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1126 u94 94),(R (R (R (R Z5813 u63 63) u107 107) u117 117) u127 127),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1986 7),Z6802,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z3200 126),Z7814,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u74 Z491 74),(R (R Z5326 u63 63) u127 127),(R u74 Z491 74),(R u74 Z491 74)⟩,⟨Z1282,Z6006,Z1282,Z1282⟩,⟨(R u36 Z2259 36),Z7012,(R u36 Z2259 36),(R u36 Z2259 36)⟩,Z3548⟩,⟨⟨(R u7 Z723 7),(R Z5495 u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1487,(R Z6322 u80 80),Z1487,Z1487⟩,⟨(R u116 Z2589 116),(R (R (R Z7448 u28 28) u80 80) u104 104),(R u116 Z2589 116),(R u116 Z2589 116)⟩,(R Z4340 u109 109)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4849,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R (R Z5742 u63 63) u127 127),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z6584 u104 104),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u121 Z2949 121),(R Z7733 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z5207 u63 63) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1163 71),(R Z5839 u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u36 Z2036 36),(R Z6844 u28 28),(R u36 Z2036 36),(R u36 Z2036 36)⟩,Z3324⟩,⟨⟨(R Z545 u107 107),(R Z5390 u109 109),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1360,Z6056,Z1360,Z1360⟩,⟨Z2310,(R Z7217 u28 28),Z2310,Z2310⟩,Z3820⟩,⟨⟨Z777,Z5540,Z777,Z777⟩,⟨Z1582,Z6374,Z1582,Z1582⟩,⟨(R u116 Z2642 116),(R Z7491 u28 28),(R u116 Z2642 116),(R u116 Z2642 116)⟩,(R (R Z4467 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z4873 u107 107),(R u36 Z159 36),(R u36 Z159 36)⟩,⟨Z1032,(R Z5770 u117 117),Z1032,Z1032⟩,⟨Z1888,Z6652,Z1888,Z1888⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7753 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),Z5266,(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨(R Z1205 u20 20),(R (R Z5861 u63 63) u127 127),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R (R (R Z2161 u10 10) u46 46) u58 58) u170 170),Z6866,(R (R (R (R Z2161 u10 10) u46 46) u58 58) u170 170),(R (R (R (R Z2161 u10 10) u46 46) u58 58) u170 170)⟩,Z3385⟩,⟨⟨(R Z597 u80 80),(R Z5423 u109 109),(R Z597 u80 80),(R Z597 u80 80)⟩,⟨Z1390,Z6192,Z1390,Z1390⟩,⟨(R (R Z2452 u107 107) u127 127),Z7262,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,(R Z4014 u107 107)⟩,⟨⟨(R u65 Z847 65),(R Z5577 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1637,Z6428,Z1637,Z1637⟩,⟨(R u116 (R Z2713 u100 100) 116),Z7548,(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩,(R (R Z4633 u109 109) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4716 u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z904 84),(R Z5629 u109 109),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1706,Z6500,Z1706,Z1706⟩,⟨Z2832,Z7614,Z2832,Z2832⟩⟩,⟨⟨Z291,Z4935,Z291,Z291⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z5796 u107 107),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z1956,(R Z6759 u104 104),Z1956,Z1956⟩,⟨(R u116 Z3102 116),Z7783,(R u116 Z3102 116),(R u116 Z3102 116)⟩⟩,⟨⟨(R u74 Z479 74),Z5301,(R u74 Z479 74),(R u74 Z479 74)⟩,⟨(R u57 Z1244 57),Z5980,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u36 Z2247 36),(R Z6993 u28 28),(R u36 Z2247 36),(R u36 Z2247 36)⟩,Z3498⟩,⟨⟨(R (R (R (R Z678 u10 10) u30 30) u46 46) u142 142),(R (R Z5472 u63 63) u127 127),(R (R (R (R Z678 u10 10) u30 30) u46 46) u142 142),(R (R (R (R Z678 u10 10) u30 30) u46 46) u142 142)⟩,⟨Z1439,Z6272,Z1439,Z1439⟩,⟨(R u57 Z2518 57),(R Z7358 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z4248⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4797,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z945 84),(R (R Z5717 u107 107) u109 109),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1761 u100 100),(R (R Z6552 u28 28) u104 104),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u116 Z2905 116),(R Z7690 u28 28),(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z5020 u63 63) u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1132 7),(R (R Z5819 u109 109) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1993 7),(R Z6813 u104 104),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3301 126),(R Z7833 u104 104),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z499,(R (R Z5351 u63 63) u127 127),Z499,Z499⟩,⟨(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),Z6014,(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154)⟩,⟨Z2280,(R Z7173 u80 80),Z2280,Z2280⟩,Z3611⟩,⟨⟨(R u71 Z746 71),(R Z5499 u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1497 u94 94),(R (R Z6332 u80 80) u104 104),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2611,(R Z7453 u80 80),Z2611,Z2611⟩,Z4380⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4857,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1007 84),(R (R (R Z5749 u63 63) u117 117) u127 127),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u36 Z1822 36),Z6604,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u121 Z2953 121),(R Z7738 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z5218 u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1171 71),(R Z5848 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u36 Z2047 36),Z6849,(R u36 Z2047 36),(R u36 Z2047 36)⟩,Z3352⟩,⟨⟨Z555,(R (R (R Z5396 u63 63) u109 109) u127 127),Z555,Z555⟩,⟨Z1372,Z6068,Z1372,Z1372⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z7228 u28 28),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3825⟩,⟨⟨Z783,(R (R Z5550 u63 63) u127 127),Z783,Z783⟩,⟨Z1600,(R Z6384 u104 104),Z1600,Z1600⟩,⟨(R u116 Z2647 116),(R Z7523 u28 28),(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z4542⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4881 u109 109),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1047,Z5776,Z1047,Z1047⟩,⟨Z1897,Z6672,Z1897,Z1897⟩,⟨Z3018,(R (R Z7759 u28 28) u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z402 1),Z5271,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u84 Z1213 84),(R (R (R Z5865 u63 63) u117 117) u127 127),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u74 Z2171 74),Z6903,(R u74 Z2171 74),(R u74 Z2171 74)⟩,Z3422⟩,⟨⟨Z618,Z5429,Z618,Z618⟩,⟨Z1421,Z6204,Z1421,Z1421⟩,⟨Z2461,Z7268,Z2461,Z2461⟩,Z4030⟩,⟨⟨(R u65 Z856 65),(R Z5582 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1655 u80 80) u94 94),Z6440,(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨Z2738,Z7561,Z2738,Z2738⟩,(R (R (R Z4648 u63 63) u109 109) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4731 u63 63) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z909,(R (R Z5637 u63 63) u127 127),Z909,Z909⟩,⟨(R u36 Z1724 36),Z6512,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R Z2851 u63 63),(R Z7645 u28 28),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z295,(R Z4958 u109 109),Z295,Z295⟩,⟨Z1105,(R (R (R Z5801 u63 63) u107 107) u127 127),Z1105,Z1105⟩,⟨(R (R Z1971 u104 104) u110 110),Z6772,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u116 Z3114 116),Z7791,(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨(R u74 Z483 74),(R Z5308 u117 117),(R u74 Z483 74),(R u74 Z483 74)⟩,⟨(R u121 Z1268 121),Z5988,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u36 Z2251 36),(R Z6997 u28 28),(R u36 Z2251 36),(R u36 Z2251 36)⟩,Z3505⟩,⟨⟨(R u7 Z707 7),(R Z5478 u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1459,Z6292,Z1459,Z1459⟩,⟨(R u121 Z2547 121),Z7392,(R u121 Z2547 121),(R u121 Z2547 121)⟩,(R Z4283 u109 109)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4813,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z958,(R Z5730 u109 109),Z958,Z958⟩,⟨Z1765,(R Z6560 u28 28),Z1765,Z1765⟩,⟨(R Z2928 u104 104),Z7697,(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z5041 u63 63) u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1141 7),(R (R Z5828 u109 109) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2016 71),Z6832,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3305 126),(R Z7843 u104 104),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z518,(R Z5373 u107 107),Z518,Z518⟩,⟨(R u74 Z1328 74),Z6026,(R u74 Z1328 74),(R u74 Z1328 74)⟩,⟨(R (R Z2289 u100 100) u107 107),Z7185,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,Z3651⟩,⟨⟨(R Z754 u80 80),(R (R (R Z5505 u63 63) u117 117) u127 127),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1555,Z6352,Z1555,Z1555⟩,⟨Z2629,(R Z7461 u80 80),Z2629,Z2629⟩,(R Z4408 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4862,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z5754 u107 107),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u36 Z1829 36),Z6620,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u121 Z2957 121),(R (R Z7743 u28 28) u104 104),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z340 7),Z5222,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1177,(R (R Z5852 u63 63) u127 127),Z1177,Z1177⟩,⟨(R u57 Z2089 57),Z6853,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3372⟩,⟨⟨(R u74 Z575 74),(R (R Z5407 u63 63) u127 127),(R u74 Z575 74),(R u74 Z575 74)⟩,⟨Z1379,(R Z6084 u104 104),Z1379,Z1379⟩,⟨Z2408,(R Z7250 u28 28),Z2408,Z2408⟩,Z3895⟩,⟨⟨(R u1 Z823 1),(R Z5559 u109 109),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1604 u127 127),Z6408,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u116 Z2694 116),(R Z7530 u28 28),(R u116 Z2694 116),(R u116 Z2694 116)⟩,(R (R Z4590 u107 107) u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4887,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1060,Z5780,Z1060,Z1060⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z6688 u104 104),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u57 Z3032 57),(R Z7765 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R (R Z5276 u63 63) u127 127),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨(R u84 Z1220 84),(R (R (R Z5871 u63 63) u117 117) u127 127),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2196,Z6909,Z2196,Z2196⟩,Z3441⟩,⟨⟨Z625,Z5454,Z625,Z625⟩,⟨Z1426,(R Z6216 u104 104),Z1426,Z1426⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),(R Z7278 u104 104),(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,Z4055⟩,⟨⟨Z882,(R (R Z5586 u63 63) u127 127),Z882,Z882⟩,⟨(R u1 Z1663 1),(R Z6456 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2809 126),(R Z7589 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R (R Z4671 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4691 u63 63) u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z891 84),Z5611,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u65 Z1694 65),(R Z6474 u104 104),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2818 126),(R Z7594 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z267,(R Z4894 u117 117),Z267,Z267⟩,⟨(R Z1075 u117 117),(R (R (R Z5785 u63 63) u117 117) u127 127),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1928,Z6727,Z1928,Z1928⟩,⟨(R u121 Z3059 121),Z7772,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z5285 u109 109),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1225 84),Z5964,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R Z2212 u171 171),Z6955,(R Z2212 u171 171),(R Z2212 u171 171)⟩,Z3469⟩,⟨⟨(R Z650 u109 109),(R Z5464 u107 107),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R u84 Z1431 84),Z6244,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R Z2503 u80 80) u110 110),(R Z7298 u80 80),(R (R Z2503 u80 80) u110 110),(R (R Z2503 u80 80) u110 110)⟩,Z4196⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4750 u63 63) u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z935,(R (R (R Z5649 u63 63) u117 117) u127 127),Z935,Z935⟩,⟨Z1746,(R Z6534 u28 28),Z1746,Z1746⟩,⟨(R Z2876 u127 127),Z7652,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4978 u63 63) u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1121,(R (R Z5807 u107 107) u117 117),Z1121,Z1121⟩,⟨Z1977,(R Z6789 u80 80),Z1977,Z1977⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7804,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u74 Z488 74),Z5320,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u121 Z1277 121),Z5998,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u36 Z2256 36),Z7003,(R u36 Z2256 36),(R u36 Z2256 36)⟩,Z3545⟩,⟨⟨(R u7 Z719 7),Z5492,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R Z6310 u28 28) u80 80),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R Z7445 u28 28) u80 80),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178)⟩,Z4316⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R Z4834 u117 117),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z5739 u117 117),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R (R Z1813 u100 100) u107 107),Z6576,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u57 Z2946 57),Z7714,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z329 71),Z5054,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1149 7),(R (R (R (R Z5834 u63 63) u109 109) u117 117) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2023 71),(R Z6841 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3320⟩,⟨⟨(R Z541 u107 107),(R (R Z5386 u107 107) u117 117),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨Z1355,Z6048,Z1355,Z1355⟩,⟨(R Z2294 u100 100),Z7203,(R Z2294 u100 100),(R Z2294 u100 100)⟩,Z3696⟩,⟨⟨Z774,(R (R Z5520 u63 63) u127 127),Z774,Z774⟩,⟨(R Z1578 u63 63),Z6368,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R (R Z2634 u52 52) u179 179),(R (R Z7479 u80 80) u104 104),(R (R Z2634 u52 52) u179 179),(R (R Z2634 u52 52) u179 179)⟩,(R Z4437 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4868 u107 107) u109 109),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R (R (R Z5760 u63 63) u107 107) u127 127),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1871,(R Z6636 u104 104),Z1871,Z1871⟩,⟨(R u121 Z2962 121),(R (R Z7749 u28 28) u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z361 71),Z5241,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1202,(R Z5858 u117 117),Z1202,Z1202⟩,⟨Z2136,Z6860,Z2136,Z2136⟩,Z3380⟩,⟨⟨(R u74 Z587 74),(R (R Z5416 u63 63) u127 127),(R u74 Z587 74),(R u74 Z587 74)⟩,⟨Z1387,Z6180,Z1387,Z1387⟩,⟨(R (R Z2449 u107 107) u109 109),Z7257,(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,Z3975⟩,⟨⟨(R u65 Z840 65),(R (R Z5571 u63 63) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z6420,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u116 (R u84 Z2705 84) 116),(R Z7541 u104 104),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,(R (R (R Z4618 u63 63) u107 107) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4707 u63 63) u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z899,(R (R (R Z5624 u63 63) u107 107) u127 127),Z899,Z899⟩,⟨(R u65 Z1701 65),Z6492,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2828,(R Z7607 u104 104),Z2828,Z2828⟩⟩,⟨⟨Z271,Z4901,Z271,Z271⟩,⟨Z1082,(R (R (R Z5792 u107 107) u109 109) u117 117),Z1082,Z1082⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z6755,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),Z7778,(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u74 Z473 74),(R Z5294 u117 117),(R u74 Z473 74),(R u74 Z473 74)⟩,⟨Z1235,Z5974,Z1235,Z1235⟩,⟨(R u36 Z2244 36),Z6979,(R u36 Z2244 36),(R u36 Z2244 36)⟩,Z3488⟩,⟨⟨(R (R (R (R Z675 u10 10) u30 30) u46 46) u142 142),(R Z5469 u117 117),(R (R (R (R Z675 u10 10) u30 30) u46 46) u142 142),(R (R (R (R Z675 u10 10) u30 30) u46 46) u142 142)⟩,⟨(R u84 Z1435 84),Z6260,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u57 Z2509 57),(R Z7354 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,(R Z4239 u117 117)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4782,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z942 u20 20),Z5714,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1758,(R Z6544 u28 28),Z1758,Z1758⟩,⟨(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),Z7672,(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u7 Z315 7),Z5010,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1127 u94 94),(R Z5814 u107 107),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1987 7),(R Z6808 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z3201 126),(R Z7823 u104 104),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u74 Z492 74),Z5327,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨Z1288,Z6008,Z1288,Z1288⟩,⟨(R u36 Z2260 36),Z7018,(R u36 Z2260 36),(R u36 Z2260 36)⟩,Z3550⟩,⟨⟨(R u7 Z725 7),Z5496,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1490,(R Z6324 u80 80),Z1490,Z1490⟩,⟨(R u116 Z2598 116),(R (R Z7449 u28 28) u80 80),(R u116 Z2598 116),(R u116 Z2598 116)⟩,(R Z4356 u117 117)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4852,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1004 84),Z5745,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z1817 u107 107),Z6592,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u121 Z2950 121),(R Z7734 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z333 71),Z5209,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1165 71),Z5840,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u36 Z2041 36),(R Z6845 u28 28),(R u36 Z2041 36),(R u36 Z2041 36)⟩,Z3326⟩,⟨⟨Z546,(R Z5391 u109 109),Z546,Z546⟩,⟨(R (R Z1364 u28 28) u155 155),Z6060,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨Z2313,(R Z7222 u104 104),Z2313,Z2313⟩,Z3821⟩,⟨⟨Z779,(R Z5542 u107 107),Z779,Z779⟩,⟨Z1584,Z6376,Z1584,Z1584⟩,⟨(R u116 Z2644 116),Z7508,(R u116 Z2644 116),(R u116 Z2644 116)⟩,(R (R Z4468 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4874 u107 107),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1038,Z5772,Z1038,Z1038⟩,⟨Z1893,(R Z6654 u104 104),Z1893,Z1893⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7754 u28 28) u104 104),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z387,(R (R Z5267 u63 63) u127 127),Z387,Z387⟩,⟨(R Z1207 u20 20),(R (R Z5862 u63 63) u127 127),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R (R (R Z2162 u10 10) u46 46) u58 58) u170 170),(R Z6874 u104 104),(R (R (R (R Z2162 u10 10) u46 46) u58 58) u170 170),(R (R (R (R Z2162 u10 10) u46 46) u58 58) u170 170)⟩,Z3386⟩,⟨⟨Z599,Z5424,Z599,Z599⟩,⟨Z1391,(R Z6194 u28 28),Z1391,Z1391⟩,⟨(R (R (R Z2453 u107 107) u109 109) u127 127),Z7265,(R (R (R Z2453 u107 107) u109 109) u127 127),(R (R (R Z2453 u107 107) u109 109) u127 127)⟩,(R Z4019 u109 109)⟩,⟨⟨(R u65 Z849 65),Z5578,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1641,(R Z6430 u104 104),Z1641,Z1641⟩,⟨Z2731,Z7549,Z2731,Z2731⟩,(R (R Z4636 u109 109) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4726 u63 63) u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z905 84),(R (R (R Z5631 u63 63) u109 109) u127 127),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1712,Z6502,Z1712,Z1712⟩,⟨Z2837,(R Z7623 u104 104),Z2837,Z2837⟩⟩,⟨⟨Z292,Z4946,Z292,Z292⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R Z5798 u107 107) u117 117),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z1957,Z6760,Z1957,Z1957⟩,⟨Z3103,(R Z7787 u104 104),Z3103,Z3103⟩⟩,⟨⟨(R u74 Z480 74),(R (R Z5302 u63 63) u127 127),(R u74 Z480 74),(R u74 Z480 74)⟩,⟨(R u57 Z1245 57),Z5982,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2248,(R Z6994 u28 28),Z2248,Z2248⟩,Z3500⟩,⟨⟨(R u74 Z683 74),(R (R Z5473 u107 107) u109 109),(R u74 Z683 74),(R u74 Z683 74)⟩,⟨(R u84 Z1440 84),(R Z6276 u104 104),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u121 Z2535 121),(R Z7359 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,(R (R Z4249 u63 63) u127 127)⟩⟩,⟨⟨⟨Z35,(R (R Z4798 u63 63) u127 127),Z35,Z35⟩,⟨(R u84 Z947 84),(R Z5718 u107 107),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1762 u100 100),(R Z6554 u28 28),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u116 Z2909 116),(R (R Z7692 u28 28) u104 104),(R u116 Z2909 116),(R u116 Z2909 116)⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z5035 u63 63) u109 109) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1135 7),(R Z5821 u109 109),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1995 7),Z6814,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3302 126),(R Z7834 u104 104),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z503,Z5370,Z503,Z503⟩,⟨(R (R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58) u154 154),Z6016,(R (R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2281,Z7176,Z2281,Z2281⟩,Z3613⟩,⟨⟨(R u71 Z748 71),Z5500,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1498 u94 94),(R Z6340 u80 80),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2613,(R (R Z7456 u80 80) u104 104),Z2613,Z2613⟩,(R Z4391 u109 109)⟩⟩,⟨⟨⟨Z88,(R (R Z4858 u63 63) u127 127),Z88,Z88⟩,⟨(R u84 Z1008 84),Z5750,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u36 Z1823 36),(R Z6610 u104 104),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u121 Z2954 121),(R Z7740 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z337 7),Z5219,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1172 71),(R (R (R Z5849 u63 63) u117 117) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2054,Z6850,Z2054,Z2054⟩,Z3353⟩,⟨⟨Z564,(R Z5399 u117 117),Z564,Z564⟩,⟨Z1373,Z6076,Z1373,Z1373⟩,⟨Z2401,Z7244,Z2401,Z2401⟩,Z3854⟩,⟨⟨Z811,(R Z5552 u107 107),Z811,Z811⟩,⟨(R Z1601 u127 127),Z6392,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u116 Z2649 116),(R Z7524 u28 28),(R u116 Z2649 116),(R u116 Z2649 116)⟩,(R (R Z4551 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4882 u63 63) u109 109) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1049,Z5777,Z1049,Z1049⟩,⟨Z1898,(R Z6674 u104 104),Z1898,Z1898⟩,⟨(R u57 Z3020 57),(R (R Z7760 u28 28) u104 104),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R Z5273 u117 117),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨(R u84 Z1215 84),(R (R Z5867 u63 63) u127 127),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u74 Z2177 74),Z6905,(R u74 Z2177 74),(R u74 Z2177 74)⟩,Z3425⟩,⟨⟨Z620,(R (R Z5430 u63 63) u127 127),Z620,Z620⟩,⟨(R u84 Z1422 84),Z6208,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2463,(R Z7273 u104 104),Z2463,Z2463⟩,Z4042⟩,⟨⟨Z859,(R (R (R Z5583 u63 63) u117 117) u127 127),Z859,Z859⟩,⟨(R (R Z1656 u80 80) u94 94),Z6446,(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z7568 u28 28),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,Z4654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4732 u63 63) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z910,Z5641,Z910,Z910⟩,⟨(R u36 Z1726 36),(R Z6514 u104 104),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R (R Z2872 u117 117) u127 127),(R (R Z7647 u28 28) u104 104),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨Z296,(R Z4962 u117 117),Z296,Z296⟩,⟨Z1108,(R (R Z5803 u107 107) u117 117),Z1108,Z1108⟩,⟨(R (R Z1972 u104 104) u110 110),(R (R Z6783 u28 28) u80 80),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u116 Z3115 116),Z7793,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R u74 Z484 74),(R (R (R Z5309 u63 63) u117 117) u127 127),(R u74 Z484 74),(R u74 Z484 74)⟩,⟨(R u121 Z1270 121),(R Z5990 u28 28),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2252,(R Z6998 u28 28),Z2252,Z2252⟩,Z3506⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5480 u63 63) u107 107) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1461,(R Z6296 u80 80),Z1461,Z1461⟩,⟨(R u121 Z2548 121),(R (R Z7413 u28 28) u80 80),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z4291⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4816,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z969,(R (R (R Z5731 u63 63) u109 109) u127 127),Z969,Z969⟩,⟨(R u36 Z1768 36),(R Z6566 u28 28),(R u36 Z1768 36),(R u36 Z1768 36)⟩,⟨(R u57 Z2939 57),Z7701,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z5046 u63 63) u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1143 7),(R Z5829 u109 109),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2018 71),(R Z6834 u104 104),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3306 126),(R Z7845 u104 104),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z519,Z5375,Z519,Z519⟩,⟨(R Z1336 u94 94),Z6028,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R (R Z2290 u100 100) u107 107),(R (R Z7192 u28 28) u80 80),(R (R Z2290 u100 100) u107 107),(R (R Z2290 u100 100) u107 107)⟩,Z3661⟩,⟨⟨Z761,(R (R Z5507 u63 63) u127 127),Z761,Z761⟩,⟨Z1558,Z6356,Z1558,Z1558⟩,⟨Z2630,(R (R Z7463 u80 80) u104 104),Z2630,Z2630⟩,Z4416⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4863,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z5756 u107 107),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u36 Z1831 36),Z6628,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u121 Z2958 121),(R Z7744 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z5227 u109 109),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1182,(R Z5853 u117 117),Z1182,Z1182⟩,⟨(R u57 Z2095 57),Z6855,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3373⟩,⟨⟨(R u74 Z576 74),(R (R Z5411 u63 63) u127 127),(R u74 Z576 74),(R u74 Z576 74)⟩,⟨Z1381,Z6092,Z1381,Z1381⟩,⟨Z2414,(R (R Z7252 u28 28) u104 104),Z2414,Z2414⟩,Z3923⟩,⟨⟨(R u1 Z825 1),(R (R Z5562 u109 109) u117 117),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1605 u127 127),(R Z6410 u28 28),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u116 (R u84 Z2696 84) 116),Z7531,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,(R (R Z4591 u107 107) u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4888 u63 63) u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1070,Z5781,Z1070,Z1070⟩,⟨(R (R Z1922 u109 109) u117 117),Z6700,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u57 Z3033 57),(R Z7767 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z5277 u107 107) u109 109),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1221 84),(R (R Z5872 u63 63) u127 127),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2198,Z6911,Z2198,Z2198⟩,Z3443⟩,⟨⟨Z628,(R Z5455 u107 107),Z628,Z628⟩,⟨Z1427,Z6224,Z1427,Z1427⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),(R Z7283 u104 104),(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩,Z4064⟩,⟨⟨Z883,Z5598,Z883,Z883⟩,⟨(R u1 Z1666 1),Z6460,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2812 126),(R Z7590 u28 28),(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R (R Z4672 u63 63) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32976 ok32976)
