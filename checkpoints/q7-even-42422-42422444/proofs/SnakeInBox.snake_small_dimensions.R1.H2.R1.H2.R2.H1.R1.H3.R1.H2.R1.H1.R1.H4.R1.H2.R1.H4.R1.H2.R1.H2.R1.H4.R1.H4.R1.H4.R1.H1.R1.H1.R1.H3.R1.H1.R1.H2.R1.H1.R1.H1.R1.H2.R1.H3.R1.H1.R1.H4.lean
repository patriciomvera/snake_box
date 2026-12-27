import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s29352 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 6862999526919656341528) (lf 155653) (lf 155653)) (node (lf 127005875298467) (lf 1053942375476953142) (lf 127005875298467) (lf 127005875298467)) (node (lf 42336231399437) (lf 1103500665089097736) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056419) (lf 7010456384819777716246) (lf 2056419) (lf 2056419))) (node (node (lf 42334217707533) (lf 9150404801462079504412) (lf 42334217707533) (lf 42334217707533)) (node (lf 11216124835161333678096) (lf 8634058113476532584506) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1098997070629994644) (lf 1130525562596212762) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3293449) (lf 909828290939273254) (lf 3293449) (lf 3293449))) (node (node (lf 117108525703317) (lf 1116987273641525292) (lf 117108525703317) (lf 117108525703317)) (node (lf 16711622839) (lf 1080990361923141704) (lf 16711622839) (lf 16711622839)) (node (lf 2105569) (lf 1130525565817438282) (lf 2105569) (lf 2105569)) (lf 3285391)) (node (node (lf 15944730714125) (lf 1053941275965325364) (lf 15944730714125) (lf 15944730714125)) (node (lf 15235375299) (lf 126459138850916) (lf 15235375299) (lf 15235375299)) (node (lf 16175177963) (lf 8191237149027105013768) (lf 16175177963) (lf 16175177963)) (lf 116557292929096))) (node (node (node (lf 1335431) (lf 7822257240352062128152) (lf 1335431) (lf 1335431)) (node (lf 1450121) (lf 123157516910646) (lf 1450121) (lf 1450121)) (node (lf 1695823) (lf 138001058463756) (lf 1695823) (lf 1695823)) (node (lf 974903) (lf 7305766419586253045782) (lf 974903) (lf 974903))) (node (node (lf 385035) (lf 8634031075386093895708) (lf 385035) (lf 385035)) (node (lf 12550840499) (lf 8043735284817523802176) (lf 12550840499) (lf 12550840499)) (node (lf 123709622493337) (lf 1103490771497566246) (lf 123709622493337) (lf 123709622493337)) (node (lf 3162391) (lf 999900284157935664) (lf 3162391) (lf 3162391))) (node (node (lf 10256632912558071889926) (lf 126455380754476) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 4161232922) (lf 8634085144969901506636) (lf 4161232922) (lf 4161232922)) (node (lf 15772442787) (lf 828743704423596040) (lf 15772442787) (lf 15772442787)) (lf 819740903148535836)) (node (node (lf 12953297049) (lf 8855392017465150701620) (lf 12953297049) (lf 12953297049)) (node (lf 125908377247941) (lf 8634103167064992415834) (lf 125908377247941) (lf 125908377247941)) (node (lf 7449960551) (lf 7969660049559096819724) (lf 7449960551) (lf 7449960551)) (lf 981901273039798283))) (node (node (node (lf 9463472261) (lf 8634031073187070640152) (lf 9463472261) (lf 9463472261)) (node (lf 1417261) (lf 8855464076158700388406) (lf 1417261) (lf 1417261)) (node (lf 16040845519) (lf 1103489670777962516) (lf 16040845519) (lf 16040845519)) (node (lf 2056411) (lf 7305703371390492999706) (lf 2056411) (lf 2056411))) (node (node (lf 1812127763) (lf 9150593952646429409308) (lf 1812127763) (lf 1812127763)) (node (lf 101716973625493) (lf 9150566950839874437184) (lf 101716973625493) (lf 101716973625493)) (node (lf 122610245066955) (lf 1103512762401538096) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211559) (lf 999903583229689918) (lf 3211559) (lf 3211559))) (node (node (lf 119307280507029) (lf 9150638997438796218412) (lf 119307280507029) (lf 119307280507029)) (node (lf 106115691372719) (lf 136353669906516) (lf 106115691372719) (lf 106115691372719)) (node (lf 16040911075) (lf 6493947543058389352456) (lf 16040911075) (lf 16040911075)) (lf 1053936877918584843)) (node (node (lf 1859747) (lf 8634085131775761973300) (lf 1859747) (lf 1859747)) (node (lf 113263053914246) (lf 9150666047623862812768) (lf 113263053914246) (lf 113263053914246)) (node (lf 1974385) (lf 7305703363693911605260) (lf 1974385) (lf 1974385)) (lf 16644104312))) (node (node (node (lf 1122439) (lf 8486529178191163850776) (lf 1122439) (lf 1122439)) (node (lf 4228243495) (lf 8633995063081749282874) (lf 4228243495) (lf 4228243495)) (node (lf 14295916691) (lf 1103490770423824406) (lf 14295916691) (lf 14295916691)) (node (lf 17248952513) (lf 972878685588357156) (lf 17248952513) (lf 17248952513))) (node (node (lf 46731190542357) (lf 8264961094718503436332) (lf 46731190542357) (lf 46731190542357)) (node (lf 135802505322663) (lf 14630469704) (lf 135802505322663) (lf 135802505322663)) (node (lf 123160269373646) (lf 1103500668712976446) (lf 123160269373646) (lf 123160269373646)) (node (lf 3227975) (lf 7969876249829001691198) (lf 3227975) (lf 3227975))) (node (node (lf 1269787) (lf 8633913994989921583156) (lf 1269787) (lf 1269787)) (node (lf 12953526449) (lf 8855473099850629562452) (lf 12953526449) (lf 12953526449)) (node (lf 2040037) (lf 8781442887394336833544) (lf 2040037) (lf 2040037)) (lf 12214919222)) (node (node (lf 15369281669) (lf 8412553067204515938358) (lf 15369281669) (lf 15369281669)) (node (lf 113813212455107) (lf 1130488177992351752) (lf 113813212455107) (lf 113813212455107)) (node (lf 974947) (lf 8191264172823892541452) (lf 974947) (lf 974947)) (lf 1117018060974129252)))) (node (node (node (node (lf 155659) (lf 8633886957998994522136) (lf 155659) (lf 155659)) (node (lf 1368229) (lf 8265060179407863906358) (lf 1368229) (lf 1368229)) (node (lf 5167939596) (lf 1103512759717183496) (lf 5167939596) (lf 5167939596)) (node (lf 1859763) (lf 7969732112650693017622) (lf 1859763) (lf 1859763))) (node (node (lf 81000834017446539126980612) (lf 8855274910680699322396) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12953460909) (lf 8486529196882861523002) (lf 12953460909) (lf 12953460909)) (node (lf 53332287332377) (lf 1103489671851704356) (lf 53332287332377) (lf 53332287332377)) (node (lf 3244301) (lf 7231979452087373643814) (lf 3244301) (lf 3244301))) (node (node (lf 99516339626117) (lf 9150503889449974857772) (lf 99516339626117) (lf 99516339626117)) (node (lf 136902151184565) (lf 8043735291414593568844) (lf 136902151184565) (lf 136902151184565)) (node (lf 6778806339) (lf 1130534363252768862) (lf 6778806339) (lf 6778806339)) (lf 1105931)) (node (node (lf 1946320908) (lf 112162266251316) (lf 1946320908) (lf 1946320908)) (node (lf 55530505150531) (lf 128658296356966) (lf 55530505150531) (lf 55530505150531)) (node (lf 16175177957) (lf 7969903241739952013320) (lf 16175177957) (lf 16175177957)) (lf 128651921014856))) (node (node (node (lf 1597603) (lf 7822284261949826400280) (lf 1597603) (lf 1597603)) (node (lf 12550791341) (lf 131953610063926) (lf 12550791341) (lf 12550791341)) (node (lf 6375989319) (lf 1130514566540247052) (lf 6375989319) (lf 6375989319)) (node (lf 16577781943) (lf 7969876227838769135638) (lf 16577781943) (lf 16577781943))) (node (node (lf 647215) (lf 123155772080156) (lf 647215) (lf 647215)) (node (lf 12282388643) (lf 9150539929242110165056) (lf 12282388643) (lf 12282388643)) (node (lf 123159866671256) (lf 1130522264866586662) (lf 123159866671256) (lf 123159866671256)) (node (lf 3293463) (lf 7453340386469849055280) (lf 3293463) (lf 3293463))) (node (node (lf 819738705199775878) (lf 8265123224305089069100) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 12550824091) (lf 8855464088253328293964) (lf 12550824091) (lf 12550824091)) (node (lf 6778798116) (lf 7969660047360073564168) (lf 6778798116) (lf 6778798116)) (lf 954848891969896476)) (node (node (lf 12886179992) (lf 125356405981236) (lf 12886179992) (lf 12886179992)) (node (lf 1026937276964839618) (lf 8855473103149164445786) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 110620845065368920025317422) (lf 7305586270103599759372) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 1117009264881107028))) (node (node (node (lf 10000375941) (lf 123155503644696) (lf 10000375941) (lf 10000375941)) (node (lf 3020193804) (lf 9150666024534118629430) (lf 3020193804) (lf 3020193804)) (node (lf 16175079629) (lf 1130522263658627092) (lf 16175079629) (lf 16175079629)) (node (lf 2105581) (lf 909828290133966874) (lf 2105581) (lf 2105581))) (node (node (lf 14161191059) (lf 8634112140179386712092) (lf 14161191059) (lf 14161191059)) (node (lf 1098977826827436180) (lf 9150620994035402981440) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1126021967331868826) (lf 134703329247300) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3326247) (lf 972885284000301124) (lf 3326247) (lf 3326247))) (node (node (lf 101715094462601) (lf 7527091336166825705524) (lf 101715094462601) (lf 101715094462601)) (node (lf 105565935583406) (lf 8855419056655101018196) (lf 105565935583406) (lf 105565935583406)) (node (lf 16040911015) (lf 7305649318299359805448) (lf 16040911015) (lf 16040911015)) (lf 98965106786356)) (node (node (lf 55528894341157) (lf 8634103146174271488052) (lf 55528894341157) (lf 55528894341157)) (node (lf 1035941177349128326) (lf 8855491123045232099428) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 925744) (lf 909828289194442764) (lf 925744) (lf 925744)) (lf 1035947770123173978))) (node (node (node (lf 40133852209157) (lf 8633850931400998748188) (lf 40133852209157) (lf 40133852209157)) (node (lf 12819243183) (lf 8412670162993851039802) (lf 12819243183) (lf 12819243183)) (node (lf 1744981) (lf 1130525562327777302) (lf 1744981) (lf 1744981)) (node (lf 3195139) (lf 7305766427282834440228) (lf 3195139) (lf 3195139))) (node (node (lf 46732801187861) (lf 8633913990591875072044) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076653869361651925142) (lf 15704342600) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510329944) (lf 1103490773510832196) (lf 6510329944) (lf 6510329944)) (node (lf 3162443) (lf 8781541996272953114686) (lf 3162443) (lf 3162443))) (node (node (lf 85232590831888008332066826) (lf 7822284277342989189172) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1597507) (lf 9150666041026793046100) (lf 1597507) (lf 1597507)) (node (lf 61030076801099) (lf 909828288926007304) (lf 61030076801099) (lf 61030076801099)) (lf 864793387331960843)) (node (node (lf 125906229436549) (lf 864791188845625398) (lf 125906229436549) (lf 125906229436549)) (node (lf 129206375243971) (lf 1103478674856214536) (lf 129206375243971) (lf 129206375243971)) (node (lf 811059) (lf 7010438369321756573716) (lf 811059) (lf 811059)) (lf 1117021359509012586)))) (node (node (node (node (lf 548883) (lf 7084369463003828371480) (lf 548883) (lf 548883)) (node (lf 1515687) (lf 116560447045686) (lf 1515687) (lf 1515687)) (node (lf 130305886871749) (lf 1103464381473275916) (lf 130305886871749) (lf 130305886871749)) (node (lf 2007269) (lf 7305703369191469744150) (lf 2007269) (lf 2007269))) (node (node (lf 112711552835717) (lf 1026906483658915868) (lf 112711552835717) (lf 112711552835717)) (node (lf 1080969475564880044) (lf 8855491099955487916090) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 66526963769417) (lf 1130534359360454692) (lf 66526963769417) (lf 66526963769417)) (node (lf 3211535) (lf 7453376409769309945894) (lf 3211535) (lf 3211535))) (node (node (lf 6641530511650192507012) (lf 8412670155297269645356) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12953526425) (lf 119860458373196) (lf 12953526425) (lf 12953526425)) (node (lf 15504023779) (lf 7305541231908302716936) (lf 15504023779) (lf 15504023779)) (lf 954846692946640920)) (node (node (lf 10537312397) (lf 8855355988668131672116) (lf 10537312397) (lf 10537312397)) (node (lf 55531042054213) (lf 136355146301546) (lf 55531042054213) (lf 55531042054213)) (node (lf 15906676909) (lf 6051198665889813790732) (lf 15906676909) (lf 15906676909)) (lf 13690830859))) (node (node (node (lf 1409359877) (lf 9150449835259330035736) (lf 1409359877) (lf 1409359877)) (node (lf 12550791331) (lf 8486484158687564480566) (lf 12550791331) (lf 12550791331)) (node (lf 1695943) (lf 1130488178797658132) (lf 1695943) (lf 1695943)) (node (lf 991350) (lf 7969903249436533407766) (lf 991350) (lf 991350))) (node (node (lf 1695919) (lf 131951865233436) (lf 1695919) (lf 1695919)) (node (lf 1482805) (lf 128655746220096) (lf 1482805) (lf 1482805)) (node (lf 1117015867454554264) (lf 1130507971886301232) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3244315) (lf 7969876242132420296752) (lf 3244315) (lf 3244315))) (node (node (lf 100065692762246) (lf 8855419034664868462636) (lf 100065692762246) (lf 100065692762246)) (node (lf 4362592315) (lf 9150639015030982262860) (lf 4362592315) (lf 4362592315)) (node (lf 15906676933) (lf 828744803935240200) (lf 15906676933) (lf 15906676933)) (lf 1026906483658555403)) (node (node (lf 15033958552) (lf 136351522422836) (lf 15033958552) (lf 15033958552)) (node (lf 1026937276964839556) (lf 9150666044325327929434) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 131407411994831) (lf 7305604284502109274124) (lf 131407411994831) (lf 131407411994831)) (lf 15033491552))) (node (node (node (lf 13221666949) (lf 131951596797976) (lf 13221666949) (lf 13221666949)) (node (lf 97318390243469) (lf 8412580091001303466042) (lf 97318390243469) (lf 97318390243469)) (node (lf 16107962574) (lf 1130488178931875862) (lf 16107962574) (lf 16107962574)) (node (lf 7919747166) (lf 8191210137324945391642) (lf 7919747166) (lf 7919747166))) (node (node (lf 12013756563) (lf 7822230229749414133804) (lf 12013756563) (lf 12013756563)) (node (lf 34638307581975) (lf 1008918473160097864) (lf 34638307581975) (lf 34638307581975)) (node (lf 1826911) (lf 134704671424600) (lf 1826911) (lf 1826911)) (node (lf 3309873) (lf 972886383511928902) (lf 3309873) (lf 3309873))) (node (node (lf 12416393365) (lf 8264961099116549947444) (lf 12416393365) (lf 12416393365)) (node (lf 4362584112) (lf 8634085149367948017748) (lf 4362584112) (lf 4362584112)) (node (lf 16175128805) (lf 828753600028393480) (lf 16175128805) (lf 16175128805)) (lf 12080701492)) (node (node (lf 15369281699) (lf 8855491096656953032756) (lf 15369281699) (lf 15369281699)) (node (lf 48933166948361) (lf 9150666050922397696102) (lf 48933166948361) (lf 48933166948361)) (node (lf 17248952559) (lf 7453340366678639755276) (lf 17248952559) (lf 17248952559)) (lf 1026943867054456843))) (node (node (node (lf 9740205143286557491204) (lf 8486313007608072929308) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1958063) (lf 123157785346106) (lf 1958063) (lf 1958063)) (node (lf 48384216547348) (lf 1130500273828397082) (lf 48384216547348) (lf 48384216547348)) (node (lf 3260675) (lf 7453376408669798318116) (lf 3260675) (lf 3260675))) (node (node (lf 86321931657363) (lf 8855301941074556616748) (lf 86321931657363) (lf 86321931657363)) (node (lf 106115288719541) (lf 1053962166686400584) (lf 106115288719541) (lf 106115288719541)) (node (lf 15101321433) (lf 1103512763743715396) (lf 15101321433) (lf 15101321433)) (node (lf 3342667) (lf 8781650082664010203198) (lf 3342667) (lf 3342667))) (node (node (lf 120409073885339) (lf 8855301945472603127860) (lf 120409073885339) (lf 120409073885339)) (node (lf 13356277955) (lf 128657491050586) (lf 13356277955) (lf 13356277955)) (node (lf 7181451338) (lf 7231979435594699227144) (lf 7181451338) (lf 7181451338)) (lf 1053944576446644282)) (node (node (lf 10846928735012479320070) (lf 8043645207327418089526) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 129207314800843) (lf 1103486371437723656) (lf 129207314800843) (lf 129207314800843)) (node (lf 2056437) (lf 7231916391796985692180) (lf 2056437) (lf 2056437)) (lf 85772107743256)))) (node (node (node (node (lf 1204357) (lf 8486322012608304431128) (lf 1204357) (lf 1204357)) (node (lf 1515685) (lf 8634031089679745056822) (lf 1515685) (lf 1515685)) (node (lf 13758931085) (lf 1130494775330652172) (lf 13758931085) (lf 13758931085)) (node (lf 991351) (lf 891813891356016662) (lf 991351) (lf 991351))) (node (node (lf 112161729912964) (lf 9150503880653881835548) (lf 112161729912964) (lf 112161729912964)) (node (lf 3557187603) (lf 1116998268757803072) (lf 3557187603) (lf 3557187603)) (node (lf 12691792317210304249880) (lf 138001058676774) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3326223) (lf 8191327237512327004198) (lf 3326223) (lf 3326223))) (node (node (lf 7822230220957683957892) (lf 9150539918246993887276) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9150449853405433594008) (lf 131955086458956) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 15772475619) (lf 5534689829625983565832) (lf 15772475619) (lf 15772475619)) (lf 1116976279532273688)) (node (node (lf 6375596059) (lf 8265096207105371308084) (lf 6375596059) (lf 6375596059)) (node (lf 97926681115943859833552900) (lf 8634085152666482901082) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 62129856929895) (lf 7010429357724455305228) (lf 62129856929895) (lf 62129856929895)) (lf 1053954470104891403))) (node (node (node (lf 2483134469) (lf 1053925882802536472) (lf 2483134469) (lf 2483134469)) (node (lf 128654538801314) (lf 8855446061760190873654) (lf 128654538801314) (lf 128654538801314)) (node (lf 14966972619) (lf 1130500273425743892) (lf 14966972619) (lf 14966972619)) (node (lf 17249018041) (lf 7969732114849716273178) (lf 17249018041) (lf 17249018041))) (node (node (lf 3288473609) (lf 8634058096983858167836) (lf 3288473609) (lf 3288473609)) (node (lf 29140413874196) (lf 8412697187890150195264) (lf 29140413874196) (lf 29140413874196)) (node (lf 51683154083914) (lf 1130514568956166192) (lf 51683154083914) (lf 51683154083914)) (node (lf 3178789) (lf 8781650074967428808752) (lf 3178789) (lf 3178789))) (node (node (lf 48929945346057) (lf 8486529189186280128556) (lf 48929945346057) (lf 48929945346057)) (node (lf 4228341815) (lf 125358553464916) (lf 4228341815) (lf 4228341815)) (node (lf 61029808365607) (lf 7453160220494521352200) (lf 61029808365607) (lf 61029808365607)) (lf 1116978477548142603)) (node (node (lf 12013838499) (lf 8634058110177997701172) (lf 12013838499) (lf 12013838499)) (node (lf 12027628456416746422278) (lf 8634112177562782056544) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 8855513644349823500462) (lf 8781343810401557757964) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 15436144742))) (node (node (node (lf 73735) (lf 8634058094784834912280) (lf 73735) (lf 73735)) (node (lf 1433647) (lf 12482838586) (lf 1433647) (lf 1433647)) (node (lf 5704933443) (lf 134702523662358) (lf 5704933443) (lf 5704933443)) (node (lf 17249018097) (lf 7305658340891777351716) (lf 17249018097) (lf 17249018097))) (node (node (lf 29138736029715) (lf 9150395803058917769260) (lf 29138736029715) (lf 29138736029715)) (node (lf 135802505339063) (lf 14227767368) (lf 135802505339063) (lf 135802505339063)) (node (lf 12913153249393756454942) (lf 138004682702958) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3293509) (lf 999917876880851032) (lf 3293509) (lf 3293509))) (node (node (lf 12416393353) (lf 9150404814656219037748) (lf 12416393353) (lf 12416393353)) (node (lf 106115691389105) (lf 8634103163766457532500) (lf 106115691389105) (lf 106115691389105)) (node (lf 1974503) (lf 828759097586614280) (lf 1974503) (lf 1974503)) (lf 1053941275965161483)) (node (node (lf 11611185285) (lf 7527109351664846848054) (lf 11611185285) (lf 11611185285)) (node (lf 58829979639883) (lf 1103463281693196296) (lf 58829979639883) (lf 58829979639883)) (node (lf 2105585) (lf 7969876222341210996748) (lf 2105585) (lf 2105585)) (lf 1117015860944044043))) (node (node (node (lf 106507) (lf 7822239228152575868956) (lf 106507) (lf 106507)) (node (lf 62126769446957) (lf 131953878499386) (lf 62126769446957) (lf 62126769446957)) (node (lf 119311307415701) (lf 1130512368456482842) (lf 119311307415701) (lf 119311307415701)) (node (lf 3178761) (lf 7305703377987562766374) (lf 3178761) (lf 3178761))) (node (node (lf 117108525670547) (lf 1008900880974020652) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953526455) (lf 1080987063388209224) (lf 12953526455) (lf 12953526455)) (node (lf 17248821471) (lf 1103503967784779846) (lf 17248821471) (lf 17248821471)) (node (lf 3211615) (lf 8191327255104513048646) (lf 3211615) (lf 3211615))) (node (node (lf 119859250954395) (lf 981883680853655604) (lf 119859250954395) (lf 119859250954395)) (node (lf 13624729795) (lf 126458870415456) (lf 13624729795) (lf 13624729795)) (node (lf 16040943843) (lf 8191210127429340741640) (lf 16040943843) (lf 16040943843)) (lf 12886007872)) (node (node (lf 12282290339) (lf 9150449851752004452406) (lf 12282290339) (lf 12282290339)) (node (lf 1053962173398221003) (lf 1103490769484300296) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 2056439) (lf 1071957876316946452) (lf 2056439) (lf 2056439)) (lf 9150287705672744402968))))) (node (node (node (node (node (lf 286725) (lf 98966247473176) (lf 286725) (lf 286725)) (node (lf 8486322024707295297670) (lf 1116992771199664182) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5167988804) (lf 1130522262853320712) (lf 5167988804) (lf 5167988804)) (node (lf 2056403) (lf 7305604289999667413014) (lf 2056403) (lf 2056403))) (node (node (lf 42334217805837) (lf 7822257242551085383708) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879702701) (lf 8855419042361449857082) (lf 11879702701) (lf 11879702701)) (node (lf 1777753) (lf 1130534358689366042) (lf 1777753) (lf 1777753)) (node (lf 3326217) (lf 972878685722574886) (lf 3326217) (lf 3326217))) (node (node (lf 99516071190661) (lf 112161729380396) (lf 99516071190661) (lf 99516071190661)) (node (lf 136901614297241) (lf 1080992560946430024) (lf 136901614297241) (lf 136901614297241)) (node (lf 1859683) (lf 1130534361910591562) (lf 1859683) (lf 1859683)) (lf 3252619)) (node (node (lf 1946370068) (lf 1080962874132201524) (lf 1946370068) (lf 1946370068)) (node (lf 8338874188302428700867) (lf 128658162139236) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15906726117) (lf 7453376393276635529224) (lf 15906726117) (lf 15906726117)) (lf 1105992))) (node (node (node (lf 1597575) (lf 102264782405656) (lf 1597575) (lf 1597575)) (node (lf 1515657) (lf 125356540198966) (lf 1515657) (lf 1515657)) (node (lf 5302214727) (lf 1103486371706159116) (lf 5302214727) (lf 5302214727)) (node (lf 7986798647) (lf 7969849206241004863510) (lf 7986798647) (lf 7986798647))) (node (node (lf 385031) (lf 8855392004271011168284) (lf 385031) (lf 385031)) (node (lf 12148170915) (lf 8265096213702441074752) (lf 12148170915) (lf 12148170915)) (node (lf 136903762026649) (lf 1130512369261789222) (lf 136903762026649) (lf 136903762026649)) (node (lf 3211543) (lf 1071957878195994672) (lf 3211543) (lf 3211543))) (node (node (lf 10256632915856673923078) (lf 128654404042796) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 3959832602) (lf 9150593979034708475980) (lf 3959832602) (lf 3959832602)) (node (lf 8634112179769926238370) (lf 7010429355525432049672) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 837755296490422283)) (node (node (lf 15100780697) (lf 9150539922645040398388) (lf 15100780697) (lf 15100780697)) (node (lf 117111747289221) (lf 8855464095949909688410) (lf 117111747289221) (lf 117111747289221)) (node (lf 61030076833839) (lf 8191020978444014092300) (lf 61030076833839) (lf 61030076833839)) (lf 1026937272333533268))) (node (node (node (lf 10000343173) (lf 8855392002071987912728) (lf 10000343173) (lf 10000343173)) (node (lf 26941055082509) (lf 9150611981338590085174) (lf 26941055082509) (lf 26941055082509)) (node (lf 15101190349) (lf 1103490770289606676) (lf 15101190349) (lf 15101190349)) (node (lf 2056379) (lf 7969786158045244817434) (lf 2056379) (lf 2056379))) (node (node (lf 10134659219) (lf 8486529180390187106332) (lf 10134659219) (lf 10134659219)) (node (lf 1098979476296319140) (lf 9150593972437638709312) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 122610245001371) (lf 1130534360165761072) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227943) (lf 1071961177267748926) (lf 3227943) (lf 3227943))) (node (node (lf 10268893321) (lf 9150666019036560490540) (lf 10268893321) (lf 10268893321)) (node (lf 105015911309487) (lf 8412697198885266473044) (lf 105015911309487) (lf 105015911309487)) (node (lf 15504007367) (lf 828747002958528520) (lf 15504007367) (lf 15504007367)) (lf 1116987274648551468)) (node (node (lf 1351717) (lf 8855446060660679245876) (lf 1351717) (lf 1351717)) (node (lf 1035941177349128326) (lf 8634112179761805312100) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 925806) (lf 855785093665898508) (lf 925806) (lf 925806)) (lf 16643981323))) (node (node (node (lf 1237127) (lf 9150638986443679940632) (lf 1237127) (lf 1237127)) (node (lf 7449468967) (lf 9150503897146556252218) (lf 7449468967) (lf 7449468967)) (node (lf 14698569923) (lf 1130512368188047382) (lf 14698569923) (lf 14698569923)) (node (lf 17248821441) (lf 999900283352629284) (lf 17248821441) (lf 17248821441))) (node (node (lf 29138736029701) (lf 8633895976193365557292) (lf 29138736029701) (lf 29138736029701)) (node (lf 135802505322647) (lf 15033172040) (lf 135802505322647) (lf 135802505322647)) (node (lf 15034212558) (lf 1130522266477199422) (lf 15034212558) (lf 15034212558)) (node (lf 3260743) (lf 7453376422963449479230) (lf 3260743) (lf 3260743))) (node (node (lf 50029725442067) (lf 8855274923874838855732) (lf 50029725442067) (lf 50029725442067)) (node (lf 17248559289) (lf 9150621005030519259220) (lf 17248559289) (lf 17248559289)) (node (lf 2040049) (lf 855785093397463048) (lf 2040049) (lf 2040049)) (lf 981884780365135883)) (node (node (lf 99517413499013) (lf 8486340043499488362550) (lf 99517413499013) (lf 99517413499013)) (node (lf 120410416455883) (lf 1103472077786349576) (lf 120410416455883) (lf 120410416455883)) (node (lf 974931) (lf 8781559983183671934988) (lf 974931) (lf 974931)) (lf 1117018059967332363)))) (node (node (node (node (lf 286731) (lf 8855247886883911794712) (lf 286731) (lf 286731)) (node (lf 12416589991) (lf 8633995060882726027318) (lf 12416589991) (lf 12416589991)) (node (lf 13758980293) (lf 1130534357481406472) (lf 13758980293) (lf 13758980293)) (node (lf 1728691) (lf 828753600967917590) (lf 1728691) (lf 1728691))) (node (node (lf 81000834017453136196747268) (lf 9150422815860589019164) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 16174686381) (lf 8855464078357723643962) (lf 16174686381) (lf 16174686381)) (node (lf 66526426865737) (lf 1103490771363348516) (lf 66526426865737) (lf 66526426865737)) (node (lf 3260685) (lf 7969849215037097885734) (lf 3260685) (lf 3260685))) (node (node (lf 117108525670533) (lf 116559775957036) (lf 117108525670533) (lf 117108525670533)) (node (lf 12416622745) (lf 8486457149184428113996) (lf 12416622745) (lf 12416622745)) (node (lf 7181492323) (lf 5460866824533992112136) (lf 7181492323) (lf 7181492323)) (lf 702645113813434392)) (node (node (lf 10537361557) (lf 8412634130898297126964) (lf 10537361557) (lf 10537361557)) (node (lf 55531042021443) (lf 131956831289446) (lf 55531042021443) (lf 55531042021443)) (node (lf 16175177933) (lf 8191327221019652587528) (lf 16175177933) (lf 16175177933)) (lf 131950455947336))) (node (node (node (lf 873787397950718084) (lf 8043645190834743672856) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 15772016813) (lf 136351656640566) (lf 15772016813) (lf 15772016813)) (node (lf 7449731143) (lf 1103500665357533196) (lf 7449731143) (lf 7449731143)) (node (lf 136356019617974) (lf 7453376400973216923670) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 81605370723245044590002182) (lf 125354795368476) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12282388627) (lf 119859653066816) (lf 12282388627) (lf 12282388627)) (node (lf 1117015867454554264) (lf 1130525563401519142) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3326231) (lf 7969849220534656024624) (lf 3326231) (lf 3326231))) (node (node (lf 83573018345606) (lf 8412697176895033917484) (lf 83573018345606) (lf 83573018345606)) (node (lf 1126004372998078618) (lf 9150611993433217990732) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 55531914428452) (lf 8781316786604770230280) (lf 55531914428452) (lf 55531914428452)) (lf 954848888546885643)) (node (node (lf 15033663640) (lf 126455917625396) (lf 15033663640) (lf 15033663640)) (node (lf 954875284410613892) (lf 9150621008329054142554) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 132507192090855) (lf 7969669056758351577100) (lf 132507192090855) (lf 132507192090855)) (lf 1117009263874179083))) (node (node (node (lf 11074117765) (lf 125354526933016) (lf 11074117765) (lf 11074117765)) (node (lf 11879686309) (lf 864793387868880954) (lf 11879686309) (lf 11879686309)) (node (lf 15034073292) (lf 1103503964429336596) (lf 15034073292) (lf 15034073292)) (node (lf 2007277) (lf 972878684917268506) (lf 2007277) (lf 2007277))) (node (node (lf 10403111059) (lf 9150638988642703196188) (lf 10403111059) (lf 10403111059)) (node (lf 1098979476296204436) (lf 9150639008433912496192) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1126021967331803290) (lf 134703463465030) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3178801) (lf 999906881764573252) (lf 3178801) (lf 3178801))) (node (node (lf 119307280507017) (lf 7822239241346715402292) (lf 119307280507017) (lf 119307280507017)) (node (lf 105565935550638) (lf 9150566961834990714964) (lf 105565935550638) (lf 105565935550638)) (node (lf 16577781959) (lf 7453223270889304653832) (lf 16577781959) (lf 16577781959)) (lf 918833285130780683)) (node (node (lf 10773132750418740527108) (lf 8855464075059188760628) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 48933166964805) (lf 9150639028225121796196) (lf 48933166964805) (lf 48933166964805)) (node (lf 16175194349) (lf 972878683977744396) (lf 16175194349) (lf 16175194349)) (lf 1080983764853276683))) (node (node (node (lf 9739988966106397196292) (lf 9150359765465805717532) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 16040468655) (lf 8634031091878768312378) (lf 16040468655) (lf 16040468655)) (node (lf 48933972369429) (lf 1130534358420930582) (lf 48933972369429) (lf 48933972369429)) (node (lf 3219847) (lf 7969849213937586257956) (lf 3219847) (lf 3219847))) (node (node (lf 46732801122309) (lf 9150422824656682041388) (lf 46732801122309) (lf 46732801122309)) (node (lf 9076626847213796245654) (lf 16107044936) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510329944) (lf 1103500669115629636) (lf 6510329944) (lf 6510329944)) (node (lf 3195211) (lf 7969903271426765963326) (lf 3195211) (lf 3195211))) (node (node (lf 85232590957989897410068490) (lf 105565196386356) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4765294659) (lf 123159932829786) (lf 4765294659) (lf 4765294659)) (node (lf 60480320979018) (lf 972878683709308936) (lf 60480320979018) (lf 60480320979018)) (lf 918836583665713163)) (node (node (lf 8412526040113556504708) (lf 7527136373262611120182) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 129207314784459) (lf 1130500272620437512) (lf 129207314784459) (lf 129207314784459)) (node (lf 679987) (lf 7231799298206673846292) (lf 679987) (lf 679987)) (lf 1117021358502264843)))) (node (node (node (node (lf 548899) (lf 7822239225953552613400) (lf 548899) (lf 548899)) (node (lf 1368201) (lf 8043735279319965663286) (lf 1368201) (lf 1368201)) (node (lf 112713566560397) (lf 1130485979237498892) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007253) (lf 7969786155846221561878) (lf 2007253) (lf 2007253))) (node (node (lf 112711552966797) (lf 1116978477548503068) (lf 112711552966797) (lf 112711552966797)) (node (lf 1466419) (lf 9150639005135377612858) (lf 1466419) (lf 1466419)) (node (lf 53332287234073) (lf 1103478676869480486) (lf 53332287234073) (lf 53332287234073)) (node (lf 3244303) (lf 7969885243834116915238) (lf 3244303) (lf 3244303))) (node (node (lf 7822122132367603810436) (lf 8486457131592242069548) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16711688377) (lf 123158993305676) (lf 16711688377) (lf 16711688377)) (node (lf 15772459235) (lf 7453115184498247565320) (lf 15772459235) (lf 15772459235)) (lf 954846689523597323)) (node (node (lf 86321998758028) (lf 9150503893848021368884) (lf 86321998758028) (lf 86321998758028)) (node (lf 55531042086981) (lf 136355548954736) (lf 55531042086981) (lf 55531042086981)) (node (lf 15906480301) (lf 6124985642184786214924) (lf 15906480301) (lf 15906480301)) (lf 981896874993221643))) (node (node (node (lf 2483101701) (lf 10201137176) (lf 2483101701) (lf 2483101701)) (node (lf 15772115119) (lf 8634058111277509328950) (lf 15772115119) (lf 15772115119)) (node (lf 1827023) (lf 1103473178103300116) (lf 1827023) (lf 1827023)) (node (lf 8121139288) (lf 8191327228716233981974) (lf 8121139288) (lf 8121139288))) (node (node (lf 13825851526) (lf 136349911810076) (lf 13825851526) (lf 13825851526)) (node (lf 29140480991253) (lf 131954281152576) (lf 29140480991253) (lf 29140480991253)) (node (lf 1794139) (lf 1103489672657010736) (lf 1794139) (lf 1794139)) (node (lf 3277083) (lf 7969885249331675054128) (lf 3277083) (lf 3277083))) (node (node (lf 1253401) (lf 9150566939844758159404) (lf 1253401) (lf 1253401)) (node (lf 4362592311) (lf 9150666036628746534988) (lf 4362592311) (lf 4362592311)) (node (lf 15369543845) (lf 7010438362724686807048) (lf 15369543845) (lf 15369543845)) (lf 1053928083772227612)) (node (node (lf 1335331) (lf 8265123228703135580212) (lf 1335331) (lf 1335331)) (node (lf 1630279) (lf 8634103170363527299168) (lf 1630279) (lf 1630279)) (node (lf 131407411994799) (lf 7453178237092054122508) (lf 131407411994799) (lf 131407411994799)) (lf 15033171979))) (node (node (node (lf 13221798021) (lf 136349643374616) (lf 13221798021) (lf 13221798021)) (node (lf 130304007577741) (lf 8486367067296275890234) (lf 130304007577741) (lf 130304007577741)) (node (lf 16107962572) (lf 1130493676490096662) (lf 16107962572) (lf 16107962572)) (node (lf 7919747134) (lf 7969885237237047148570) (lf 7919747134) (lf 7919747134))) (node (node (lf 14161240211) (lf 8043591158634331406380) (lf 14161240211) (lf 14161240211)) (node (lf 65424633159703) (lf 1026932871938015304) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510338139) (lf 138003206307928) (lf 6510338139) (lf 6510338139)) (node (lf 3309887) (lf 999907981276201030) (lf 3309887) (lf 3309887))) (node (node (lf 14563877013) (lf 8412535051706494795828) (lf 14563877013) (lf 14563877013)) (node (lf 532542) (lf 8855446078252865290324) (lf 532542) (lf 532542)) (node (lf 16711999717) (lf 7305658325498614562824) (lf 16711999717) (lf 16711999717)) (lf 1026919680147488820)) (node (node (lf 125905692565667) (lf 9150639001836842729524) (lf 125905692565667) (lf 125905692565667)) (node (lf 1663051) (lf 9150666053121420951658) (lf 1663051) (lf 1663051)) (node (lf 16175194289) (lf 7969849200743446724620) (lf 16175194289) (lf 16175194289)) (lf 1080987063388209163))) (node (node (node (lf 9740205143287027277830) (lf 8633886960198017777692) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 12819226791) (lf 125356808634426) (lf 12819226791) (lf 12819226791)) (node (lf 46734747664404) (lf 138001058578458) (lf 46734747664404) (lf 46734747664404)) (node (lf 3285391) (lf 8191246171619522560036) (lf 3285391) (lf 3285391))) (node (node (lf 99516071190675) (lf 9150449846254446313516) (lf 99516071190675) (lf 99516071190675)) (node (lf 12416639157) (lf 1117012562409111624) (lf 12416639157) (lf 12416639157)) (node (lf 15101321433) (lf 1130534361507938372) (lf 15101321433) (lf 15101321433)) (node (lf 3178841) (lf 8191246189211708604484) (lf 3178841) (lf 3178841))) (node (node (lf 120409073868947) (lf 9150449850652492824628) (lf 120409073868947) (lf 120409073868947)) (node (lf 13624713411) (lf 131956025983066) (lf 13624713411) (lf 13624713411)) (node (lf 131407546245323) (lf 7305766411889671651336) (lf 131407546245323) (lf 131407546245323)) (lf 1053944574500093963)) (node (node (lf 10847144907794593103878) (lf 8412580088802280210486) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 129207314768067) (lf 1130507969201946632) (lf 129207314768067) (lf 129207314768067)) (node (lf 2007267) (lf 882806691967041556) (lf 2007267) (lf 2007267)) (lf 8043483061248158040088)))) (node (node (node (node (lf 1335429) (lf 8855256894083166552088) (lf 1335429) (lf 1335429)) (node (lf 1351817) (lf 8855392018564662329398) (lf 1351817) (lf 1351817)) (node (lf 15906480269) (lf 1103478675124649996) (lf 15906480269) (lf 15906480269)) (node (lf 8121147495) (lf 972878684648833046) (lf 8121147495) (lf 8121147495))) (node (node (lf 112161730035853) (lf 8043735265026314502172) (lf 112161730035853) (lf 112161730035853)) (node (lf 3959873587) (lf 8855355995265201438784) (lf 3959873587) (lf 3959873587)) (node (lf 12691900407449987481624) (lf 1130507971215212582) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 3178773) (lf 882806693846089776) (lf 3178773) (lf 3178773))) (node (node (lf 7822230220957885309060) (lf 119858310889516) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1531963) (lf 136353133035596) (lf 1531963) (lf 1531963)) (node (lf 15504007363) (lf 6051198663690790535176) (lf 15504007363) (lf 15504007363)) (lf 774704900767711243)) (node (node (lf 4228112407) (lf 8412670159695316156468) (lf 4228112407) (lf 4228112407)) (node (lf 117111747289283) (lf 8855446081551400173658) (lf 117111747289283) (lf 117111747289283)) (node (lf 7584211051) (lf 7231790286609372577804) (lf 7584211051) (lf 7584211051)) (lf 1080976068271767563))) (node (node (node (lf 4630618117) (lf 116558433779736) (lf 4630618117) (lf 4630618117)) (node (lf 128655344124076) (lf 9150593966940080570422) (lf 128655344124076) (lf 128655344124076)) (node (lf 16040714443) (lf 138001058529300) (lf 16040714443) (lf 16040714443)) (node (lf 16711884985) (lf 828753601236353050) (lf 16711884985) (lf 16711884985))) (node (node (lf 1204243) (lf 8855419025868775440412) (lf 1204243) (lf 1204243)) (node (lf 3557064724) (lf 8486484164185122619456) (lf 3557064724) (lf 3557064724)) (node (lf 51683154083866) (lf 1103500667773452336) (lf 51683154083866) (lf 51683154083866)) (node (lf 3195173) (lf 882809992917844030) (lf 3195173) (lf 3195173))) (node (node (lf 48929945329673) (lf 8634103141776224976940) (lf 48929945329673) (lf 48929945329673)) (node (lf 96111964126363120197550110) (lf 126458065109076) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 65428391780391) (lf 7969669054559328321544) (lf 65428391780391) (lf 65428391780391)) (lf 94567060275244)) (node (node (lf 15235063971) (lf 8855419039062914973748) (lf 15235063971) (lf 15235063971)) (node (lf 98531217785703672605851654) (lf 8855473106447699329120) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1080995317913600174) (lf 828753600296828940) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 15435874315))) (node (node (node (lf 188423) (lf 9150566928849641881624) (lf 188423) (lf 188423)) (node (lf 3288719399) (lf 1026922976333332538) (lf 3288719399) (lf 3288719399)) (node (lf 5704933395) (lf 138001058545686) (lf 5704933395) (lf 5704933395)) (node (lf 17249018081) (lf 7305703376888051138596) (lf 17249018081) (lf 17249018081))) (node (node (lf 29139004465171) (lf 7084369473998944649260) (lf 29139004465171) (lf 29139004465171)) (node (lf 105015642841255) (lf 981901273039798344) (lf 105015642841255) (lf 105015642841255)) (node (lf 123710025195727) (lf 1130511271360757822) (lf 123710025195727) (lf 123710025195727)) (node (lf 3342661) (lf 1071975470918910040) (lf 3342661) (lf 3342661))) (node (node (lf 14563877001) (lf 7822257255745224917044) (lf 14563877001) (lf 14563877001)) (node (lf 12953575609) (lf 8855464092651374805076) (lf 12953575609) (lf 12953575609)) (node (lf 2040039) (lf 7010555456314998652936) (lf 2040039) (lf 2040039)) (lf 1116991672695062580)) (node (node (lf 15369347237) (lf 7822257256844736544822) (lf 15369347237) (lf 15369347237)) (node (lf 99739700883462732043010058) (lf 1130484879457419272) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 17248952497) (lf 7453376395475658784780) (lf 17248952497) (lf 17248952497)) (lf 1053967664244621323))) (node (node (node (lf 221195) (lf 100066027552796) (lf 221195) (lf 221195)) (node (lf 62126769446929) (lf 136351925076026) (lf 62126769446929) (lf 62126769446929)) (node (lf 1098997070630109380) (lf 1103492969715548186) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3211529) (lf 855785095410728998) (lf 3211529) (lf 3211529))) (node (node (lf 117110136283283) (lf 1026915279751938092) (lf 117110136283283) (lf 117110136283283)) (node (lf 106115288719513) (lf 1117015860944044104) (lf 106115288719513) (lf 106115288719513)) (node (lf 17248821465) (lf 1130525565549002822) (lf 17248821465) (lf 17248821465)) (lf 3318163)) (node (node (lf 981886983818403986) (lf 1008905279020531764) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 14161600707) (lf 128657893703776) (lf 14161600707) (lf 14161600707)) (node (lf 16040943819) (lf 8781505937789120135176) (lf 16040943819) (lf 16040943819)) (lf 12885426187)) (node (node (lf 12282355879) (lf 12214403126) (lf 12282355879) (lf 12282355879)) (node (lf 1053962173263995074) (lf 1130512367248523272) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 2023651) (lf 7305766418486741418004) (lf 2023651) (lf 2023651)) (lf 94568200896536))))) (node (node (node (node (node (lf 548869) (lf 8043591147639215128600) (lf 548869) (lf 548869)) (node (lf 11879637157) (lf 112162400469046) (lf 11879637157) (lf 11879637157)) (node (lf 5167988748) (lf 1103503963624030216) (lf 5167988748) (lf 5167988748)) (node (lf 2056371) (lf 8191048005539336503318) (lf 2056371) (lf 2056371))) (node (node (lf 80999653353768227677749252) (lf 8412553052910864777244) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 132503030849709) (lf 8412724206189379584058) (lf 132503030849709) (lf 132503030849709)) (node (lf 53332287332425) (lf 1130494776941264932) (lf 53332287332425) (lf 53332287332425)) (node (lf 3178765) (lf 999900283486847014) (lf 3178765) (lf 3178765))) (node (node (lf 117108257235077) (lf 8412634126500250615852) (lf 117108257235077) (lf 117108257235077)) (node (lf 12953526453) (lf 1117021358502264904) (lf 12953526453) (lf 12953526453)) (node (lf 6913040483) (lf 1103503968992739416) (lf 6913040483) (lf 6913040483)) (lf 3187075)) (node (node (lf 1946370060) (lf 1116991671688036404) (lf 1946370060) (lf 1946370060)) (node (lf 1613893) (lf 131956697071716) (lf 1613893) (lf 1613893)) (node (lf 15906726093) (lf 7969885227341442498568) (lf 15906726093) (lf 15906726093)) (lf 123154362794056))) (node (node (node (lf 1335443) (lf 8633913979596758794264) (lf 1335443) (lf 1335443)) (node (lf 828759099600830600) (lf 126456051843126) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 6375989323) (lf 1130507969470382092) (lf 6375989323) (lf 6375989323)) (node (lf 16712130791) (lf 8191210135125922136086) (lf 16712130791) (lf 16712130791))) (node (node (lf 385055) (lf 9150539909450900865052) (lf 385055) (lf 385055)) (node (lf 12148170899) (lf 8412670166292385923136) (lf 12148170899) (lf 12148170899)) (node (lf 136904298930329) (lf 1130514568285077542) (lf 136904298930329) (lf 136904298930329)) (node (lf 3227927) (lf 7231979457584931782704) (lf 3227927) (lf 3227927))) (node (node (lf 10256632915856606773254) (lf 131952938975276) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12819325107) (lf 8486529206778466173004) (lf 12819325107) (lf 12819325107)) (node (lf 1876069) (lf 7231790284410349322248) (lf 1876069) (lf 1876069)) (lf 864776894657298443)) (node (node (lf 15101075613) (lf 119858847760436) (lf 15101075613) (lf 15101075613)) (node (lf 125907840311429) (lf 9150612001129799385178) (lf 125907840311429) (lf 125907840311429)) (node (lf 7449960527) (lf 8781316788803793485836) (lf 7449960527) (lf 7449960527)) (lf 1026937269984591883))) (node (node (node (lf 11074084997) (lf 9150539907251877609496) (lf 11074084997) (lf 11074084997)) (node (lf 3221594148) (lf 9150620988537844842550) (lf 3221594148) (lf 3221594148)) (node (lf 16174932173) (lf 1130512368053829652) (lf 16174932173) (lf 16174932173)) (node (lf 2105595) (lf 882806692369694746) (lf 2105595) (lf 2105595))) (node (node (lf 10403094675) (lf 8634103132980131954716) (lf 10403094675) (lf 10403094675)) (node (lf 1098979476296319124) (lf 8855464081656258527296) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 120410684874907) (lf 134702926594110) (lf 120410684874907) (lf 120410684874907)) (node (lf 3260711) (lf 891820490707484740) (lf 3260711) (lf 3260711))) (node (node (lf 12416393367) (lf 7084369478396991160372) (lf 12416393367) (lf 12416393367)) (node (lf 864796144299327662) (lf 8486484175180238897236) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 16577847527) (lf 7305604282303086018568) (lf 16577847527) (lf 16577847527)) (lf 1116987273641295883)) (node (node (lf 29140078338083) (lf 9150593965840568942644) (lf 29140078338083) (lf 29140078338083)) (node (lf 126457193447558) (lf 8855473108646722584676) (lf 126457193447558) (lf 126457193447558)) (node (lf 7584202800) (lf 882806691430170636) (lf 7584202800) (lf 7584202800)) (lf 1008926169741606923))) (node (node (node (lf 1368199) (lf 9150666008041444212760) (lf 1368199) (lf 1368199)) (node (lf 7449600047) (lf 116560715481146) (lf 7449600047) (lf 7449600047)) (node (lf 14698569875) (lf 1130514567211335702) (lf 14698569875) (lf 14698569875)) (node (lf 1157561459784024256) (lf 1071957877390688292) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 46732801155093) (lf 8855256905078282829868) (lf 46732801155093) (lf 46732801155093)) (node (lf 7010591510958326464662) (lf 15301640264) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14967062734) (lf 1130525565012131902) (lf 14967062734) (lf 14967062734)) (node (lf 3293511) (lf 7969885257028256448574) (lf 3293511) (lf 3293511))) (node (node (lf 50031738724379) (lf 9150422829054728552500) (lf 50031738724379) (lf 50031738724379)) (node (lf 17248559281) (lf 8855491114249139077204) (lf 17248559281) (lf 17248559281)) (node (lf 136355549855972) (lf 882806691161735176) (lf 136355549855972) (lf 136355549855972)) (lf 1053942377423388726)) (node (node (lf 125906229502117) (lf 8633913996089433210934) (lf 125906229502117) (lf 125906229502117)) (node (lf 129206509478091) (lf 1103473177297993736) (lf 129206509478091) (lf 129206509478091)) (node (lf 974899) (lf 8191327223218675843084) (lf 974899) (lf 974899)) (lf 1053968765702455398)))) (node (node (node (node (lf 548875) (lf 9150395792063801491480) (lf 548875) (lf 548875)) (node (lf 1450151) (lf 8855355989767643299894) (lf 1450151) (lf 1450151)) (node (lf 15906480331) (lf 1103463281961631756) (lf 15906480331) (lf 15906480331)) (node (lf 9224480056518695862450) (lf 7305658333195195957270) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 95118293049477) (lf 8633941003393546321948) (lf 95118293049477) (lf 95118293049477)) (node (lf 132504104607917) (lf 9150611983537613340730) (lf 132504104607917) (lf 132504104607917)) (node (lf 48933972287513) (lf 1130514568150859812) (lf 48933972287513) (lf 48933972287513)) (node (lf 3293453) (lf 7305793449980110340134) (lf 3293453) (lf 3293453))) (node (node (lf 117110136348821) (lf 8043735273822407524396) (lf 117110136348821) (lf 117110136348821)) (node (lf 16711622837) (lf 8634031101774372962380) (lf 16711622837) (lf 16711622837)) (node (lf 7181459523) (lf 5682227753418909384712) (lf 7181459523) (lf 7181459523)) (lf 702645106632753163)) (node (node (lf 10537361549) (lf 8486421107193269551156) (lf 10537361549) (lf 10537361549)) (node (lf 46734412161093) (lf 136354877866086) (lf 46734412161093) (lf 46734412161093)) (node (lf 16175177901) (lf 5534689831825006821388) (lf 16175177901) (lf 16175177901)) (lf 136348502523976))) (node (node (node (lf 1089541) (lf 8412580072309605793816) (lf 1089541) (lf 1089541)) (node (lf 12550774947) (lf 8265123229802647207990) (lf 12550774947) (lf 12550774947)) (node (lf 7449862223) (lf 1130525561656688652) (lf 7449862223) (lf 7449862223)) (node (lf 2039929) (lf 7969885235038023893014) (lf 2039929) (lf 2039929))) (node (node (lf 1433735) (lf 126454307012636) (lf 1433735) (lf 1433735)) (node (lf 12550824099) (lf 125357211287616) (lf 12550824099) (lf 12550824099)) (node (lf 136354006204568) (lf 1130534359494672422) (lf 136354006204568) (lf 136354006204568)) (node (lf 3162395) (lf 8191210149419573297200) (lf 3162395) (lf 3162395))) (node (node (lf 819738705199775878) (lf 8486484153190006341676) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1564735) (lf 8634112166567665778764) (lf 1564735) (lf 1564735)) (node (lf 6778552356) (lf 5682272789415183171592) (lf 6778552356) (lf 6778552356)) (lf 10470088732)) (node (node (lf 123158188490904) (lf 128654940913716) (lf 123158188490904) (lf 123158188490904)) (node (lf 1026932878448541828) (lf 8855491117547673960538) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 132507192090831) (lf 828747003226963980) (lf 132507192090831) (lf 132507192090831)) (lf 14630838362))) (node (node (node (lf 13221601413) (lf 126454038577176) (lf 13221601413) (lf 13221601413)) (node (lf 11879686285) (lf 105565599039546) (lf 11879686285) (lf 11879686285)) (node (lf 16107815116) (lf 1103512760522489876) (lf 16107815116) (lf 16107815116)) (node (lf 140754267570412) (lf 999900282681540634) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 12013723795) (lf 9150666010240467468316) (lf 12013723795) (lf 12013723795)) (node (lf 1499191) (lf 9150666030031676768320) (lf 1499191) (lf 1499191)) (node (lf 1126020317460381850) (lf 134703731900490) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3211569) (lf 1071964475802632260) (lf 3211569) (lf 3211569))) (node (node (lf 119309428007063) (lf 100067638165556) (lf 119309428007063) (lf 119309428007063)) (node (lf 105015844192430) (lf 8412724220483030745172) (lf 105015844192430) (lf 105015844192430)) (node (lf 15503777959) (lf 8781388844198808289288) (lf 15503777959) (lf 15503777959)) (lf 954862086109429812)) (node (node (lf 10773348923200854310916) (lf 9150611980239078457396) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 40136939708425) (lf 9150666049822886068324) (lf 40136939708425) (lf 40136939708425)) (node (lf 17248952559) (lf 999900281742016524) (lf 17248952559) (lf 17248952559)) (lf 1117012562409111559))) (node (node (node (lf 79791760533807327459983364) (lf 8043591149838238384156) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1433767) (lf 8855392020763685584954) (lf 1433767) (lf 1433767)) (node (lf 48933972254741) (lf 1130493676758532122) (lf 48933972254741) (lf 48933972254741)) (node (lf 3227907) (lf 8191210142822503530532) (lf 3227907) (lf 3227907))) (node (node (lf 83418980732527781374738436) (lf 105564659515436) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9076653869361651826838) (lf 16643981384) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 794718) (lf 1103503967650562116) (lf 794718) (lf 794718)) (node (lf 3260747) (lf 8191327250706466537534) (lf 3260747) (lf 3260747))) (node (node (lf 102814874558611) (lf 8043645206227906461748) (lf 102814874558611) (lf 102814874558611)) (node (lf 5033730115) (lf 125358956118106) (lf 5033730115) (lf 5033730115)) (node (lf 7382851682) (lf 999900281473581064) (lf 7382851682) (lf 7382851682)) (lf 12482723851)) (node (node (lf 1368103) (lf 7822284278442500816950) (lf 1368103) (lf 1368103)) (node (lf 120410416439491) (lf 134702523547656) (lf 120410416439491) (lf 120410416439491)) (node (lf 64877763379250) (lf 828753600833699860) (lf 64877763379250) (lf 64877763379250)) (lf 1117024657037197323)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8043600154838469885976) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1450149) (lf 8265096208204882935862) (lf 1450149) (lf 1450149)) (node (lf 130305886871693) (lf 1130488178260787212) (lf 130305886871693) (lf 130305886871693)) (node (lf 2007221) (lf 855785094336987158) (lf 2007221) (lf 2007221))) (node (node (lf 94568470126724) (lf 8412634117704157593628) (lf 94568470126724) (lf 94568470126724)) (node (lf 3691421747) (lf 9150666026733141884986) (lf 3691421747) (lf 3691421747)) (node (lf 66526963769369) (lf 1130500274633703462) (lf 66526963769369) (lf 66526963769369)) (node (lf 3260687) (lf 8191246172719034187814) (lf 3260687) (lf 3260687))) (node (node (lf 7822230220957885309074) (lf 8634031084182186917932) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 136902151184537) (lf 125358016593996) (lf 136902151184537) (lf 136902151184537)) (node (lf 15369789635) (lf 7969624018563054534664) (lf 15369789635) (lf 15369789635)) (lf 10201653272)) (node (node (lf 2080595991) (lf 116560312827956) (lf 2080595991) (lf 2080595991)) (node (lf 55531042021381) (lf 8412724223781565628506) (lf 55531042021381) (lf 55531042021381)) (node (lf 8855504637150434525356) (lf 6493920523659648335884) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 1008918473160097803))) (node (node (node (lf 4630585349) (lf 1026904284635660312) (lf 4630585349) (lf 4630585349)) (node (lf 15772115107) (lf 8855419040162426601526) (lf 15772115107) (lf 15772115107)) (node (lf 1958095) (lf 1130494775867523092) (lf 1958095) (lf 1958095)) (node (lf 991320) (lf 8781623039076013375510) (lf 991320) (lf 991320))) (node (node (lf 1140957193) (lf 8265123215508996046876) (lf 1140957193) (lf 1140957193)) (node (lf 3557179428) (lf 136352327729216) (lf 3557179428) (lf 3557179428)) (node (lf 52232909840411) (lf 1103490772168654896) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293467) (lf 7969903263730184568880) (lf 3293467) (lf 3293467))) (node (node (lf 13745439023113) (lf 8634085127377715462188) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362592303) (lf 119860995244116) (lf 4362592303) (lf 4362592303)) (node (lf 9003074083391570215076) (lf 7231799291609604079624) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 1053928081825431563)) (node (node (lf 2617548835) (lf 8412697181293080428596) (lf 2617548835) (lf 2617548835)) (node (lf 56629748359235) (lf 8855464099248444571744) (lf 56629748359235) (lf 56629748359235)) (node (lf 1080995317913796814) (lf 7969687071156861091852) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 15301927012))) (node (node (node (lf 7231862348606289805445) (lf 8412697165899917639704) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 130303739076749) (lf 8633941019886220738618) (lf 130303739076749) (lf 130303739076749)) (node (lf 1728595) (lf 1130494776001740822) (lf 1728595) (lf 1728595)) (node (lf 7919616062) (lf 8781623041275036631066) (lf 7919616062) (lf 7919616062))) (node (node (lf 7748434236364146507923) (lf 8412526040109193527340) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015777091751) (lf 1035940071326974024) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510338127) (lf 138003608961118) (lf 6510338127) (lf 6510338127)) (node (lf 3350935) (lf 1071965575314260038) (lf 3350935) (lf 3350935))) (node (node (lf 119307280490633) (lf 8633895980591412068404) (lf 119307280490633) (lf 119307280490633)) (node (lf 4362584112) (lf 9150593983432754987092) (lf 4362584112) (lf 4362584112)) (node (lf 1892581) (lf 7453232278088559411208) (lf 1892581) (lf 1892581)) (lf 1026919677798285323)) (node (node (lf 125906229436579) (lf 9150666023434607001652) (lf 125906229436579) (lf 125906229436579)) (node (lf 50032947060803) (lf 1103458883646619656) (lf 50032947060803) (lf 50032947060803)) (node (lf 1974509) (lf 8191210129628363997196) (lf 1974509) (lf 1974509)) (lf 1117015860944044039))) (node (node (node (lf 10268778629) (lf 8855247889082935050268) (lf 10268778629) (lf 10268778629)) (node (lf 16040583343) (lf 126456320278586) (lf 16040583343) (lf 16040583343)) (node (lf 48384216432660) (lf 1130507970409906202) (lf 48384216432660) (lf 48384216432660)) (node (lf 3293443) (lf 8191327236412815376420) (lf 3293443) (lf 3293443))) (node (node (lf 117108257235091) (lf 954857684640268332) (lf 117108257235091) (lf 117108257235091)) (node (lf 101717107974297) (lf 1035951066443415624) (lf 101717107974297) (lf 101717107974297)) (node (lf 17248821471) (lf 1130514570432561222) (lf 17248821471) (lf 17248821471)) (node (lf 3277145) (lf 8191327254005001420868) (lf 3277145) (lf 3277145))) (node (node (lf 102265051635858) (lf 954862082686779444) (lf 102265051635858) (lf 102265051635858)) (node (lf 14161584323) (lf 136354072559706) (lf 14161584323) (lf 14161584323)) (node (lf 16040960235) (lf 7453340364479616499720) (lf 16040960235) (lf 16040960235)) (lf 1116994970222805003)) (node (node (lf 10847144912193109417990) (lf 8486367065097252634678) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 981897982156300482) (lf 1103489669972656136) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 2007251) (lf 891813891221798932) (lf 2007251) (lf 2007251)) (lf 8486204919017992585240)))) (node (node (node (node (lf 1597573) (lf 9150404799263056248856) (lf 1597573) (lf 1597573)) (node (lf 12416589961) (lf 9150539923744552026166) (lf 12416589961) (lf 12416589961)) (node (lf 130305886822541) (lf 1130500272888872972) (lf 130305886822541) (lf 130305886822541)) (node (lf 8121147447) (lf 999900282413105174) (lf 8121147447) (lf 8121147447))) (node (node (lf 918828892453707908) (lf 8412670146501176623132) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 3959840803) (lf 9150503900445091135552) (lf 3959840803) (lf 3959840803)) (node (lf 12691900403601361141784) (lf 1103489671985922086) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3195157) (lf 891813893100847152) (lf 3195157) (lf 3195157))) (node (node (lf 84022336846697872777953286) (lf 123156845821996) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4161232946) (lf 8634058123372137234508) (lf 4161232946) (lf 4161232946)) (node (lf 15504007331) (lf 6124985639985762959368) (lf 15504007331) (lf 15504007331)) (lf 810733703893778460)) (node (node (lf 6375596055) (lf 8486457135990288580660) (lf 6375596055) (lf 6375596055)) (node (lf 125907840311491) (lf 9150593986731289870426) (lf 125907840311491) (lf 125907840311491)) (node (lf 7584211047) (lf 7305577262904345001996) (lf 7584211047) (lf 7584211047)) (lf 1117004865827602443))) (node (node (node (lf 2483200005) (lf 8043735262827291246616) (lf 2483200005) (lf 2483200005)) (node (lf 128655344107682) (lf 8486529194683838267446) (lf 128655344107682) (lf 128655344107682)) (node (lf 14966972615) (lf 1103486372243030036) (lf 14966972615) (lf 14966972615)) (node (lf 9445854497302812229816) (lf 7969741122048971030554) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1543675923) (lf 8412724189696705167388) (lf 1543675923) (lf 1543675923)) (node (lf 101716973740181) (lf 8634058116775067467840) (lf 101716973740181) (lf 101716973740181)) (node (lf 51683154018330) (lf 1130522265537675312) (lf 51683154018330) (lf 51683154018330)) (node (lf 3227941) (lf 891817192172601406) (lf 3227941) (lf 3227941))) (node (node (lf 10268893333) (lf 9150611975841031946284) (lf 10268893333) (lf 10268893333)) (node (lf 106115691405495) (lf 128657088397396) (lf 106115691405495) (lf 106115691405495)) (node (lf 61029808136231) (lf 8191029983444245594120) (lf 61029808136231) (lf 61029808136231)) (lf 918828887084204043)) (node (node (lf 1368227) (lf 9150566944242804670516) (lf 1368227) (lf 1368227)) (node (lf 12027736542807803314182) (lf 9150621011627589025888) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1080995317645164718) (lf 7305658327697637818380) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 15704580202))) (node (node (node (lf 319495) (lf 8634085116382599184408) (lf 319495) (lf 319495)) (node (lf 4228259887) (lf 1053944574500208698) (lf 4228259887) (lf 4228259887)) (node (lf 14698586323) (lf 1130507970141470742) (lf 14698586323) (lf 14698586323)) (node (lf 17249018049) (lf 882806693040783396) (lf 17249018049) (lf 17249018049))) (node (node (lf 46732801122323) (lf 100067101294636) (lf 46732801122323) (lf 46732801122323)) (node (lf 105015642841239) (lf 1053958868151468104) (lf 105015642841239) (lf 105015642841239)) (node (lf 123160269373646) (lf 1130512370872401982) (lf 123160269373646) (lf 123160269373646)) (node (lf 3162439) (lf 1071978769453793374) (lf 3162439) (lf 3162439))) (node (node (lf 14564139161) (lf 8043618184630142189620) (lf 14564139161) (lf 14564139161)) (node (lf 12953575601) (lf 9150611997831264501844) (lf 12953575601) (lf 12953575601)) (node (lf 16712081637) (lf 7453277314084833198088) (lf 16712081637) (lf 16712081637)) (lf 1116991671687872523)) (node (node (lf 12148056197) (lf 102266795671606) (lf 12148056197) (lf 12148056197)) (node (lf 99740291179273090748661770) (lf 1103464381204840456) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1974449) (lf 8191246158425383026700) (lf 1974449) (lf 1974449)) (lf 1080989263955099748))) (node (node (node (lf 614411) (lf 8412535038512355262492) (lf 614411) (lf 614411)) (node (lf 11215908654132681342992) (lf 8412697184591615311930) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1098997070630109332) (lf 1130514567479771162) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3227913) (lf 882806693175001126) (lf 3227913) (lf 3227913))) (node (node (lf 86321931657349) (lf 1053936877918814252) (lf 86321931657349) (lf 86321931657349)) (node (lf 136902151184567) (lf 1117018059967332424) (lf 136902151184567) (lf 136902151184567)) (node (lf 1843417) (lf 1130534361642156102) (lf 1843417) (lf 1843417)) (lf 3342687)) (node (node (lf 119859250946194) (lf 1026919677798449204) (lf 119859250946194) (lf 119859250946194)) (node (lf 15235342531) (lf 131956428636256) (lf 15235342531) (lf 15235342531)) (node (lf 15772442827) (lf 7305793433487435923464) (lf 15772442827) (lf 15772442827)) (lf 981890277923356683)) (node (node (lf 15503581351) (lf 981884780365283382) (lf 15503581351) (lf 15503581351)) (node (lf 1053962173398212802) (lf 1103492968507588616) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 2023635) (lf 7969849205141493235732) (lf 2023635) (lf 2023635)) (lf 8264916047727113371672))))) (node (node (node (node (node (lf 548871) (lf 8486313005409049673752) (lf 548871) (lf 548871)) (node (lf 12416508069) (lf 8043699250522946633782) (lf 12416508069) (lf 12416508069)) (node (lf 42336164282380) (lf 1130525561388253192) (lf 42336164282380) (lf 42336164282380)) (node (lf 1859795) (lf 7305649325995941199894) (lf 1859795) (lf 1859795))) (node (node (lf 81000833945388945089052676) (lf 8633913981795782049820) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12953460911) (lf 8634085135074296856634) (lf 12953460911) (lf 12953460911)) (node (lf 66526963769429) (lf 134702523777060) (lf 66526963769429) (lf 66526963769429)) (node (lf 3195149) (lf 1071957877524906022) (lf 3195149) (lf 3195149))) (node (node (lf 117110136316053) (lf 8486421102795223040044) (lf 117110136316053) (lf 117110136316053)) (node (lf 106115288703129) (lf 1117024657037197384) (lf 106115288703129) (lf 106115288703129)) (node (lf 7181475939) (lf 1103512765085892696) (lf 7181475939) (lf 7181475939)) (lf 3219847)) (node (node (lf 15944663597068) (lf 7822338320538517733428) (lf 15944663597068) (lf 15944663597068)) (node (lf 55530236715075) (lf 136354743648356) (lf 55530236715075) (lf 55530236715075)) (node (lf 15906726061) (lf 8191246156226359771144) (lf 15906726061) (lf 15906726061)) (lf 125353386082376))) (node (node (node (lf 1597587) (lf 9150422813661565763608) (lf 1597587) (lf 1597587)) (node (lf 11745468579) (lf 128655075131446) (lf 11745468579) (lf 11745468579)) (node (lf 7449731147) (lf 1103490769752735756) (lf 7449731147) (lf 7449731147)) (node (lf 16712130743) (lf 7305793441184017317910) (lf 16712130743) (lf 16712130743))) (node (node (lf 647199) (lf 119857237147676) (lf 647199) (lf 647199)) (node (lf 12550856883) (lf 8634031095177303195712) (lf 12550856883) (lf 12550856883)) (node (lf 136354476007636) (lf 1103500667102363686) (lf 136354476007636) (lf 136354476007636)) (node (lf 3277079) (lf 7305766433879904206896) (lf 3277079) (lf 3277079))) (node (node (lf 100615582834835) (lf 136350985551916) (lf 100615582834835) (lf 100615582834835)) (node (lf 12819325083) (lf 8634103159368411021388) (lf 12819325083) (lf 12819325083)) (node (lf 6778798148) (lf 7305577260705321746440) (lf 6778798148) (lf 6778798148)) (lf 918820090991050763)) (node (node (lf 15101075609) (lf 123157382692916) (lf 15101075609) (lf 15101075609)) (node (lf 125908377182341) (lf 8634112174264247173210) (lf 125908377182341) (lf 125908377182341)) (node (lf 7449960495) (lf 828744804203675660) (lf 7449960495) (lf 7449960495)) (lf 1053958870097805396))) (node (node (node (lf 13221568645) (lf 119856968712216) (lf 13221568645) (lf 13221568645)) (node (lf 3221594124) (lf 9150639002936354357302) (lf 3221594124) (lf 3221594124)) (node (lf 16175079631) (lf 1130514567077117972) (lf 16175079631) (lf 16175079631)) (node (lf 2056429) (lf 891813891624452122) (lf 2056429) (lf 2056429))) (node (node (lf 12013707411) (lf 9150611967044938924060) (lf 12013707411) (lf 12013707411)) (node (lf 9002839869819446395028) (lf 9150611986836148224064) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1126021967331868874) (lf 138001461477438) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3309863) (lf 909834889216999492) (lf 3309863) (lf 3309863))) (node (node (lf 14563877015) (lf 819754093060210740) (lf 14563877015) (lf 14563877015)) (node (lf 105565935583414) (lf 8634058127770183745620) (lf 105565935583414) (lf 105565935583414)) (node (lf 16040911047) (lf 7969687068957837836296) (lf 16040911047) (lf 16040911047)) (lf 864790088797028363)) (node (node (lf 55528894275619) (lf 8486529193584326639668) (lf 55528894275619) (lf 55528894275619)) (node (lf 126457663250566) (lf 9150621013826612281444) (lf 126457663250566) (lf 126457663250566)) (node (lf 7584202800) (lf 891813890684928012) (lf 7584202800) (lf 7584202800)) (lf 1026940568519524363))) (node (node (node (lf 1630343) (lf 8412490002516081475612) (lf 1630343) (lf 1630343)) (node (lf 1450159) (lf 8265096210403906191418) (lf 1450159) (lf 1450159)) (node (lf 981901281160872082) (lf 1103500666028621846) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3187075) (lf 7231979450987862016036) (lf 3187075) (lf 3187075))) (node (node (lf 29139004465157) (lf 9150404810258172526636) (lf 29139004465157) (lf 29139004465157)) (node (lf 9076653869361651925158) (lf 15435874376) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1843297) (lf 1130534361105285182) (lf 1843297) (lf 1843297)) (node (lf 3342663) (lf 8191246185913173721150) (lf 3342663) (lf 3342663))) (node (node (lf 85231410240267290920763402) (lf 864790089333997620) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1153027620231119024) (lf 9150639019429028773972) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1925227) (lf 891813890416492552) (lf 1925227) (lf 1925227)) (lf 1080963973643681803)) (node (node (lf 125905692565637) (lf 9150422830154240180278) (lf 125905692565637) (lf 125905692565637)) (node (lf 120410282221763) (lf 1130494775062216712) (lf 120410282221763) (lf 120410282221763)) (node (lf 811091) (lf 828744804740546580) (lf 811091) (lf 811091)) (lf 1080992562489983082)))) (node (node (node (node (lf 286739) (lf 6863008534118911098904) (lf 286739) (lf 286739)) (node (lf 12416508041) (lf 9150503894947532996662) (lf 12416508041) (lf 12416508041)) (node (lf 13758980237) (lf 1130484879725854732) (lf 13758980237) (lf 13758980237)) (node (lf 2040053) (lf 7969741119849947774998) (lf 2040053) (lf 2040053))) (node (node (lf 112710479093893) (lf 9150449837458353291292) (lf 112710479093893) (lf 112710479093893)) (node (lf 16174817457) (lf 8634112156672061128762) (lf 16174817457) (lf 16174817457)) (node (lf 66526426865689) (lf 1103500666968145956) (lf 66526426865689) (lf 66526426865689)) (node (lf 3162383) (lf 7969876236634862157862) (lf 3162383) (lf 3162383))) (node (node (lf 117110136283269) (lf 8265096202707324796972) (lf 117110136283269) (lf 117110136283269)) (node (lf 136901614280857) (lf 9150539935839179931724) (lf 136901614280857) (lf 136901614280857)) (node (lf 7181459491) (lf 828739306377019400) (lf 7181459491) (lf 7181459491)) (lf 810731504870522904)) (node (node (lf 86322065875085) (lf 8633995059783214399540) (lf 86322065875085) (lf 86322065875085)) (node (lf 55530505183301) (lf 131957099724906) (lf 55530505183301) (lf 55530505183301)) (node (lf 15906676941) (lf 5682263784414951669772) (lf 15906676941) (lf 15906676941)) (lf 13691314252))) (node (node (node (lf 872488965) (lf 8855301930079440338968) (lf 872488965) (lf 872488965)) (node (lf 15772115117) (lf 8412697182392592056374) (lf 15772115117) (lf 15772115117)) (node (lf 1695947) (lf 1130534357749841932) (lf 1695947) (lf 1695947)) (node (lf 8121139288) (lf 8191246163922941165590) (lf 8121139288) (lf 8121139288))) (node (node (lf 1695879) (lf 128653330300956) (lf 1695879) (lf 1695879)) (node (lf 12550824083) (lf 126456722931776) (lf 12550824083) (lf 12550824083)) (node (lf 136354476007576) (lf 134702523875376) (lf 136354476007576) (lf 136354476007576)) (node (lf 3195163) (lf 7305793455477668479024) (lf 3195163) (lf 3195163))) (node (node (lf 100065759912070) (lf 8634058105779951190060) (lf 100065759912070) (lf 100065759912070)) (node (lf 35738356244535) (lf 9150621000632472748108) (lf 35738356244535) (lf 35738356244535)) (node (lf 15369789637) (lf 6493929528659879837704) (lf 15369789637) (lf 15369789637)) (lf 1026906486007955484)) (node (node (lf 15033958556) (lf 131953475846196) (lf 15033958556) (lf 15033958556)) (node (lf 1026937276495052932) (lf 9150639022727563657306) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 132507192090799) (lf 7010456379322219577356) (lf 132507192090799) (lf 132507192090799)) (lf 14630469643))) (node (node (node (lf 11074183301) (lf 128653061865496) (lf 11074183301) (lf 11074183301)) (node (lf 11611185293) (lf 8043645209526441345082) (lf 11611185293) (lf 11611185293)) (node (lf 131956429406412) (lf 1130534358286712852) (lf 131956429406412) (lf 131956429406412)) (node (lf 7449862207) (lf 7969849208440028119066) (lf 7449862207) (lf 7449862207))) (node (node (lf 14161207443) (lf 6715425585324827770924) (lf 14161207443) (lf 14161207443)) (node (lf 34638307680295) (lf 954875276826345544) (lf 34638307680295) (lf 34638307680295)) (node (lf 9224371956382669815962) (lf 138002266783818) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3244337) (lf 909835988728627270) (lf 3244337) (lf 3244337))) (node (node (lf 10268876937) (lf 8043600170231632674868) (lf 10268876937) (lf 10268876937)) (node (lf 1581121) (lf 8486511196778003169364) (lf 1581121) (lf 1581121)) (node (lf 9076870067985174806694) (lf 6494001586253917896712) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 954862082686615563)) (node (node (lf 12148056227) (lf 8855473082258443518004) (lf 12148056227) (lf 12148056227)) (node (lf 48933166964745) (lf 9150639029324633423974) (lf 48933166964745) (lf 48933166964745)) (node (lf 1974511) (lf 1071957875780075532) (lf 1974511) (lf 1974511)) (lf 1117012562409111563))) (node (node (node (lf 9740205138888510980100) (lf 8412526031313100505116) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1564847) (lf 9150539925943575281722) (lf 1564847) (lf 1564847)) (node (lf 48384216547396) (lf 1130494776270176282) (lf 48384216547396) (lf 48384216547396)) (node (lf 3252619) (lf 7969876235535350530084) (lf 3252619) (lf 3252619))) (node (node (lf 83418980840614172431630340) (lf 8633941012189639344172) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9076653868811560468630) (lf 1008926169741606984) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 794712) (lf 1130525565414785092) (lf 794712) (lf 794712)) (node (lf 3293515) (lf 8781623061066245931070) (lf 3293515) (lf 3293515))) (node (node (lf 120407060603027) (lf 8633941016587685855284) (lf 120407060603027) (lf 120407060603027)) (node (lf 5033746499) (lf 126458467762266) (lf 5033746499) (lf 5033746499)) (node (lf 7382851658) (lf 1071957875511640072) (lf 7382851658) (lf 7382851658)) (lf 981886979388424203)) (node (node (lf 56628540203047) (lf 105565330604086) (lf 56628540203047) (lf 56628540203047)) (node (lf 129206509461699) (lf 138001058430984) (lf 129206509461699) (lf 129206509461699)) (node (lf 2023669) (lf 7231871355800711905300) (lf 2023669) (lf 2023669)) (lf 6862891440528599253016)))) (node (node (node (node (lf 1106053) (lf 8412535036313332006936) (lf 1106053) (lf 1106053)) (node (lf 12416491657) (lf 8486457137089800208438) (lf 12416491657) (lf 12416491657)) (node (lf 15906480325) (lf 1103473177566429196) (lf 15906480325) (lf 15906480325)) (node (lf 2023543) (lf 882806692101259286) (lf 2023543) (lf 2023543))) (node (node (lf 112160656171140) (lf 8486421093999130017820) (lf 112160656171140) (lf 112160656171140)) (node (lf 3959857203) (lf 12885491776) (lf 3959857203) (lf 3959857203)) (node (lf 66526426767385) (lf 134702523793446) (lf 66526426767385) (lf 66526426767385)) (node (lf 3293455) (lf 7969903258232626429990) (lf 3293455) (lf 3293455))) (node (node (lf 7822230218758660702340) (lf 8855392013067104190508) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16711622809) (lf 128656551526476) (lf 16711622809) (lf 16711622809)) (node (lf 15369789603) (lf 8190984947447971807240) (lf 15369789603) (lf 15369789603)) (lf 981868287690473483)) (node (node (lf 4228112411) (lf 8043735278220454035508) (lf 4228112411) (lf 4228112411)) (node (lf 97926090784102505085681668) (lf 8486511200076538052698) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1957999) (lf 828743704692031500) (lf 1957999) (lf 1957999)) (lf 1026932871938015243))) (node (node (node (lf 1409392645) (lf 1035911484024619032) (lf 1409392645) (lf 1409392645)) (node (lf 102266259734690) (lf 9150566945342316298294) (lf 102266259734690) (lf 102266259734690)) (node (lf 13893198023) (lf 1103478675661520916) (lf 13893198023) (lf 13893198023)) (node (lf 17249018073) (lf 7305649328194964455450) (lf 17249018073) (lf 17249018073))) (node (node (lf 3288473613) (lf 8412697168098940895260) (lf 3288473613) (lf 3288473613)) (node (lf 3557179412) (lf 8265123235300205346880) (lf 3557179412) (lf 3557179412)) (node (lf 50033349713947) (lf 1130512369932877872) (lf 50033349713947) (lf 50033349713947)) (node (lf 3326235) (lf 8191327243009885143088) (lf 3326235) (lf 3326235))) (node (node (lf 48929945346069) (lf 9150593961442522431532) (lf 48929945346069) (lf 48929945346069)) (node (lf 4362592287) (lf 123159530176596) (lf 4362592287) (lf 4362592287)) (node (lf 1892455) (lf 7305586267904576503816) (lf 1892455) (lf 1892455)) (lf 1080949679992307723)) (node (node (lf 1351843) (lf 8486484157588052852788) (lf 1351843) (lf 1351843)) (node (lf 56630151028807) (lf 9150612004428334268512) (lf 56630151028807) (lf 56630151028807)) (node (lf 1080995317913796782) (lf 8191048000041778364428) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 15301640203))) (node (node (node (lf 1105927) (lf 8486484142194890063896) (lf 1105927) (lf 1105927)) (node (lf 1062946280693858444) (lf 9150449853951027707962) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6107603027) (lf 1130500273559961622) (lf 6107603027) (lf 6107603027)) (node (lf 7382745150) (lf 828753601907441700) (lf 7382745150) (lf 7382745150))) (node (node (lf 1220629) (lf 8633886968994110799916) (lf 1220629) (lf 1220629)) (node (lf 105015777091735) (lf 1117004865827602504) (lf 105015777091735) (lf 105015777091735)) (node (lf 6510338079) (lf 134706147819630) (lf 6510338079) (lf 6510338079)) (node (lf 3178821) (lf 972888582535184458) (lf 3178821) (lf 3178821))) (node (node (lf 119309428007061) (lf 8855256909476329340980) (lf 119309428007061) (lf 119309428007061)) (node (lf 532528) (lf 8486529211176512684116) (lf 532528) (lf 532528)) (node (lf 16712081639) (lf 8191102041038283653128) (lf 16712081639) (lf 16712081639)) (lf 1053941277911760948)) (node (node (lf 12148121765) (lf 837769591081353270) (lf 12148121765) (lf 12148121765)) (node (lf 58829979623499) (lf 1130480481410842632) (lf 58829979623499) (lf 58829979623499)) (node (lf 16175177905) (lf 8781505939988143390732) (lf 16175177905) (lf 16175177905)) (lf 1117015861950873696))) (node (node (node (lf 83572078723204) (lf 9150395794262824747036) (lf 83572078723204) (lf 83572078723204)) (node (lf 1450033) (lf 128655343566906) (lf 1450033) (lf 1450033)) (node (lf 117112149942421) (lf 1130511268944838682) (lf 117112149942421) (lf 117112149942421)) (node (lf 3318163) (lf 828759099599880230) (lf 3318163) (lf 3318163))) (node (node (lf 99516339626131) (lf 11543314476) (lf 99516339626131) (lf 99516339626131)) (node (lf 136901614297269) (lf 1053965465221333064) (lf 136901614297269) (lf 136901614297269)) (node (lf 1843423) (lf 1103500669249847366) (lf 1843423) (lf 1843423)) (node (lf 3342681) (lf 7969903275824812474438) (lf 3342681) (lf 3342681))) (node (node (lf 119857237680274) (lf 12080185396) (lf 119857237680274) (lf 119857237680274)) (node (lf 15235326147) (lf 125359358771296) (lf 15235326147) (lf 15235326147)) (node (lf 15906726091) (lf 7969849198544423469064) (lf 15906726091) (lf 15906726091)) (lf 918839882200645643)) (node (node (lf 88859811120685952352403462) (lf 8633941017687197483062) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1053955576194228418) (lf 1130511267736879112) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 2007219) (lf 972878684514615316) (lf 2007219) (lf 2007219)) (lf 8855139800492854706200)))) (node (node (node (node (lf 1204359) (lf 7084387477402337886232) (lf 1204359) (lf 1204359)) (node (lf 1515697) (lf 119858981978166) (lf 1515697) (lf 1515697)) (node (lf 1062962225558880396) (lf 134702523580428) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 974951) (lf 1071957876451164182) (lf 974951) (lf 974951))) (node (node (lf 253969) (lf 8486457122796149047324) (lf 253969) (lf 253969)) (node (lf 12282405043) (lf 116561118134336) (lf 12282405043) (lf 12282405043)) (node (lf 136904298930389) (lf 1130511269750145062) (lf 136904298930389) (lf 136904298930389)) (node (lf 3293461) (lf 972878686393663536) (lf 3293461) (lf 3293461))) (node (node (lf 10256524826167014998022) (lf 125355869110316) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 34088820293658) (lf 9150566957436944203852) (lf 34088820293658) (lf 34088820293658)) (node (lf 15772442819) (lf 6493920521460625080328) (lf 15772442819) (lf 15772442819)) (lf 810733698323546123)) (node (node (lf 6375858207) (lf 8634031088580233429044) (lf 6375858207) (lf 6375858207)) (node (lf 125908377182403) (lf 8486529214475047567450) (lf 125908377182403) (lf 125908377182403)) (node (lf 7584211023) (lf 7453151215494289850380) (lf 7584211023) (lf 7584211023)) (lf 14228185172))) (node (node (node (lf 4630683653) (lf 8486457120597125791768) (lf 4630683653) (lf 4630683653)) (node (lf 128655344124066) (lf 8634103147273783115830) (lf 128655344124066) (lf 128655344124066)) (node (lf 16040714439) (lf 1130507970007253012) (lf 16040714439) (lf 16040714439)) (node (lf 2056427) (lf 7010555466210603302938) (lf 2056427) (lf 2056427))) (node (node (lf 1812111379) (lf 8634085118581622439964) (lf 1812111379) (lf 1812111379)) (node (lf 99517816152213) (lf 8855419045659984740416) (lf 99517816152213) (lf 99517816152213)) (node (lf 50033282596890) (lf 1130525564072607792) (lf 50033282596890) (lf 50033282596890)) (node (lf 3162407) (lf 972881985465417790) (lf 3162407) (lf 3162407))) (node (node (lf 101715094462613) (lf 9150620983040286703660) (lf 101715094462613) (lf 101715094462613)) (node (lf 106115691405487) (lf 131955623329876) (lf 106115691405487) (lf 106115691405487)) (node (lf 531485236082262054) (lf 6125012661583527231496) (lf 531485236082262054) (lf 531485236082262054)) (lf 11543830572)) (node (node (lf 1466531) (lf 8412724202890844700724) (lf 1466531) (lf 1466531)) (node (lf 12027736546106338197510) (lf 9150639026026098540640) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1076488969238724782) (lf 828759097855049740) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 16107233392))) (node (node (node (lf 581639) (lf 8855446045267516456984) (lf 581639) (lf 581639)) (node (lf 7449485359) (lf 1116994970222919738) (lf 7449485359) (lf 7449485359)) (node (lf 14295916739) (lf 1103489670912180246) (lf 14295916739) (lf 14295916739)) (node (lf 17248952545) (lf 891813892295540772) (lf 17248952545) (lf 17248952545))) (node (node (lf 29139004497941) (lf 8043600165833586163756) (lf 29139004497941) (lf 29139004497941)) (node (lf 105015642742935) (lf 1117009263874179144) (lf 105015642742935) (lf 105015642742935)) (node (lf 15034212570) (lf 1130514569895690302) (lf 15034212570) (lf 15034212570)) (node (lf 3211591) (lf 7305793463174249873470) (lf 3211591) (lf 3211591))) (node (node (lf 7969822186296669536392) (lf 8412553066105004310580) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 17248559295) (lf 8634112170965712289876) (lf 17248559295) (lf 17248559295)) (node (lf 1974501) (lf 8191147077034557440008) (lf 1974501) (lf 1974501)) (lf 100064618414134)) (node (node (lf 15369412773) (lf 8043618185729653817398) (lf 15369412773) (lf 15369412773)) (node (lf 99740291233317385788735498) (lf 1130485978969063432) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 17248952497) (lf 7969903243938975268876) (lf 17248952497) (lf 17248952497)) (lf 1080989262411497483))) (node (node (node (lf 1155085) (lf 8633895967397272535068) (lf 1155085) (lf 1155085)) (node (lf 11216124826914795126800) (lf 8486484160886587736122) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1098995421161226388) (lf 1130522264061280282) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3260681) (lf 891813892429758502) (lf 3260681) (lf 3260681))) (node (node (lf 99516339658901) (lf 1080958476085690412) (lf 99516339658901) (lf 99516339658901)) (node (lf 12416639129) (lf 1053968763756265544) (lf 12416639129) (lf 12416639129)) (node (lf 17248821465) (lf 1103500669518282826) (lf 17248821465) (lf 17248821465)) (lf 3162479)) (node (node (lf 1286173) (lf 1035926877187407924) (lf 1286173) (lf 1286173)) (node (lf 14161633475) (lf 136354475212896) (lf 14161633475) (lf 14161633475)) (node (lf 9224444023324234498250) (lf 7969876220142187741192) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 1008911876090232843)) (node (node (lf 15503646887) (lf 1008906378532159542) (lf 15503646887) (lf 15503646887)) (node (lf 1679437) (lf 1130514566271811592) (lf 1679437) (lf 1679437)) (node (lf 2023603) (lf 828747003898052630) (lf 2023603) (lf 2023603)) (lf 9150359763266782461976))))))
set_option maxRecDepth 524288 in
private def p29352 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8fc01481b3036e095c0d48191012630c41fd8a6101c6036463e83d5002901de7ff901718de2a446388c75040e18142fc89f705ce0bfc81080b9035201dc5f0502193ee0b3412e83312041406e02e863f0c86406a810c05d0c7e190c13e86cf0e061b0c80dcfdb03e1405e6378c750c0a17e431f864318a20bbc16889f713c93ffe3768a91840e3ec454886050bf23ffc63a9017051227dc10f901aa02f3ffc63a8a910c0a17e431f8331067223bc47182f92035405619c88e293ef0ce431f833113ed3ffe10f8f8d152218142fc863f05d23ffc144901511c53ffe30285f905d22a4431f8fff13ee405619c8cc69fff2a441988cc6952318142fc863f0c8623a41448a551f62405c7c6821f05d24052103c2071f622a42103ca91040e3ffc80b501f86662792102c20505cd3ffe30285f90c7e190c7c6821f05d2279480f8fff14a9407e31f86430ee21904540828702f202cc0d28a8709a610cc66a4a9195224076120829ca02b27947ffc333198d2a4663882071ffe31d431f86430482190480a80b1203a31b41218c15047a09c400d8c83013202543278c8109c211245488279034a295280ec63f0c86090437750158c8618fc120823a853b18fc321829c8ddf06dc11e429d847a00947bc42078c0a17e431f8321065a0c8c14e829b052e1bbc7c68331203a407c103901505de27da80fcf8d0be2190430285f90c7e190c1748955058a03140be501d8c0a17e431f901d202a3d2c1748954a03b17c4302863f12de27dc17982c28ddf0904320863f0c8608f411d801b005206dc0de80b104b2099c13883fd18da31bc6388c8318fa090c02e81f100fa109c60a86c701321bec1ff86ef07ba0db420c8c76a03708341735019843231ca80bc21f18e505ee3208643018a063c0bd501585f20c144aa501384d21bb2808c29b06720c7a34ec69d0e0e19ea807c297063d403622b85ec9e4f3c9c5f0500b886a02ca2dfc5bf0ab216ea804c2770dd9401e14b82b4a00b1c0c3615003826a0472800c0b9016e2f5a33ec7030cf93fd602e8ff48cdf016c05586930cde1a940924fff84823e6a7fec4fd03613fee05c80b71f862f5a7fcc6431fef09bc1a44f4780863d1a7fac03100d533d6652853d19e93fce38386869f133e2413f4ff18c8218fc6378c7d0a7a3d3463c4fc59f8a1b0a7f7c43d1fa53fb678e8c809fd702ac0438fe98d1e1c143424fe789fa112a7f2c0b7048609fa7ecc04101292a3e321863f0b362a3a03bc06300ee010402181929f8710bc7ec4677884e10ac67a46678d7e1b1c33386770cf21b947e14fe38d2602aa370c0ab0d1e1a4c333866f0cf21b847e1cfc300dd3f8638186e09fbf018c16b812e9fbb1b1c37d86e49fb706cc11f4fd98c8218fc7cc4fd786de0efa376c6ed1f82190c31f86050bf209bc11d824f06920d3411f82f900360084175822500ef050c03b4fd5804a08fa65bccb91e9a32da7e9c64109c93f467a68cfa8ddb1bb47cd4fcf80d6000408e4fcd810a09f4366c6870e0e1b327e5c42f01653f2638186a49f8f1a947e2c7030d251b4633b86d09f8700141dd4fc184e63ef27dfc1911f091a8638286a09f0f01ac0558f870cf11ace38086b29f7b190c31f81bd047d3ea61378fa919b13e7e7cf86be9f6f3edc1278f9a9f7706347d54fb98e0a1afa7dbcf9b1f6b3ec437646af8e0e1aba376c6470c8618fc12b826f0dd93ece12b86ed836e08fa36ec43909c919ce38286dc8cd71c1c348400782d21abc359866b0ce61a4437680ab000e0f6a7d8c6431f5f09a47d6c35d06913eae321864102f13ea6321835b06913e9e06181289f4b1a9c38086c49f4704740358fa18d423e7e38286789f3b1c1c34e4f9b8c8618fc7c84f99881e0fe27cbc6770d8d3e56283856a9f271b1c05586770d2d3e3632186411f193e46137823a9f1f3c746844f8d819605f27c5c27d1f1302ac3658f878e0a1a3a7c2c04901293e0e320863f0852109467e8f4d1a053e0623c81169eff120c3174f7d8c3e194a7bdc1df1e953de6321864102f93dde21e84e48c37186c3184f758c32194a7b9c27506913dc6248862e9edf186432a4f6b8c2a3daa7b6c48309d53dae14f82c49ed3189c307865d05fa18f27b3c0ff061f183c150830f05893d9631086549ec7184c150810705893d86321832b055a08e22e5c5cb0c993d7e01280270a453d7630085f30c993d6e13782369eb309b411c4f579bb2090c7584f5586563d4e0db8f5184de08e27a7c2bf018e0442795c3791e553d3621b837907f93d2e30a830505853d2609e80c302210f0603383c09e8f01840a780769e8b1b8c7a1c7010d4d150e1e185430a9618327a0c2a1058506ee057802a837306e40dd860c9e7f019c21b83c09e7b05742584f3b828606a279cc44101653cde26984ec9e6b050c0d54f3380c2056c03b4f318186044a797c4f71e5b10cc2284f2b886e0fd2794c5010c9913d627a864c9e4f2ffc25a8c069e4b06a40d58f238cc6193278bc3731e2d3c862188f1f80ce0dc41e14f1d89ee3c6e21984e09e33018403b4f17881610bc1fa4f1588620f02319c61d092a18ca789c3d709713c460de82369e1f180c2fa8f0d8b261932785c3d7097d3c2630c86309e0f18743194f0588be11840154f0384f21722780c29b065e0c7277fc1bd04da080a77ec9fb0922288277dc2790489) (ReplayFast.packedGroup 6 0x664672453b9f6214ea654cfc5015514ee29d816319521b4c7c08f9b19b93e066738c9b0f93190430085f9076614f42a787c8995314ec64d81630c8218042fc863f086210d466e854f19ce14f45d3859b0bba2ea229dc6410a76108427286410c7e32a47c18d090856109c8198c9e99531084369453b8d7e3e043698ca9032e01ec02c8f810da640bc055853b1f37019c67d453b82c6190430085f90a9e327c29d853d0f931f2467d4f81886a40bc7c08431193d3e0630085f90766153c654819700f6016405586930e061b0c05881630c8218fc3218f810a7a29fc19c8fdb03ed3e060cb807b00b214ec0554d018e0e1baa67dc267016533be02c80ab0d1e1c1433c806f00063e4a654ccab0c9e32b264fccfb0c9e33f260cc3d5183130961ea8c24990b02ac7e3811e985b190431f83fc94ab0f5461746d38c7e1b4a1e1c19700f60f0a0b1c6bf02c51b863208f7719451ae634887070cd21a3c38286b90cf201ec02c863f0c8608ec11f8241003600940d981b7190a00cc00a806b039601bc05f813305620f3c1e68c3519523e0464f42cf80b20b3a35fc6411e3914ee34987030d861a3c38286791ffe32b4196902f00b218fc3218fcf04ce06d480f823f03e204cc0108025059a0b440948c6a8a7309741308c9487870304168866e859f14f47c941638b7e0f0c684863f0c82058c7a68cfb085601ec7ff8cab04c614f429d82cf19ca065c29c453b8786058c05c903b04ce32fa29cc5390c7e19047a686e119f514e631f86411e9a33ec1e68f1719dd058e1e18163017240b465f43d584ce29520b1c3c31a02058c67283c30dda190c134904f06910b3e02c863f0c863ffc1378f9b195608fc1a683490482098c0d982cd069e07c435f87050d9609f482641639ffe0f0c65585bf1a12109c03d819700b2099405584b702c632fc16785c107aa02c422683ff084e02ac34887070dd6166c2ce83dd00263e4a1eac0590c7e190c11f9047036610c47c9853d19f50b3e13280ab0d261c0c361863f0c863e24120823d03663e4c0f8853b0a720b3a0b1c6910e0e19a434787050d0a0f0c03d80590c7e190c1338a55047608fc6168241036600bc809808507aa058c00a4fc3885e41221e1cfff0b7e3f0c67383c31f06066403d86410c7e4144058825904de099c1fe9039193632c41b9853d0172412c66d4fa9885e0ff2673cfa919cd3f0e1e190510162096413390351f86307281ac5bf0c7e19041e18f4d07fa0dcc7c1819900f60164055868f0e0a19e43278cf380b233f481a8cf2a0a30f0c81dc63f0c8608fc0108fcaa02700bc04443c3896a0f0c80984b50b7e41421e1c5bf096a340c7c1819900f6414c81d83c2a0a702e405a8cb914aa30a2809d01319bd0f0e02c863f0c863ffc11f8ca5004200a40d982631f2614dc1e18cf4a0a3193c681503b815e16fc25a8d031f06066403d80590c7e190c7ff823f194a00940d981b704c6323405580330d1e1a4c38287030cf21b0c03581f102660b34094834d20760b4466f504f86b23352826cfb1197d307605c80b51839412e1e686e0a0930ff401180b2a08f18fc3219045847e00840595043826604aa820c021015a08fa81fc271201540f6321863f04e208fc014864108760ff22dfc4350c7e09c42df46998d3202aa81dcc69096a319281cc6410c7e33746728f4d096a337a81bc135023d40d601a83cd00dd1b8602c86e0a0673d3468046778cee33f42118d02a0631a3c055502fa05e098c1328c9aa05f32b41308ce69fa33f4468042cf859e17b27c9cf9303e540b610f8cd49fdb3fb436349dd86662772814c3332051293e320864313e20ce4527501f80b2407a815c67d0d9d01ce02c8072a03f00cc0354fcfa03e32420bdc02f006230640bd8c349f4701647e786fb0d8e07c400780031f453f3e02c86810d523f3a7c1c42d1f053f167e281f4a0531904321833113bd409e65882d118ad40967e486b08cd70054055866b0cd1407e0db901ea04702c4228502180c604aa19dc19700f60cea373c6d50dcd295631f8643049a08ea369c26b14a90cee19d81670da61bec35a4fe99fd202aa80fc63f0c86092c11e501b80b202d4042806d202f19f4344501584ce08fa7ffc63f0c8631727f6c6fb0d193ef630c8f7098bb06f4136823e95231bec33a4a6182a20d9a52ac5d30b7527de22b848f08e11a5e34b80aa91d331d47c68c5c840f3e3463940d9852e0ada03bc20715223ffc06c80768ecb331c1118bf281b303647c68c5d00b632c4320863f0c8605f40bc8fbb004a009c062817f184a30fc03c80b7006e021434387070d2208fc058825904e20ff46738cdf084e02ac78e819d19c903667c686450c8e23a44fb80d90eca0d9c7dd821904ad27de30285f913ed23a630285f911d227de17781fb1f7923a61a7863f0c8627dc80f47658c7e190c3b2407780ee3ffc63a8271190619043278fec904b0a5c19140779f7a01dc637477185f20d9a3b2c9f714a9036631f8643202a23a203bca911ffe19140f6807706ce0be41888fff18ea190431f80d90eca02cc21a8f1d01c7320c3278c8081b303647ff833918e903667ff8c750c7e190c3b889e505a231447ea812880ef31bc02e8a9118e23ffc63a825d040e1904323863f0c8601dc54088e90ee6295419989e5203631cc36382f305fe1bec4b088250cea)) (q (ReplayFast.packedGroup 6 0x352071c0e318e600b41118be0859f011c78c40e381c60b3a1d9c6210bd90b3e016876481c7190478e80e2840f0cc4167412b896e17b2071c02d07aa081c2df80e3005a04ac3278c0704463352095c539032e01ec01686050bf2302c6568d0900c2017425a83b3149e056410b82cd05de324479d81b502fe07c436386fb0d6a05a405d812a840f191407183670b7e088c10341f380ba07ca33bc6470c7e190c7d9823a87ab2ffc1118cce876718142fc864505ce0d9c52742cf8c8218fc32189e513be0f5c4ec40e3805a038c321863f04ce08fc01086d30442081c127c4330165081e0168c0b0c9e301a0b1cfe90111038e1108bf2805b00b47e080e30dda00b2071c02d02c618142fc864304d20d241a68359040e0baa016c1630c8218fc321802d18ea05f401383d5005a038c7ff8c9a81c7058c01688e901c6067435f8ce481c70b3c0168cb102c623a463a86410c8605f40628c3f026a30547fa86790e0a1a3c12d807d00b202ac2108425195500b67ff8641005a058c07186dd0a75038e16785390c7e19040168f4d07a6058c32180e3196e31e465180b91f1a05f40628c2e81c70b3c016863f0c82190c071817b82fa009c7d440e38a7240f41e9816300b2320c6388c6f1fe210ac05c80e3185a0dcc63b83cd19de199c00581f281c710e4071402d9ffe0ecc2df82cf02c61904817802d1f1a05ec0cd853b1eee318a0bdc2cf0b7e0ecc817802d0c82190c0be80c5182a3e3462385bf205e0b3c1d9802d1f1a18142fc82ef02f6109421386ea82f70a7403e86410c8605f406280bb182a3e3402c80ab0d1e1a4c38287030cf21a946278677049e05ec62a8c251869093e03e805901561a4c38186c30d1e1c1436586850482058c03b827f1f1616648148f9303ea0f5c00181b505a20224629824f182519de02c8c571872327c64a402d82c6320c6388c7d18f231bc03e8427005a3fbc29d402d8172058c03b80590c7e190c055868f0d261c1438186790d961b0c0168c5105a232a40f885990366330a016c0b902c618fc321802d004a030c11e8c3104823fd413e813302760d3c7fe8c7e805b019c0b180590cee407c0358c6d005a00d40db802b06e231da33bc06720850ece7ff8163076614ec2198c1c87670b3c2df902f188a1904321817d004a31ac27285bf205e0b3c6228f8d182a1904321817d017603141d9867700b22a3c05586930e061a9452a85bf059e40bc6228f8d151e1904321817d017630541d9867719020a7412087c8951f17e41d986010a9e01f46818cf50f751f261d985f90c02153c02c87c91f163e2429e8a8f065e32a2640ccb9204e315c03e866e98d718fc32180b1047d31161d9867702c619046418c7d18de311478e853a988b14f403e816318e202e402c8f93036a40646364c2f98c630bc6224c47994a31946238c2f85a204d47d14c1d82c61904272853a982b3eec60e4a5598aa40dc61a43d59f52337a167c2cf04ce2952167c2cf0c82139436982cf01c6099c1ea47c98c82190c0be80bb1f1a058c29d8c6b195a0b4433780b5185d0f56320864319010b3e1068163086602c4320863f0c860b3c3e4843118f10b3e058903b02c614ec369902f0162190431f86430f92108405881630c7e190c6418c6f18fa01f41ea823f182a06cc05a82ce989f01646358c4f195a327e1689002985f3eec61740e382c6038a640c17d18d3007c0594c25826a01aa60cc6730cf11b4e21a86d294ab058c320863f0c8631d43e4cfd502f914ee0cd819f18d23e34640416382c61bb47d881638a7602e42df8cbf0a7602d4612820d0a7602d460c86bf0b7e29540b18cf30f923e6c64f4cf382c616fc32086010bf218fc218854f193e14f45d3859b0bba3f6a66ec6af0dbd32ae2728ce4949f40a4527453b8a7616fc7c186eb0856109c35f86410c7e3f42375c6411f1d1ae617f82e68a7714ec37686b88dc310d42dd46b99ffe1ae47e3807b00b216fc817903502c6190431f86e119ba3f1464d80671e9a337c1e380ab0d221c1c375863f0c8614dc7c981b3002608f41ed824107fe3e242e0844c8dc31ae42df8cf3195a1b846554cf38d723f1c03d80590b7e40bc055868f0e0a1b2c81a816319e63f4c05680b10a6e33f4320863f0c8616842ce9033150133f61e38cfc9fa702ac34787050d9618fc3218ca91f260b340d99029047a090413e4cf3a06a18fc321902c8d7317e42df86010766153c8178fc7206a058c03d80590c8218fc32186b91936339c29e8ba71f2606cc2cd8cc3847a09047c446b98b7e3f1c03d8059205e02ac6618cad0d723f4c65546b9816210bc35c836f1949330e0b185bf1f8e01ec02c902f01561a4c38186c30d1e1c1436590350c7e190c8258cc30b823e241408241205208f416681b303e1330e2fc86010766153c0b186410c7e33cc29e8cc31fb533ce0b183b300f6016405586910e0e1bac34787050cf219046798f171a060dbc81c504b8b7e3f1c81790350c7e190c058902d847e40b411d503987b60ffc226502d8366090481650358a761bb429d85bf197f1afc65f4cb78c8218fc65b503386620a02655c64f195540b603d805901561a4c38186c302c63e2c0f882cd2051330e2cd8ba6997f32c4661864f197d3f6e320863f175a16845d44fcf8a1615b229dcfff0a753f1e35f8f809f8b10c466e4f81832e) (ReplayFast.packedGroup 6 0x166c329501b80f601f425e501984de0d2a809c4db07ed400e22e847aa00316043264ff58cba0c5431e4ff186f20f227f7c6410c993fa632c864c9fbf01e41d8c1c904910ea61d4801d07613f6e20784529faf01342098fd586e60eaa7e9c6090a693f4626984ea9f9b117423e4fc788ba11fa7e2c33106413f0603c82469f7f07941644fb385420b227d8c30705953e9e0498f9f82e2064a7cdc4870c5d3e4e30c8f7e9f1f197c3264f8d874214d27c4c59b0add3e0e289857e9eef0cb41954f5587d6131a7a7c171099112f626984bc9e8301ec03e8cf49e7f18643174f398cc21932793c4710bc618ba78ac3850a4d3bfe085847e9dfb145c28a802a9d6711742634eb1821a0b22757c10108f9091e13c82469ca303a40c34e258c261932702c1b70471380603e8079080935ee18289ea9ab701f467e4d098c2e18ba681c28906cd061603d8079030933f6283857099eb115c25f4cf384de0c9c1a64cef80ba1b947f08f971fc6002c0f94ce5809a025a66fcce5032a337a672cce51c0206747284ce58336065c0cf8e0499bf06640cb8e2480df0eec60c806e998f331c6ad82651ac1049602d87071e8a0492667c5190afd331e12f825d1af5330e65f8eb307a23aba65fc3cd079e3ac265ec041012d32e60658174996f164c20f4cb183360b4408e4361818a062c0ba425381621132128c3611f7e0644024825304a206b463a86131e511a462908690995b10cc271436186c23efc0c8804904a6094463a8613195132ae1be837b0c1932a61b2864c994b00648104c9183223242609c2531825328e0da901f1f3e07c264fc29f0585326e27b81b0992b405c043434586b20d12648c13d0351177e03180b28baf177c2eb864c991b14142954c81816a00bc0354c7f8b16193263bc15d09fa18ec2584c758226046c06382c298e70dac1dc4c718b5a02ca636d02118d7009c1e042e3883a0eba16ec2e305ba1832632c2751e71318e21e83c698b7038c0b44c578862313a62ac11f1e8619c2176c2ed18a717642ea864c98a30a5c18e4145828a3f7a627c3710781311e01483ac988b0a6c18f4c3f823e1a8434d4c3988da03b261ac2750b7930c608f902502d130be18d8344837306e40f54c25887e3c7a610c133183b010478c4c15812e16fc0d74c1388360262605c1950182047a603c5850c99300e01280cd058a07aa5ffc32d06a52fee33e806a97ef106404c4bf386e20eba20ec37706ea183212ac04b04aa107404c4bef84ea0d2a5f5c29505692f9e12d8bd7816e00e41218bd697c30e3c2014bdf818640825edc457071a11ba362c6c51e860492176c4510b7e1132172c2e50bfe0bb2003c07d000d2f5e03c8fcc82c701e40b14a9180ba3e4a547c05d1951150e03385428ccf017c33343c384c20f0a383c4251fad1c1603c901a8e07190c7aa470180f2404a37fc02d1e4d01be02c806e80d70164035407180b201c2036c05900d9059e03d816683e301740f8408980f20222045c079011505a603d816882d701ec0b543bd80be0ef21ddc05f0775021603c808487bb01f41ee43b980be0ee21dfc05f077d07de02e81f683eb01740fa412580b6049208fc05b023d048602d81208247016c091411d80b604721edc07d07b5021e03c808687bf01f41ef466d8e0619b235ec7030d791bf638290308def1c1437f46e98e0a1ba236ac6d50df91bd636a86f68db71b5436d46bb8e021bd2334c7070cd119d638386ba802b19d400a46718ce20052336c66d002919a6334801494ab013c7a74a4f80ce3c52163c615058d0b2630a82c884070194101432b8c860caa23ec61308f9132632084c88997190426544cd8c821332263c641098d04c603181308a6b184429a44818c26120223dc61308f511fe309847e8aff18fc2bf42c58c2a0b12165c61505950b0e30a82c28c7b183c31e44cf8c82133a1e2c06707890f1e03383c6840f0f4c10349eb8c2a3d024f2c3791e7d27660238f3291d3019477f47c9805a302a3b2c02d180d1bee0168c028de300b45ff46eb805a2fea36ec02d17ed1b4e0168bea8d9700b45f346c7805a2f7a361c02d17b51ab60168be08d4f00b45f946238c4617b2352c58f0c991a56031813d1f4d1a4628f802a8d1b030c096c06302591a1e332864c8be3135432845bf88363ca2097c063025d04a60318143025114ee27e81ac8a7313f422844b789fe19321e4c06707910f6631d84ae842f13cc271420f8daa1bc2103cfb10155038e38286ac8157083c66780ab041e331a055cfff01c6058430285f91f1a083c17480770c8a1a941b38a4f07b21a1c320864302fa02ec00c8fab1f7601f42f88647096e16fc29c8207083e3c7479982cf0a7618f409981a318b6047435387010d2a02ac10b80b71841085e65e8efd1455083e35280e31f1a00b43488bff19be32e4632820f042e14e402d8ca5191a0b440da81f10d8e1bec3468fbb1f5630a40bf86bf80f202dc121803901091a4611186908d6b005454886c68d2300b45f9868780fa3eac0c5817f1f763e34016864117d62f7c8008bd717b6097402d819b006e407404286870e0e1a4405584251e3a301a352c0e30c82190c0be80250c7e190c80a4207840e293a2dfc5bf18b51a4e0168bee8d1f0314015420787ae081a2dfc2d11931081e10389ea896f016c02e8c5481c73ffc07143d5824e))) (q (q (ReplayFast.packedGroup 6 0x1b0c3dc8d1b005a02bc03382d3198632d468ccdbd0c9a1764226873f0f7d0b4e3618d1b005a02bc056806700420b4c09c8cf71e5236f462982ed226a113465b8d1885a7096c36180b919f206743dc8fa305a61c5418b86310f81346e01680af00ce114488a8d1b19ee314a68dd115015e114401683cd2232314a384c42900ae067438480018172096c37e8c850cf2000403547b9815e346c22890af222a019c0328ed11d063b6c29e85590f71346e3618067005a4412361c06700c21b0c3498d671ad62fb41e58d651b7a3ca488a46c38d86346c68e8151221134760308c010df6440a68dc0af015a01840108d1d0df63004629844d1a36018460086fb1e51347636186f1015e01840118d1d02a244dc6298c2d0156347e80486d29a3b02bc056806700c200842268d1f0dd62fe42808d1c9a3f02bc22683cb0f7e1cfc8a0850100c21b7405680211a3b193468dc5931a33161411c473f815e02b46c08dbd0432106412b873f1a32411c3264d198cc63c0c3bc46c38de233e4057806700ca018c03080570d86347c6938d2117b2346468e8d290852067412d83cb1a4a36f489e8779222a34ac22687bf07fe106413d82791a16058c10c80391a3534ae03080651a3a019c6938023002e11242e783ad1a56154489d5115815e11443d885c1092244543e0513d815e3c8c880513b8a7a1ee2378c6f1015e019c030821f2276359c6b58bed0796175c6b28ef308a144ee37880af00ce17742289105a20a3b4466583d11de63b12882c3cd079e44647648ef39b7a3ca26afccf707a233a267ccd5f19f2441489d8ef2a24f072415d4ef3879a0f3c88c85011de544666c08cea9de70f3c1e6802d0c9a36f427b8ef499f3441489d8d5f09ee33e272cd127089936f60578417223211325fdc0b900ce019472c8dbd0066090c5fd870099f3140401680af00ce3be467c83d1227a3bca6afd105227613dc6af51438b1a19321dbc25b036a090c0b18089076e1a2480281f2a283019c0308c0117f20f2c5fa513f8f7e1de413c873e9b03008c00b86130c220eba6afc0af00ce01846c58d6d1b0e0f2c6c08219227e1924331865f043e1de422687bf1abe106413c82570e7d44fe03080671b0e362c1e58d810eca3014057913d98a6193420b844ca27713f48825137803e005c30a9136a273423400f80171c4a045a89bc613022d1bc60578061004630b4103c2070de144d605785d5081a1132899c6110d4944c62f282b6a20b1ec42739104a25f3ce40d8512d8cc24382890cf3922394416882912109d144ae0178f86a253176432650f9a1f200341df47198c6a1c62893c55f0759449630c8650a2470fac2bf512189221f02270c4c309c1447e0ab8479096144760ae81b0a0f70dbc1ed47e1832a41ea3adc45708dd1d0e3a1875b03921f8288dc1c90a59446601180170b1614c41d6406f8026000c0375117872211d288ac5630f7d444e01180170a620eba888c0e508e9443e3d884850f05442638a87b109261e0a882c06122124412886c61f221716743285109815e138a362c6c503ed441e856864ca20b1d9430780af08a23fa4856c0af2159440e057910198a6114287fced30a7a3b7287ec3331ec91c2e38e870aa1f716440f28fd39fa60b0a857c0af215d43e612d8cee8ccf199c0f950f7854e0caa87ac36b07960ee2879c1b521e3098c0f950ef88f6045a876c43f079143ae0a381b0a1d3104c1b983f4a1cf097c05b8fe282d712d40b550e5831a02523a6c3810c1904f609e90208e53033c0984711874e013c29a470fa0420bba385c70b0e2203a4387471d8e9a1c7407287288e9b038406f874ca1c7020c0c450e18c86193286fc627060218f286ec39121b7141c29350d985ea3daa86bc38f0a4d43562f08630a1a743242f3856aa1a30fac20f50cf8a0a149a866c4fb08f5432e15280fb0591432626984b8a18f0ccc1a950c586ce430e13b85c4a1833b346b783cd1da942fe6a88e7d079a39fa85ec1d7059542ee32e84a30c7942e614d831ca16f072412250b5853642ce19c831ca1630dbc33550af8b9e1142856c5d508a142ae1c98526a153039415b50a78c3a18c2851c2952145429614a82b6a147037c15b50a18392401a84fc4871e4d42762449086a137035c0c9509981d20ada84bc193212b035c15b509387ae15c22a0c5410c1942462838528a11f115c2698f12a11b1854326508b89a612ea844c02f00da405c380508788ae11c2842cdf71c9606046e54fa19f420472841c04d013142062d08f7ca0ff06fc0e0860ca0fb109c1b7853d077d41ee0608c84a0f301f421286fca0ef09840cf8fe2a0eb06d40e55073860e41c608182caa0df0c9c0ba506d8ace08e2208c4110c9941ae23c906989fa12a2833c43f078d41962ee906388621132830c1b7046d01160228f18a0bf115c25d505d8a0e14aa1a8c27906a1416e6d081391b19416609a813b1c25415e25a83daa0ab013c08b4bfb97f61a22829d017010930e601f8c38a0a309bc059504f88da126234ec3d108da01b434e80eca09b03440be4c8580b63212825c51b208718a4306503b819604c27f8c4371fe140e61938f5aa06f189c17b863ca06b020c20450338a0a17b2818c5050a5140be18682c4a05b03fc162502983ae0b0a813c107060e0b12812c65d0c99046e0628174822b046c00c8114a03b) (ReplayFast.packedGroup 6 0x1b562ec845082bb1a940ae80ec8d4b0004352813501da1b543528089079e18d236ac7c1062e1c52352c0010d4a04dc07680d700ca018c38a86d5034e1de418b87c109161e7c23e85fd0c160d4c19682ef06661d8236ac7b109220c5c3e046a58d4a018460086fb0112000405786d508a21bac33091068dd7018404480010d4a1b540d780af08961bac68a817f07fe1bdc2718d8a8def000401b80bd0b521de43518ff3010e02dc1ab46eb80c2300437d8bd68dab02f4030801f002e139c27b8d8b033a10a42d487150d56068c36a872d09b212cc0bb8d47030212d468a8d890d7b103c04b46a580c2300437d80ed0002035c09986bd1afe1bac0d8850109021e7c1c683910f1e1a943da46eb81ae0d8c88384810e151af6099806118021bec6de8f291b7a02bc35e40ed8002018407686eb0dee04d409b8d6a8def1bac044806300c234c41e78e1a8dd703b409980610d26018c37b8c590dd51bde03080ed000204d45f681330d261bae057870909fa1af6897845089bb12840d440ed80c203b45f684dc81db03b405c80b501120f3403086930d7a3a6c6588dbe8d7b03b405a8089079a0f3c05785dd089a114435e841909fa3b2235ec4fd1b9503b6000803100d603b46c0806109bb1a4c05786bd00c2000406b806309b916a60ce811e81db02241e683cf1d9213f404483cd00ca39f434086d10cf21bdc05780ad00ce01840108451215e17042ee90c11d3610ac29e825f04fe16a4120906c811302bc03380610dd6022466580ed0d7b13f488040ed81da000403180670112386409a806101ae13760af8714811303b400080af00c6008c00b821f187e1af404490591cb2019c03086eb1962370405a803107fe137433d806a89bb02d403380631c22019473c8031003e3fcc043821902fe060472d8e4109ba328c83782d11d4d022635e8c3f000203b403380610dd632c40444d118046005c661c40b1e2e2fee7e683aa8113330c0578023002e396420583ff026a02e46c0803100ce0184375806b0cf219ec3508ff304322fec12d80891a2232866298f2e8113019c01080870112060438c8241194240e471b4d1180ce015c6ee8ddb033a41e2661c0b90062019c03086eb00c638b409d806b0cf61a047f986d1196236a466183ff0112090c10c8e069987018c03380651c1a096c0578023002e11341d685c10a6609fc1218e06996336045ebc0af05d91af661f8d8100ce01843758cf8810b090c0da825b17ae02141a786890d7a401483a81f105620b3418c40858486021208ec19d0239328603380631c0e39a405e8cb0987f03b461f800098ef08641644c3f843e019c03086eb01ae02bc63b8cf9198632842408c3f0baa11342c9913f0e17069c0d283050e1530fe650806700c21bac63b8f23187d32860338c77015e42b422885d9194133e6057870909fa44842284c778c2631dc6af4ca180ce0184375864c987f019c03086eb187e357c0578ca122521142650c06700c21bac7944c3f89fa447226ec067003e096c130906f1d4d03b603380610002359c033806101da36145fc86eb09ba44741b1910689bb018403380ed09fa361212ac4fd035503b6030806701da11a4236848b1afa0954889806100ce2fe4375864d06c606bc32d87c084ab03b4033806100c634dc09b87150346443a076c06100ce018c69b813701ae007c65f8c3f1a2203b46a2818d02ed03b6030806700c634dc09b80d7197e30fc6888483017a2fe437580af002e065408f86a30d5e03b404b80950b261cb43cf87ad090205948748d8302d6193426e8d8681db018403380631a6e04dc05e8195023e1a8c7ce86af187e3444057817f01da05a401f803d1afa35248748d83096a361c12a806100ce2fe437580af0c9a137627c84dc987f018403380631a6e02f467c8d45032a30fc6504cf9806e018403380631a6e02f40328d53003e05dc0be817f01da1a6c3508cb1064e35ca65fc4831f9a1e7a650c037030203b2361c58b1f1d01a6303847e800301a43618cbf015e1b0c228800100c21a4c5f68c5298c301e412d80b70d3113ee26880af00c2008c00f8641185a3de437f87ac87b313f41ec4001800200b4034806718c2328427d8cf91996193267cc4fb005a019c67c8c430c9933e60168157227132860348ca1197f05741ec4ca1800200b40338ccb2205318638480688e33090c044470989fa42b2000c0010d8713f40344001800204cc1e686c300d20f640168cc9220500061e68cf908521b0c03480af00ce019403080570e3206743848e7d18c2114485785dd21823a6c29e80b921f20002630c4830e2a12943df470999f201a436183cd0e32019438a81571bde087c3848df08e33120c0318e171bd618ec0ab87188d8701a4361863b09061efe31a87c08f731a6436a84d88e7f06d40f846f18b3a0ccc7be46c380c21a4c6c0806909fa440a1dbc3b71ace0f4476243b7879e0f2c6b242d3879a3b22034c0630d8600b468d82d3079a0f3c88c80691de638a2034ccf905a61bc4361802d0f72346c1e683cf18c206741e783cd223200b4057805718a611343df83ff0e7e32fc05c870900d2086473782ed076e3762630d119015e019468c8e8e85a71bc436187b91a3600b4057806700ca0b4c7498ca107a2346474642d38d86346c016806700c60b4c6308e2d07a23bcc71342d38de2)) (q (ReplayFast.packedGroup 6 0x1cbe1f38fef07a630443a4872f18d306dc29a84130bb5304667e89a894db314453c478180ae13242fa8753135a29b43c0864118223c8c5584c11956219746084c4d87ce1d2444381b70a6a104c625c28904ad30f61e0854e98232dec7088b9094db17d47f749cb866231424b1c7b11605221e11f80ad00551e0653b83310f011e2e074909e8f03314453b47538992119430385f508aa1904116864d0ea61e0432f865b0f151fa67848b668f170f9c1e9878b0f811f9e67e8f8917991f067848b908f0308b4114878107c60f9c1e987c10f171f943a4878b00551f9667e8f8917091f063de80b28f7f121457447818cb20f9c1e9878100561d243df8cfd16721e165bb8b870f0a22aa3dfcb3d16f62e444578785890e03a4238478180021e0400087850f821efa3d3ccfd0ade166c4e54753899208b42328607135a0f9c1e98cfd0e5e26a43a4c3a503ce14d2397c7490055015e1e9816100ae1cbc331865f0cb61f943f387a714da1e8c3a947e787a6258a3f2c3e30e5e197c32d83d31c121f943c5cf8900021e2a3f2cf090fd11e8e07485710eaf17a415b472f8eae1cbc60b8c110c820f4c0b083e3089231a42dd87a30c991e9e78487328f4718443f28cfd0f4e1e8c0748a6c8fcb221c3d180e91c0d1e8e6258c3d0c9e3132397c6410c9a1d5c1f183d31c12005c60884490b7618443d180650be617bc033854f0c221f7439787e70fca03a42ce8c4c8eaf05841e98757197211244b1c71d1b563e247e289629bd716747be4cb987a6190479185f707c61d5c63485ef19723174177861102c20c8c6f5475787c619041e9864d0eae3822713c1c305752ed667e8f8917691b567848bbe80af1b5402b4e1381d20aea4e7cf891a2a273a36ac3e30da938462438f3e8e9300043a44e0f99fa3e245ad4dbf890a121c58247dd99fa3e243ee47c1890e1f026c5c39120b9310e4d08f89133d176e2ed853304ad31060ed8256910b185c4c08f7113a51e9e41288848e672094549472f8e5e33f439947a38f4e33f43d14c3381d2060a611c48512ed305e00c81749823031408c4889890a121c57647a9890a20ca194c0e908e9015e1f1805706511d4e44488868e430c8c38ecd8b12dd1c16198900e865336fc0aec2672089015e20783e30c8209040b98329064e193470486110bde183c1e983ff002e018c032811905de102c3a9815d00ce019403080570e421ea438e80e900021c123d4cc4b187a31046198c4317b2067c01d8261085202d40b1472180ca018c6118c0d1822305c07482d10e4105763d4815d1e7d1c16032806300c21c143908bf117ca0b445ee47578c221d4e3a98cfd0ead36fe0d78c691b7d38364df8cfd1381382611480b294db20947c48a6c98d309bc634906e9c0f20945354df1933633f44cf4def8ac219926f5c961202225526ecc4711b8317ac15b4889904a3e244444887904a221a2ddc2710b7536fe1b38dbd862206aa6d5cf8912e10c8e2b885e90a0e0c8c4af4da98ae2141c4e64d8b9f8a25826c4cf3f1b0136162428487130936064ea8f8913a533e624384891019300e0618c0289f713ec67c4d7f80f2439a6bec38f219d357e02e9076824b0674092471980721c62630c05d18c134462cd90d282d706640b54c83806641d263ec26901651c1e02f87068e0b00bc3824c79862a42ea380c0b50e0131be03d863f0c8201f463e8f4d18f23ffc637903d190618042fc8d1089f7018432080af09f613943b24d5b8b063e0a6a9c0ff21b135261368f109a8f34ac04c4d3d809607aa69dc3f907ee117469ac37308fd34b61fc83f700520dfc7a7823c9a57006c00e8d29847202c41fb4d278a7a01ba25fc5e7097d34960b884ca9a3b01ec4124d1b8882346613880b29a2b142c2b84d118a7a153c3dd4cbf839214a23a0c7410e9532c61c984068e8338043a047db81ae0aea3cdc1710e591d0603e87410b0616242c787978f323e243cd47418e821e5c2c585850fbe1f6c62fc07d1f111d067ef87410b0e164c62f47418e7a16143a04c67854e0b9a3a0cd5b0e81317e6ad87988e9738043a54759893e18f23aac47b0bfa18f23a5c74b0b1e16143ac8d5b0ea9316630582ea987f0a8419543bd86d60ef2333c43b04e215ec2dc406f80de199a5ebc39320b92cbe1c99034965b18a41e247b5a06214a42838b2c8f6316742cd8afe8497092c38147ad96c60e4c59746f7805e1bda3cfcfa502451e3e0a58c1c8ec306d413081f08e5b1174264471598ae3a72385c54721d906f60de8f588def02d4829806a81a7034c262817c89c310e427046c78b0a147c1f4857e8b6f197c8a145b58b6a02c42db46a58b3a194a1ecc6750d8105763cf84870f6103b614a85ec811314f48784001815e0194031806100020224076815d0d8e0f6435283cf00620f347078e291962087c6d58e13016a1bdc22590af07fe38d429e82191c121c647f690f28def0f640ae808900021a941e78063079a38a46de8c6700c21b1c79446a580c6018436380d717ba34ec1e58d351a2236f469c91150d4a34f437b87c10e13196c32646f780c6018469d801f0916125c65f87150f5a12d40d181771a591a96031806117ba1b1c27a43d980c601840ae86c701da022427e83d917ba33e21ecc3cd07b2018c03086c722050f660318d8118bd05760ae86a507b203b2375c18d012d) (ReplayFast.packedGroup 6 0xc8e30981c1036e41fc7c68e0d0f4e22120abc65b02ad076623d847f09460576062811082af0f8c228406588ba132403280c5081611fa032c6410c2611742648017182e05841f383d3110e07040db907f1f1a185c3c3865f0cb20c8c0328cfd02ae3c245db415799fa055c7b8815c82af20940ec40658e660194412815686470f4c19189ac8f0f184c7f7415d904a296a0abcfbd150d01964128a5c80c712445bd401787c6190430983d302e205cc193864d1c12117400b815d00ca018c2ed83a108f611fc241811102ae0b943afc71d00023c1c3af471d80021e322edc5db19fa00043c345db80021e220aec0170cb205741d0847b08fe128c088415d8fba1ef203bc28d088a103c12b8f0f02b9015e02b83d310e6389c2ed8077167a3e2459f407781260c540be819312be05440a781a303420f4c38e8077137218b43328bb50c221a4c32649b987a626e45348f891a2a31a45e08553177529a67c48b729373024c749495fa0aa045c12b801b20290c560128027047e02c41fe40779e12258418a895f00ee2a4c4e58aca80ef024c38489b902c201da4dcc1931e8e3ed43b287c90c9e1a9a4afca691fd90c560d2896118ba3d341e98e2d0126257c18a89b91eea2efa4dcc65d0c4a3d742a7431588ae26e418a8f7493732a1c5d98bb9052e141430f85ec862b1cbc2fc84ef0cba120c244863d062a213a4afca81104a05840c980d701b120260b088248e3b0f4c4af8a6b1972024c4dc81a50e3a05844044a6b87a626b453585611b0129ae1e987a69387009c00e811692bf0f4c74d895f1f12270a4fbcda913a5176e02b8e2710e6024c1e98fdf089227dc53b855f14d6176c4e58c3c94d729ac5a34a7787a6256c4b489991be2265c19884d30aba3dbc4d149f780ae21cc713844913ee29dc2af83d30c322a1453c4a778abe0f4c22489f71fbe29dc67e856318d22eda53bc3d3173233f453b855d0aa234545d54a7792c20f4c53b8a7d15160cc46738557204b16845cf4b999582157467e8ab893ef26b41e9902513ee38445cc50259fbe3fb41e9856318d22efa7f6ca8113962af27efc093051a111412b83fd004e068482a8fc382fa064a713c0571c4d3e6e2438b769d2722e42b885e9097e058484b4e2d81263102713c2291f852246011889097470cb432a47098c1e1c22542cc6919fa11245bb4a7987a633f47cd8b9494ef33f45d24a6b94d611245a84a6b897a43240b085eb212d29a61e989f798d22dea4e1cc691385230e31083330ca520260c980d7034627dc40448bb870a436a45bc6431c59224605783fc90e7015c71383d310e6224445b88bb11863e2445848c39f123f7c53c48bb87a63e2445d8a83139e2d2245cccfd1f122e8a45bce2710e622dc4578fdf14ed22de02b8e27117221ca448c3d30abe29ac67e88b7112229a47ef889c9123157c53583d319fa22dc5428d151186155c44888c71687122c79f4a8587a633f47f683d318d2112454248b7968622dc4e78a7c94d722e47498a6b11423f7e0b288249d2722e42b18e931e12232a749c3d31fda3c2454948b9950222e45a389cf81d203624b0c43b04e23a4a25fc4bf0ae121ce02b8e2710e6157c1e989610aaa273a4b0cfdf0c2225844dc8e9b02ca1c7403b8f2292bf3e244dd487387a637c44398cfd0646257c4da816510dd21ce4b089b910e63fb60b28cf49d2708fc01483fc9c4f389c7498f091fd9403e2458ae8a013121c5bd4fed87a62e4c7c48b909fd30cb43294fdf90ea3e244394fa785d23e96065817692ab0ccc4aa4fa38bd611c27c1c5710bc218ba779cf0712a92ed67798bb48dab1b547088f7598d22eba7acd1310c613c3e1fe802320a13a4e7878e929e2305841954f0f8cb619740d74ef39f1233f46348ba29d4f31a45d64e9d88ae11ca620c28918813a6e4e0899f18d226e2311c505052a188a73cce7916c93a4e30790e09d1b183c321860d0656189c1a54e798b3a2d7a580c59b0b422c02734c59b0b422eea5b0c59b0b422d8272dc4d316691ea624487a89cb3124456c4e3589a62db2716c61118a5389e02b87809c1f134c87e4c6988ae4322626c0e90311310e2698f64987b2a9c67e8aa49517183c7f44a6d88ae422a3c0c229088a41223bcc661051a057610c836680af057402b4751836e079c443435599fa3e2454541d999fa2a320aec3e707c6024c1aa81d903261324232815d04ae06dc027888683b30d541f183e702de024c0ec815d04ad07660db81d9110d1cbe307902486ab024c1f183e702e208b47d384c901ae03243058f0f06560cb41af872f0ea2389c12b827706a91d4e1c2847286ab0d543bc472f805631f402782568bb733f4534405787a6015c26485f50bfa181c23287530bb61cbc6218a6d0f020f8c2dd8c5d07ce0f4c1e0854f1f1234545b04a6d87a631347078b3c8e5f0f9c32083d31e721cbc5368fef187a1d246348886987b33f459c4a6d8c823ce43c0ca6b13962a9a397c3d312b6267c4b483311be215442ae899d134616847ba45db80ae1d4c62e84c908ca181c2fe85f508aa0f8c1f383d30f021cbc2ed85bb187a31347c48a6d15660cc453c4e078b36449261eccfd187a1e167c48d151789176e1f386410f0a1d2444381b70a6a104c2ed864c8f0b0f4c7f7865f0cb233f43c2472f87a61cbc65c4dab836e14d265ccf89135d)))) (q (q (q (ReplayFast.packedGroup 6 0xf4c0df87dd115e162c2c4858d10ce263c07491271245219e59389c9110e24ea3eec56f0b1216342c581bf0fba0f4c53b47dd910a1f74433888781063132442c8670fba15bc2c6858b037e221c2c4858b112a0f4c4428a5b0aae2262442c885112d221e3ee88670ade162c2c489cd07a634544be861911f521be1c9840290cf1f9c2b7858d0b1606fc3ee886f0b12219c48288870aae24f2443c0e90c322272437c3d310de221c46a4907854e0cf431382fd037a0b9a46ac58b0b1a2214483486f8b12163468a89388fbb23542b7858d0b1606fc1e98cfd0b1616244c5886f0106162c2c4898b07a61f7246ac56f0b1a0f4c2c48cfd11a9244e31382fd05cd15be2af85630add24464888f950b42244a4e3cbeb1431176e14783668adf176c2b78995167a242c784898716b91e8e1f187a28adf157c2b748bd8c520baa316c48b15c515be2b786430c5a2a2c5c8462d8ade0f4c67e864315162e1a2b7c62d0ade0f8c2ed88bd08921e8c70888be917b18b42b785db08920f8c1e98cfd117a1e8e0b884c90c161e2e195826f04720084828462d8ade176c31687a30f162a044e389cd8392384a4e3c563128125fe0de8c668f171e2c2248b7a8f4715bc31683d30f4518b64d683d30c5a271c7ca897f21ba155c4c2497f8b4243744bf49c79c2211244d3462d87a634544e38a0b0c5a11244e64aa583fe1ae24e6c9cd1c2226fa543c1c905692a160e48c8c9503158c5e54a7d8aae2d5a489c5571225261e0e4909092eb25d44c343b3852a0eca53cc1c917d529de67e88aa94b722540e491270c6a11b482e474d86fe1d324dccd15127d25f65958557164923ee074862f0576122c0e48ad2913b18bc15b848b0bd611cc1c988fa8fbb101c1c6897c837f26e46958d47037a34b40b880b107da06ec26481931ec206fc2fe8117027a05440d082eb069515be2ed855f0ade1f7459e83d314ee198452d8cfd113929de1e98cfd113a2a94696817101620d4c1968f608fbb15bc2ed855f14f229dc1e987dc94f30f4c2af856f1be129de48a8b0d14d329a45ac47dd99fa1f7252dc17121c217d426448bd9c2222f2505c55713991e9e153833d06551e063148c668adf176c2af8d47037a1e041e985630f4e296c2b788cb16622f2c0b881930726132406b845508e515be67e85710ade231c281850b0b2e05c45058bc694d7068c08b4a5b8abe296c31a4a0b8a9e17f426447a78bb6282c2b1855f07a61e9c5358941166229a45e54a6b81d2190c1e98a8b19fa24f48718b2a8f4f27dc4c78cfd0aae1e9a534c1c914bb020c1244a0b8abe282c0748f2714b7122c1e9900f19fa2b92505c3d31822403c79f49b9804a009c694498f91ae27244c783931337020c20349759336141c86b897492bf429451d48b987262246074878c910f141c85548858b423e522edc55f0bb521ce32f90e0907311940b984c88fcf0f4c67e47e5a14a282a3eec5711a2a17845ab85570c622d723dec1c30a591e9e4e48d15138d1e366e084728bb70f4c21785db1c111e261c9846e8f0b190c153904a8f030de421b83f68e670ccc32a46879e0e253a26ecdaf1b72193c6db406580f601e47284017802e019426e8017035d01de2a78564802f005c031807700ca1ccc18a868712c231747a683d309061e243c0854f0c2e18bc3f3478199fa1e123a8c42f08a11a3e312854e8d0f07041c0888680ef198403b4065802e01941aac45f1f510196205847a80c7005c03188910e6608b4049822700ca10bc782847f0202184c321864d219a114454584ae844f3c1423d847d06e603e4015406586e611e4015816d0325018e116801711221ccc78286130c86193403183a1219a005c031822706aa01943434227845a22443998f0507421d4423d40658d1e190c397801700ca018c1aa822d11221ccc78283a108fe11ec2418613044e190c39783d31f122e4a347c0170f02018a113c4af0d1e03d4192802b0702089a3c0c643045a22443998f05074211ec241872f0f010d56309815d8c86314a031c06306aa0572343c6130c861a1a0aec3d30fc9018e11680170c86018c384815d0f13120c3c0c6351721057644887331e0a184c23d847d06e600ac07a8f2480c71e04031801702b91a3e782832b055e1a3c015415d890605723c0c0630ea3184c32186370c99018e032822d002e22443998f0508f611f41b9802b01ea1d44031815d9e7e05723a8c2af0452190c3978e8d0ab63d7a399c01d1f511c8601581111a691a3e1b9815308fd0d5600b8780844f3424306415d975e3f445df40639722018c57b84951071019611680171122057478280170c26190c3268065044d0c8e23d847d06e61a3a113c1af02ee13fc062847c82bb00640bb406582c2005c1e9878102ee031423f83a10826019425f88b880cb05dc062847f070a184c3218ca904ae070c2968b82802f11741f383e30992005c820806502de055c44382270165055e1d18efe80cb1174264801707ce305c03283a108fe03144438751038214d2032c15708ba132400b815d00ca05841e9832308ba132400b81748647031423e8483064620941aa43239e7e1cca0ecc2f905c9057622e84c9002e305c20581d882af019422e84c9002e305c0b083e70c820f4c3c381570646198c39083a108f611fc250815c8647305c1e98323110e031423e84831b11) (ReplayFast.packedGroup 6 0x3cdc5784b659e2212ea5acc3d71a292c362c48a8a954b18a45524af196f622dc5be8aa78b36170a53ec3d71f11271e2ce85c28fd33c2459145538fd22d5c2b08552917f230c509455386aa1fa42a983d3111a3c245a548a18c22163c8704553912e22842a98b4e91430f4c68a489d865a015a44bcf0916a9223686485e70ae121fe7848b748fd3005c3cd87e907f222741fd47e98742163c811893880af189c153832b037a05b402b45c789462ed2202c59b0ad6178432943559246005c1aa84050b8e1fa4446889717060724450887f01d20ae414a8a269143241c45080e9182e0ae42438fa2914338444654897802e10145c18b8f156222560e48efa911b24d445f89cd17651fa65b2891516b2072444689c7120e1fa2446cf03154d221e0c98d4707c602ca434c2950fcb0ae4124807f2135171e1aa8b3d10d2171c1bf8f4f080a0f4c3f288870726225a434c7a307a60d542028b7b167a1f94443839118d22bc23f2c40507a622541e9911b110d171e0df83fa880b29f41aa801707a62dec60888a1171e38441e985c7115e03a443489070fca101449145c78b8e03a444648c9865a43da446c1891246020c58b48699282101459845c790d2223446582790b8e16742a988c89143245458688a1080b020c2024c118b1e3c243218c110e5e2e42608c0171e122e3c5c8855315622e244918b998b3a171613c85c494fb0d5453e8b578f4606fa53ec01706aa2dec78483d314fa2d5c7ba855317312d5e5b3855316ad2e665ab8c6916e12d5e5a38bbb16bd29f67538b64918b0724818487f97d621fa1aac3550f36117426481611e1230445ab8385118a2e6453e48c590d2446c4624c179282449c5e5497f867a25fa608c3d316ae0e141d08403162d2d5e1aa879b08ba13240b08b5708fd0d56608838506aa0f4c60b8c3d125e446c5d04c3da192179c5c18923039214aa60bc385126a446c5d94c1196f6304423d8b7109063f42608c3d316e21154864435586aa0e841b983fa9777134c886435596f62dc41aa847f01ae0f4c6e090c8977324bc5d08a7914652ede2698654802f005c2b187c0976b04042404b998306035c06f8fcd0946213a5cac58d21c12d5e06b8183115d2c764a08ad394f2291a540c49115d129f65e5911b128129a60e4892c802f158c00b405785de319c1819020802f005c02b87dc92fb07244be40579e12015c4d849b991e6383c473451d946e29e449940638c521474306405780ae162c7848a6900c60f4c4c38559137129de2698b7e94d33c242af8b868403181c2fe820094173d4419549f78b1644b2437c5eb12f90806100854e802f015c30983d308ba1e6c2648161002e44b42c6858b1e1221bc43b899314162362437cf0900ae005c309912d0b121e6c1e9886f19fa231a437cf0900ae005c43789f70c2644b42c6858b12120f4c5f0890093ef015c00b8f09130e21ba4bec2b912fa14aa4e4c38508fd21be309912d0b1616242c6893d1656020c59583d308091c8606f818686470dcc02883ac8047035c85240178abe015c3cd8017064627dc534802310de1174264844902c2272449b81c908ba1c824e4c18301ae11f441cc48309dd008e02b879b002e0c8c4fb886f14d2005c19183d300462a744798083080e0e3c54c402380ae11743cd88390992008c534801706460f4c4e489371646020c203838f15f5272622e84c902c22722534c323170d296e06f818293ef0f4c4fb48ab870a4172390d05d12fa0aea191c0570f360c8c39088aa8647015c22e832309911c8622e8f93117611ea191c1610306035c7c9847c804710bc1fb80290046007439084a10645282e0418407030e25f61c280d708fd005e4be858d00ae1e6c00b498b838642424bec58d00ae184c439845d099205843cd83d312fa262c67e8ac6931711741e9898b141627248638880941733f45db49c98306035c23e848309d62e1c7ca89bf8c9e0d4a4c5c61308ba190c1e982a71315263e68a8bbc931733f468a8571178e140c821497d80ae186441c845d0c5e120c23d8fcd06e601441fb822d037525d622e8053009e11fa488c1611eed015e2b180570fd2158c488493b8c1e190c15386270c1924e636a82389223157c48880571e120f4c7ca85a10ab22d8a488c0571e122d72482cf070392238a2b7c45716e9015e2b780570b161f7247dc3930eb5225e5908c69163903b628380ed11c1015e2b180570ade225a36ac5171b55015e2b7805707a61b5246ac48511a9015e2b1856f00ae225e217889691ab0e44237486f90d6261c46348678b421e0630f865080af157c02b446b871a12143ad42b383fe1e0202bc0570ade0f4c437846b056633f443342b388ae186446a85071eb20acc79f48d59f363cfa235c3d308d624cc4c3886688d7186446a85071eb23cfc23582b38bda11b4159905c91ab38445ca486f90de31a467e89be90df26cc70889bc80af15bc02b83d31e1223545db886f1645235646a8c6910de2c7a46acba5211e2caa44ec0b1005208e244bc44907f122564978c691269221e5d08c69176522161c9847290cf2edc6348ba48fbb10bc1fc456f8fba15bc2c585890b1a06fc4338885161a22845348914910b3c24433856f0fba16241e98885130e16242c683d312222462442cb5d1a2a29f2433c56f0b161f742c48975133d1f762b7858b0b1a)) (q (ReplayFast.packedGroup 6 0xc9431689450caa188446e494589a6246a192c8cf13023d9c0e481c5055a07ac4a283251cd925162698beb143d233e7b3860f119e0a9c31387d50b8e22ec4d648cf9ece37043218a0114720cb419582ad0472099c1388945119e25524a2c96f128a11644b84a399ece25346e08654929b18844a647e583921f92516c101094611f2148c2a70c4e0c0c02b8703068606f414882eb02860892504c4d3108d255e2698aaa919f0ccc46789570b3609e475c4a018b162a2a316c62d13ff05c44c785fd0c16119450581b1003606f475381c5060604f417547e78fce132a0dfc171037e132a4c7c171189a3d3a4c2c3030c79260607e808f032525ee0b881c4929712ec2f582b49293055c1cd8d28928f072449cc2b511fb17a429448c98a0e15b245fc5630b29223650088fd14f2260242fc3910eb5217607290a48fb307245eb47d58c86282c012802908ce41fa359c01b004a1aca3e7c2a1061222fa06ec7cf15b1020604080dc8ea71f54571408181020a840b88703059203fc4f58c3f06b606c2338cc770589154622b82c90a6a035c3a9446b85e60b12095c30b205902be183902c815b10e41fc40818ac202041508f7b0ac202bc578846b166e11ac2b0812b015a2efc5908af720122f6a095caef16862e72056c46b15e2158404082a1025602b45a18b22815b2d0c1eb8a7d015a263a095cad10fb2162409581611cb111ae5788561010211ac338855115ba3ef45b3455190be15441eb8fbd161d15466888d151f7a2d8c2a88b6888d7158442e8dbf08d63cfc5d7446b9b7e3cfc582846b166121762b0888d10ba121479f8b748dbf3e7436f488d8ac2223245fc70305852236269888d090a13aa446d08f1c222b5a338cb4b15b6124478386711aa6284a42fcc17159d21767088af28fb32bdc5688a7d15f11f5624688488f9f124c41d46b3822e3a9a343c04d032519c656d8b71107915a6550859b117d116e2cd88c2838b406419540eb8c3e2b9a06ec56115e202042af8171038a1e9c07584d101ba13b45df8bc11476116631084078b36194206ecaf1010203ac26884ed010205c4578855f038a1e9c06e840701d6134470386190c5e123c0d0885c880f28e4783848f0342217a06ec08115e2157c5a88b5301ba03aa0e2c1c515e2020407584d109d9100e1a58f60838b3c245618af10102157c5e08bbf02e203ac268859b21fa195c4648a3a82cf10e41fb412b865609bc6f840eb82e22d5c26540dd8b36134489240ad8aa22f02040c0ad01022bc43d180dd132626144d18bdb1379037604080ad15e224e43d180dd0d0e03ac5ed8f07128d03ae783894881bb020457889390f463c1c4a54081927202b45788c1101ba38440958af3146e2ebc3e687cf12662c7c242838d052a11bc23a840909d2100c2f3845908b603ac040842509ae0ad40e2866d0ada169c7f1412b94da04ac235908f160904ae5988a0f111a18842698295025615a432840dd95e230440bf831b13fe28ec5918afb0fb21f5469a8b9d177e2ec414a838d0c423c4c2f683d7080e25ec0cc850f0a1a00dc06e81670d6619c24ffc9ff091640245688aef07ae29f468a8af90aa22bd24ffcf07141227fc5ed8a2c9823225c6088adb1f7a2d2a608cdb71d1924e60568db912712ec65918d35173a3c2c5df493995e23a4c1538c111d36282c00d802904620eac49c85891762115c75380d708e236fc2428ad714fa2c1a753c09903253a6e0b08a6d16e930465918afb177e0e346084e9396962d54746cb67182e2c3a72cc4571e1537c649c8239003600a41d54db995e236aa25fc3d7097d36de79f8491159e2b6c60b8adc9b570e9479f4d85873a14d25d8cbaf154e2ec26a3cb6721022d8a69acb9d08ae2d524bdc47316a91e8e3d18985138a12144d147a38f4622266c289948f4725ec2458998815b02b4316ccad0f4634921d2c62d111239645a040ad815e22841b180ad0a6618442c780af074a190c0d08ca91e3206f411248b7804208c4059435586aa18b659b862d16fd154e6dc8d34815f22842af8664815b2bc425380ad0b1e02bc28a855f0a6a36ac10c85531b6e37c44e2455389be269c6e08ed8815f22dc05740ad95e222dc6d58d47015a0d564448d81168102b626f88b71b5602b401388a10cca163c28a8535003a086457881171a8e129c1af8e9b07a6154c1aa8e931d1a2144688885a9d37107c0c6845101623d82749c4df07a63e0c1aa4e8d81ca37da056c58f1a12023c0564d47916e36ac45086650b1e02bc01385150a6a08641048e2d1a8e2dfa716c33d1c4f408417240af8b1e342404780af0daa34d2057c0af08a102b649c80ad046234d26d5cdab11411e0e00087829c1f040484181929c1b25dc24889b09c13142c2cc856c9be325dc24988029b83134c4d24991932226ec60b89d09b7302b411c4db7934e12544014dab834219926d4c4af09013626694832a9b03125424888329a8f34ac65c4d359a5200ac696c16d141534ae424849715c530466088b9c9a530ab4157802a997332e43174d099f52107a673c267047132e630e8a2095e32bc4646c45d0f3605c4626c4cd0872138a61ec37307ed305e1eb888c98232c8c1eb8402976b0f5c6884b71892613ba586cf3f09222b82578caf11e122c345b88aa70ac22ec2586c6430aa22c345d58baf1767142c2d0856c95e3) (ReplayFast.packedGroup 6 0x195630c81c90caa0cb419582b510830584414c5eb0975154e24181c90576417406b855290273c1c46e40af8fce02bc1488e0c8fcf3cfc26b47e585f225fa374c2f90bb719842ed46718ce2323458684d68ce3135c30c86710dd218bc2438b348dd3135c3748f3f0f9f121c48546e9839205c447e87e48ce302bc4d284d7015e05c4195832d1ede13443f389ac8c67072415d82b501ae17a42d2c40708fd135e26b81bf052202bc4d884d30b4a058449384bb039211542f3886e8b4b0cac1968655124e17943f24553870a120226bc1bf052232345ba40af892a06fc70880ae89ab073c0ee8552892b04343384395861607740e78f05064b12bc23e4249839e077401540af837e09240578325072a21043198a18872b09244c58f4a871723bc3814249849206fc1c58d530f9e3cfa1c5cf3f092a20a440983330c322edc4914249837e18640b88703059203fc3e7862e837f06fc122c29101022e1a0dfc291037e24dc12489c5039242445df41bf837e0a4449341bf945a09240df82a70526182c543829113a625642838621131e40344de41bf837e28b4124829109aa09145d784d314da05843d3832b147e291a122c29102fe169c26b81c920ba0e541c5850719fa15b41d882450b4a02dc04386850dd23cdc1ed45a7852226c226ac1710f4e13544e98a47039221a226ac17106560cb44d887e519fa17941e98990837f0a4449381bf052228b412484d505260a9c5138a1514da058422b85070bda18843f2895889ab0a445c88291145a09240df84d502c229b44c389bc89ab0a4412481bf09a9135e60b8bd7039226f226ac32b065a2dd426986550bca1f944d841bf837e10f6305898e837f0a445c881711416006c195832d052228b4124843d037e3a9c26880d716360e4c32a85e308e510f614881710656282c010897b116e0f8c2668d2518ca10f446482010b422e32124c2a10c2a0a4412484d709aa35ec38181610b4e2f044fb8bb08b4f0a4446d8bbe89af0a441248bbf145a2b0c8638a3b09ae070c82e839115f50c9615080af0d1e2aea124ca2d04920a841928d7b10621c0a192c291145a092426a82a10b4e0a84057885b01ae0c922d3c305058913561508a38849328b412484d505420a445ba8a6d02c2169a418c16114d9169e38184d785e627aa26ac29102e230fc1968353156909261488acf049226e44994249852228b4515824915960ccc4ab4249959e05fc5688c3f02c2188456d833319fa19544188a6d00fa135c26a81c30f9a230c124824520ba2f5c2d38ad295b729b45604ad3816e00ec7f54ad1959e0cb44c5883185420b2406b80ff06a620c484e8ac0959f0a844bd486982e221a255dc2f1037a38b251fc32d1ec928e60b887031e9528b61488b40944f2b4c4e94a158a3a26f24ffca79141d2626374868492af0d4c565494d83ba0b22409c12b102520a609588289247284c7838495025620f2483c1c920ba11b415d4903930e242a443c48f10911f3e24a883a8c5b162c8704325a13a2dd2148c29101022ddc192829116f50c9619282910c5a2dac4b88b128d1f0094696462d8522190c50088c90b362df2201ca7914290c960b882910c1e0204201865d0f9e43844a6898f0b2a181c305832b14160cfc0de802101660f8c6928441087a1a3c192440382e20a44321898f13fe182c500832b141609bc20188b707c63494220843d04020c9673488c8852302043168b8301020a44483862d110e0c9471a8b6d0c86305c328859b162a28045c24887945a18b614888870c5a241c481892314f2289a481c9070c86255c46d8c17131228044818a79140926264928a791451255e483891b14f2287a4a6c171131e182c505845d0c8628040d086b28c5b05c44c7860b0522221c483862d1246289c0e488688c5b05c4195832d19fa2ecc46483d30b3634942688f650c5a155c51248878522190c4ab88871b82253450089ad1312219c2ab89b69313305c4c4494d920e253432889ad0b3626ba443c291120e255c4a68886945b02041488907064a255c443c98f0c16117423281a102e2282c010801b06560cfc1968117110e2646692898d89a219524abc29105420c243e788ef83160b12471d03b025a00941578a0a919f31e42fe8a2c8c5b3d9451442918c5a020414888cf16da2c5460b8b82919f0a4431688cf11c623bc4ab8c170ac62e3a4abc4d312062c5c43389871322155c4c648ef919e18b44ab88ef21fa287c5ff805692af2afc55e895710ce155c55d497187ae33f24aac0f7128b408448fc20905d523be2b1845891c73d9c0d848cf91c6233a476c5e30975238e78188db1245233e46d8ab0913b166c2b64489891203946ec47d581ca0aea203c3850a550a463218a010c5a0a444768925128a248c2cd90fd0cae227446e42918522058431686431402101c781845921fa2dcc25d8a290bc62e8c02b445989a62dca203c64314022acc4ab8aab09762ac42f1840685230a44040891f010218b43218a01052206c471a8aad0faa0c9422c8655066628fa3eac64314022ab430782a70c4e1f54080819300fe091c5c244599c6a0c9432a83330ca2166c52043258c42288a148c1b10c862804148862d09be06c4467864314020c94196832b0526116419987e511c6239446dc59b119111664ab87e511b623c422c88ee864b18b426f81b10102))) (q (q (ReplayFast.packedGroup 6 0x26bc781896a892b1f3c4c385a6855b0ab4427422780421254150808103461c74162830d1682214c11382ac8a3b1fec24688f6855b12345744227891a2a5c575845b13f5008604081a50c6a008202bc0010e7500862b480570c26020442f851d0cbe18b4010860b055a0a9c23e847b0202042c1c2856303d60c6473087430bda089c76b84070caa25040e489d28cab0f5c4de86551265101e0b884cc8043015c28e885f0ad21e2c5c889b10a0e204c203808103160cac50580210bc51e2e2b1851c8d1f090c37b451d910e2e4402b851d054e1a3c3c588870ad2217c455881310d215a4443868f0a3a0a9c02b878b1156204c3ed479b8bfa11ea3c5c08108ba05c450580290f351a3e443856910be015c347894113a6072415d82b501ae17a4203c40709011a3e04081a300ae15a4443851d10be0a9c3ec878b08fa17f434788bf064e064a45fc07f076223242cd89428f170204153818b08861e2a455c9d5137a29f44c9471d8316071228ec0570ad2217c443851d0c160a4c23e90951361147602b856910be221c38e870f12f626c428e81c502c2062c23e84551e162c6a38ec0810e3a068c18c88aa8e3b182c23d815707361c7469448ab8102068c4718e1b038a062c2408df707463c646b5813510a5221e42f80570102190c3848595110e2256305841708f5139626684e4910f020432d885f21be221a446c0811113196c86f48878102015c321870910be1654208c411038921be4e8896f1e06235a3cdc79b2026133242fc5690102015c24f89b11026216e8488b90896f165425b48138392249a3ecc8db13a91d6e0e1905c8e1f289c4a04411831610422f6c9090392264a2f1c44720a115a602b849585421252208c4170901015e31a8056872b0924161405780ae10441ca85e288070e4c2014395810217dc32f862d054e0a842b483950bda2c74283875b08ae1c3c1d988e68eb724cc3ec8b1e8e1f1d6c1c989fe8bc7015c20885e28bdb264c4e9897113790e5648c83951345178e04081a5054e0a8414985e30e1e17b42838b908bdb147414885530bd91c3e305808109ee3d3a2f1c97313a6275422d89588ad30a84157860b010205c47a784cd09b60fdc00e8a6b1d4d104620885688b4f26844b48f0311a1104620882a705421f3c2f1870f0b4e2ee2387c0810c861c24149860b02e2133420a90968bc70a844d645a788ae1c3a208c081034a020415382a1102610442f1885f0b4e21ba2f1c85b123607246c581c917d627f2208c5f70cb618b4321870905420abc2ff82930c1605c47a784cd07a6104420a819301ae068c27990550c7a087c443850721ba178c2b548878fae0e4444381c90571221e4c18f0312cd21be3ad839111ed217e42f897690b743744bc48138542242c2838cbf13291ff64a181c913a91f5e7ab8e6e8e1f11bc1c8888c8bc7166c47f405780ae15a42f186b3834a02022f1cb410bc62dd447d8b1a8bc702040b88a0b0bc6068c35945e38e060b0c17981c48ad3020432188bf0e11015e02b8b91010215a432f86430b1642344d88987124d15a646d8b928aa71884515405780ae154c59e885f15d1154e3218a0100ae236c2a9885f15d5154e3218a0108d7236c59f40578102069402b42458ab62d1202bc6431402091402b832d068611ac2a9891b06a22dca122c64312f628042a98245125e28cc5d6843d86660d42122c643140225ec2a9843d048a15a453c88c30b3624c22b4c8df112a28d2122c643140215a451a82450b33156c51845698c8628042a985690bc62dcc199901c8ad3190c500847101ae40bc22d89ba8aa72afc46d8abc887b190c500843d00ae0cb41a1846b169224341a88aa088d702040b88a0b004202cc1f184db1a4910f64bd8b490ad22d1a201c39115ad0e5653c8a1c8523115c5a042458b322322076c443016502be3058948810302bc0408b7701da02bc0408f3f09222b920dfc10d08d503b612280af815e0a4c150829101da2704543893481db0a44057860b01da0e540df848308fa11ec0808385080619543fe849711f1100e05782910542269a0dfc395052202bc1538cb881db154c3eb81bf052202bc153843d0806243c47089290c3a115c0764403920e100a2a9c1bf0a0e0a4405782a705420a4c4a889990c3a10f480689b2852302bc30582910aa6204c387848308fa0404540886309262c12387c0af0aa61c3c42d82a70526241415a485b8e1e154c1488941102602bc30586328e1f154c05782a105221c3c4e948138aa602bc15382a1037e1f5c24387cf933e286453c89148e1f0a9c7794655839241722d3c293150d154e2a983950a0e02bc15382930c16169c4be885b1025169e1ca80af05420a447068f3e8aa7154c1ca80af054e261c3e788128aa70e5405782a10522222479f443d887a02ba1cac291124e0e540df8507015e0a4c305897c872b02bc15085a6815f02bc5bd80af123a1c3c1ca86550aa63cfa434c8ab09011c3e14880af16fd1a3e34781bd0e1d1f9e1968b648faf18d40df4655852236ac0df4395815e0e544d344d580c600aa1cac3950caa043430c82c90c5e120c23e845f09a919c60b8832a8cab02bc4d3812b072a02bc32a8887166d195679f839489af0e6c23f4395815e0a444e280af052206fc08682c9058a1f5c1ca40af89ae1f9c057867109a6195442dc49111ed) (ReplayFast.packedGroup 6 0xccc19889e29cb32aa444780e912e51eb63d68bc69a4b02d4844489f80920462438c051023120460268d248feb1fd444f80e510e1203e40788109c6b0e3c81a48f5866623d2716c01b00520eba620c5911881345e21190b09a1b343425a8d1699bb1c1c66e816a8b4b11542f385a49c23075c3d44a8b8b1a2a2a034c3a100d227f2706c02708c6381e0ba84cc85330a6406d82b69be318442f985ef0c1e1594106854e8e03405c3804db993460e4c4c94281a0560a02090c0bd02410ad62f482b49a5b19cc379497d82e21e9a425cd2d12fa11b46dc80e51be2184442590d50a4d37c6307885280e301c460c8aa09b7f103c217844c9b73183c30a89b10c2a123c401497d9a5a183c309897d168136de10683669b5706d46c5c25b03e53626273844e9b0310646724d7b833624a269bcf0916fd34b6695860f0c2a3c246964d359a6a33a466483cf04462fd269ac3cb07a2332c1118bf89a5b068c4d8860f0c262d0407488b29a57183c30983a49a4f185430786130f46184443781c9170d3496308861317e533ee45280e510ed32fe18285da99730c4c68142ef96860bba46bc2eb11ae408265bc11b0999311e00d8c4698f302e480f4c2d874211ea611c3eb1a492ec602c805b00be34da284cbb1203d0e260208098839b014423d40058486004c00286c11fe619d438c81cd0a120e242934c1785e6327a2d5c5ab199d294e13081f493eb294c19c89f498233d6c11c89511ab607aa5ffc42b1a4d2fde138823e97d710c41e348ed89a623b43284be7804a04425edc0c102d12f5e83f8236978312cc0bb4bb98a662c525d8d02b04f92e8e017806c96e318744fd4b65885e30f25abc019004e0eb25a3c5870e112d0e0659020801b00340098a9096630dcc0b34b23983a08922f8c3eb0999167e2cf85f09643136c58fc42f098d2c762358cfb06cd2c5e08382ca962b014c0f54b13911a00ac07982c4961b038423a4afb821a3daa1c0c607099213341c0816695f31904545497988720fd237cc61512f1136626c81690d5e1be257bc63f0b0a1cba57ac59d1bd62bce19690c491833c244604af185e23daa577c2f1193d2b76029893495b716348964ad3846608a40404ad1831e05da55ec19d12512aee21490f49543108c1b783b8838308ec11b81c10afd1a76018869c95030d7c32645bb8af616ea53ec42f081e025c00e83f494d73a0c1688ebe8ae715cc1fb4a3f81ae3f1a51cc2ff05c928b6761853d1d79289e1e9857e9433070c8184a158c1217ec1754a099aa214f46b347618b2201a429a46b5836a1ad43b049ff812632da3a4c5930e9125862bd896093fb163c7c64719816e1c624eec58521a104f6061813c93af189c32d8303133d021605a808493a714f483e8fdd03e92746035800303e51f8603d87e0938b21cc04049c18c2626e62568cd09367010c78c499f894a18f24c8c0510755263e15282c4931737dc6b581351c35261e6a4854e93073a7c7308dcb17ce3a0a093c12705d525fe30485fb05d125f641d849715b1203e198880e82df34a40b747fb874e1fea424c45d08c205f20b7cf05109200aa08bc051022d03c60b780f1032525ee015816d1b110f5607883d4850b095c142823e92f30a7c825496f953e122c54b496b873e117c23f49699d763b2c3278ecc863f0cc418f4967995a132a07fc0ff0361255e133823a92a30a841624949819604b249ac373005524be0588236925302f408f4923851a095a48ec26f047d245661680aa920f0dfc1fa4905a0420baa47fca7716e923f6198835291f711940b788fb02ce133247dc4c709920fdc0b781ba90931f6407c816d21d603523a1c7431bf91ace359884891eb0cc44eb48ef86e22232471cd811a552386554833114dd235e17588d1819e183245fc5af046d22ae07b802a912b23e424388f4911b0a8c152802a8ff70e7c3fd4869855221a2443c04d17ed21be4808937090a2462434c2ab0055217e219844a8ff704343fd484994ae0ce44fc48139cb62cda3fdd0cb05920a8c01547db984626523eccf05005603e423e47cf9ad61bdc6e547a981fe0b2a3c5c33113b91d0e71181351aed1cee504884881bb1ea406e470f8c561832359c3330662279a32ac6270ad117b606380c90c19154e30c85528ad30aac173451d866237aa235c33f01650e2e1c582c2837f2cd4247884680af1acc04084491e1200842418057037e22345c841bf9e1200842418057037e223449341bf837e015c28e8655004106fe2358057054e06fa235c021010211ac2b48b91034617b2235cf090042015c23589270cab120c446446b80ae00842b4846a8bdb2cf4247884e88d711ac28ec9870fb111ae6a9851d08d6123c46d88508ad30084241888d00ad0ab61568b3c8a3b120c040851d0ad2249a2d3cb4110a6123457645698906020428e8b931e062ad228ec65b206d015e04084491e12015a24ac48b092e20ea208c90b091e1fea113d00f1679015e11380570e1e1044479894308b6239a208c70f0fb229e446d8a48815f103432640578042125428e848300ae104430580af08f51046040864308221c2228ec495004202040d1851d1215125604086430e12089c0108483092a15a444a871d09020e1488d886e8ad3120c04086430e12225428384830e3a3c5424044958102089c01084950ad2068c1564569930e)) (q (ReplayFast.packedGroup 6 0x15fc13885bc8ea7198c8464495892a20cc2478ad881bb03743a98b3691df167429f48a3844a21d6139820285ef0bdc64f486d861220fe16185ff0c79207e28290aa901f1614870400b8b06002a403c6f111cd019e03388ee8feb01444e183ae8f0f32ac1e0475b80360094089470b80a20b8a383c7f50e0e038407488068e0f20fc06f899c8df3198c87046e5860e0b0a362c78b153d1ade05f869c8d6b109482b46b180fa345a34cc5870e5d1a5e186902889ab0a7c37c84d48cdf16343c3466d9dfa07940f84667818a05da2efc049012d172e17b8f6a8b7332ac1e245458cbe0ef229cc78b13dd13ee2c2912289cb00a411b823d04e21b1a270c15513650ff618587a887bf40945d043bd8c7e40021ddc5af18e10df644682c886b30e8c23f42c7853e0bd408182c6868b075c60b43198b26095a102c29f15de0bc4102836685ab009c00e8110851b0a3407080e510e90a3645180df134109be137889b01be265a137c0e101ca21b2136c42f1f3109ae21c80b284d319241b3424b9316092c6f3813b1a61092e09c81371a4108762fe860b05d1085e1468366841f176c2b2420b8a32144c2b242018cba36dc48941f7854a03dc7df41f18b2214d20f1c0c1186105ae1c283d313fd053612b83850eb505260f1810f059105162c28593010104963248095083d034604783a3083d03363218e24814f031456840a1901e0ccc19c881e80df02f416886b4801f0d546fb400d811e25ea004c3e50b0a333a001c4f309c100060068d9d0862019c0009051014d00060378d9f00fa00346ce843100ce000c00081f0800700346ce853717d50006000800f029a364c12d85451a163a6c02c800915222a3c00182cd05a23e1c0508d8c814f3664218819f1b4613dc271406f801a396a000c6c50001003603780a7001901be0a68d93019a1514685800f04b6003474d806f079e36840048e691b1a06746d18433042d033629e8000801b0034000c0011b490036007814d1b26096c74d842b001902ee2e685ca8147102c22640a1826604b2005c5130a6900060058d950002365a039c5471e3e1c2c2dc856506fa160c29a40019d360002009c5cf086a14e2000c5451a16173c21a8c0d04e240fc2ef80670002367427d905b00e630645508d9f0cce15ec29b8b65077900260a48d9d0026363c00484290846368c6cf801f89863c72004c0bb1b46007c0688d93029236740518d8d014203341388da50a7a002410540cd9d360332068c26d0176368c00fc01f049d02ee4fa80bb1b2a05246ce80d11b4a14f413380a31b1a051409282cd05a20d146cc414581a2369405d8d950026363c0b6814504d23a320a2c0bb1b2a05246ce80d11b4a14f40518d8d033a028400f812505a23f2c6cc8d971b3e0d6438381a902661b92068c0bb1b2a09ac0b540bb81763a4a006c53d001902ee74d80a31b1a06740a48d9d0026363c0508027004a003429e8da5017601f46cf8271087615ec11f817307f902ee0518d8d014206746cb80131b1e034405d8c850cde04cc82d82cd05a218ec6cc835b18ee0c62006ccef001a0efa009c145003e02cc00984351b4905160a28013829a364c0518d8d002607dc6ca8e9b04020b44105c26f1b3107de1338013829236740a68d930a7a028c6c680bb003e07dc0098e9b024a02cc6ca82d1086610bc6cc8d971b46367c1ac8c2f19b9004e0a48d9d085605346c9853d014636340ca807b00b6028434b86991f2e1b9c0448013077d08060a48d9d0856028c6c68195014201ec0a68d930a7a2a3a0fbc1491b3a05346c9853d059a04960a48d9d0146363405d801f016610cc2178da3024a367a0f8d0511b3105262188c6a81530b440f840a38152028c0a2c2711b49028e05480a3019b099c6ca40a38146364c13680a88147009c0518e9b019a01740658d8f00f602847f180a90162009c1e08d9d0a7a0eec54782cd0291033605480b10196363c06780cd0142009c00f809f0332065c6d18d9918ca15141398da51a16364c0a28d9d17fe0f347368d9b10be102c2724145981e30342a140a9815236640a28d96815302a40b5c01f201502a600f8da5016610cc73740a38856293c6ce40a184b2028c6d28025014202a42a48202815302841058d9504ba0b52051c1f70143364c1308d9904b63654050801f18f902866c9825b1b2a09846cc82591f5a098c6d2843b1b3e10fc6ce836f0882368c00f825b1b2a09846cc80a90146028405d802700320c6c69483271b1e12d40b586b10d6e083c1ef8567049636440da866d00660872031c2a90402018a77fc26b20153bce0a38ffc94a70b443cf8a52843b087468545d38ba6114275cd07f047d3a6e05c8e9285ab0b546cc43bd877a366a749c5451a153a363278d989cdf193c6d146c58856109c6ce89e51b3d07de12f81f68417082c6cb41f7841a3652007cd950017087c6cb40098336016c16880091fc619bc802800f03ed0026004800b0d89234606688d0868b0d146cb46e58dc61b947a18f97023e003c0f94e6d879e13c46d04e69828e408210ec21d1b2d0b5616a8d969cb727946ce43bb8a7a10ac7f090050776004c0444b6588162d924facd93029b08446cb4149825e365c0a4814d1a160f3c6d045458446365a2a0c5450a8127ce1618f6b009e044a4f0c9e113e60ce452849e186660cc44f049e393ea) (ReplayFast.packedGroup 6 0xff27c9c39f05460bfa7c7c1df162d294685a8a50800304540004f8d8bda044a7c1c4611f053e1e0ef8c169f0707840e8802a9b370d041724b278b22366a103c2070155111622280b2964b2c945d98b269eff3dfc59d4e6d8c8639b27bfc48f10991ba619e86e89ef71cb421c8cb788ba32da16bc2d705d53dde782860c840f081c68f4f75808611fa16bc29f05ae408406182c485ff043c17f4f719ee211f423d839b181d3dc622f8f05181e0e8c24041cd839a11f2434c86905cd06e622e81b892eb10c43c344d5854e0cf47d387a685ff03ec01541278c5207fc17f81270c2a0b1c26a41278556049a0dcc6130c8225d40dc4f6f867a0be415942c783ba0b1a7b3c2a11e960c140ee870312a23d8606281129ebb0fa40924f5985420c148144c438672310a52fcb7114be2a647808a0295c70fcc2bf4ae195c2134c5714f57821a238c23e4f4f85122c8c6254f4d860a42f2525cb7115d927a67848aec8b6716c42d980b291eb23d44f488f50672292a405c80b199d3c9e83f823c9b2b27d43098d948c3b041c30e4b7196e218c278fcf0508f93c5614180b29e273f3423e84611f850eb67e6847d0902118422f817d075934260868950875b1a1c1d64c658c0e182c632475b8eb60b223c1c7831a11346e3c18d1a99f71e0c67d44658f061192471c78311c5303e3c18c0e98ff1e0c63f4ad18f062b4217ac78305e90df63c1837c8cdb1e0c336426b8f0609aa26ac78309a90eee3c183ba801b1e0c0064add8f062b7277fc7831dfd3bf63c18efc9e231e0c81f4f0f8f063f2a58ec78316392c4e3c18b1292f71e0c4bd416f8f0605ba49ac783126911ae3c1846a8fb31e0c3ec488d8f0622323fdc7830ff503b63c180ec8bc71e0c2f148698f0621a2124c783049134a63c18d289e0f1e0c828424f8f06093a059c783016500ae3c1802a9e0b1e0c7824eb185420c2c8144e9b932e203c02b4e93960e2a641a889009d1b18541de4e6f8b261cba736c6150d85261e28c89869cb718547864e3587ae3e52708c4b515c1383630785648e230e9c388847e9bd30c2c4f54de78882138a6e0cadf08062bf26d9c60d0d231e0c3484da581e60e563c183949b471e0c0e782490a3e33ea6d0c5870c99328e0c581a8814b02d4651901f014a3e826cfc39b08f522ae3c18109115523464689020931b0cb44c648f984c623e21cbc36b072d36761ae82e49b37079412b4d998b0a1d4a6c6cd8d0589365e3308e249b1f04346c74d95877a02026c9c10d08fd36462d088c89b1f3ac4305847e94d716447124a05821a12024fdc5970b890c6604983189393027c03648dd94d6386a43dc10d08fe182c162475f8c4a18f2343c0510d0d187618890271f62363c7b582a50906128c30e875f0491187618890bd204e182c26b81a11b1e128c30e887b165624f446389c9206921ee813860b09ae0c4485e81a11b1e128c459892715da38d458d461d862242f4813860b09ae06847b58d910c3a288c4fd8a0511ba38d443d4d919efe363e08390271b1b182c23e4d21841201da68cc57f04e22f5a1a6c0b10699261631389849a2f37044d3496f92de2ad2483c07900fa36ca260c4c10872241a685c57f18b93426782847e99f71904306846588ca118c0154bff8b363bba422c84512252c2e54a88fd1599016609a80588f3f35247c882e68153066c168879f01512b5656a8b0b07222c9247cc0b517fd121e245848711f133be6f5893e901727942a747f7851a1fdc074880a98ff0d1c69481c498fb198c1b3404b8096025263bcf4518152dfe1798f6a91c7182c22f846104923ac2249c8e310a62bb42498b7e98e3024c2c98d0898d7076c0f84c658f0e153a62ccc2d0c0e27f2622c0b719091b3638c86cd1fc92efe21a8450977b05948084a539a4604e46f4495b804e007408c48458b66333a406c21d04e62a3a402c0530a662fca400c07b096a10943dc426f84de20f407488048fdf20343f78800901b037c070895a8ff31fe467d80e101be268a3fcc8450ff203a4406432f865e3112441c19b14a5219e14b90a886530e441944821977a219c5df47ef9042220c07287ee904303a406f8820986315f43064c2f836a00140544c198c2631fa607c0f5020a00aa4f7c80f13dd02a613080a8981b0f9c70648fb804a23ea02bc52500ad008629280209807108c83d46018be61802337c6610cdd1a6631f869880c301848284bf7861638425a3c63f168d2e8e05a8ba297a3050c0d845bb887616ea55ec1371579248e2c68922966f06442ef4ad98316199a2d5c5810b550a162c6828493a7098c4e948fb803223ea1c5c2a10715169e00c8c02892b12542d34ad18afe10fc68c40a3885e028a548c2710af63812547c5fd18b118062fd86090c0216e2436c65d10d909de13b85c893eb163471249ef932e02024c2c4a3130927760db8bf69343127c23e4729a042275c09846958e521a5423e45118a2227f24cec1ff03b1265e2c990e08ceb184c7c742178cc2085a2e9c5d317a216845e945d38b3616745e742998b1e0f9c1ce841e80b301e402c80b5225507be21a85d2839702d4017806b0cf21a84339807900b2067421485a91f0e004409181ef077d00160da805d048600e403c86c1000a3fcc33a86690d7e0a640e542f585ea2c4c0818f6a93170fac65b84650226014402489dc9227))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6aa372c3050502030c147821512c60b0c165800b0bfe182463a801d0dca1594834886c8dcb08344f94281860a0a0457786e5054620b43308f24905b20b41408aef0dca223418289eb01863a3411288e903fb07f47a980b3069a09a27a8c65d0ab6228a746c0c3105a0a04372888d034e3d42140c0c3050219847464f538b6607f466783ef0165337629e8cdc9ea3114c0f786c68503069c14081df0aca20b406184531f363cc62d986c685030c14140426384e208da061c26301860c145804f25851e15644514d8580a23e32183c051075d098e131804501870c1c13180c30ac6125437d86151b09072e70d8ed10396372a6c2c5d51e490c1e13180c30ac612b2131c30704c6086c0a782ca84c70c1c0618661051e15641318aef05860a8c4514263818620b40eb80950412158c0d384a7074a0a3c1838133069e17042e782628397072c76c430f9d8238741688e84855b419c1c14227844e2e42061c34f0562030c15642f185e20c3a67dc47516cd0ab678482ac977f163c1ce8fd293a318541508cfa81873c24061467d8172096c13e86cf0cfa40144e84b8381da16525bdc98f053e276a35cc6290d712cf6218845093e73bfc527854e85af0a7c31482e7053e18a416b41e58596040c0f28097164d209e41390b510390c3e30a89f28503156c5f5865d034e20b4187845308a218f421785fd0bf217ec7cd82810705228e4518366861f0c3c10a815305950c3e32e836702a60c3c2e582d2961b011478c810f05952c067a382ca956311e4539c39b1fd90d66230847b08fa0e6c07d8359072929860da80051b15284e20b8e248f631ec457549fd8c3a06aa22cc45916f921e630483828c4b0bfc16240c390f206ac33180c30906125481b886d0612263c31e86250b6a086c4fe8b011c3e35bc09c883293fb27b44fe8d6e93db166c2d08b8a8187030c5768305018612b44f6869693e72bc44f986290bd927b62aa8a13168122be4f68ec88187156c0618a610f6215844648ae4818729842ad85610612030c4578f67156243745118a7317020ce48404ab18ab6382459d4a6195d62cfc2b090dd1709284e86e8b8690f3069c18388791726129c1d28bbf0b363b6a4fec3d1079e3b347908ed490f30c1c32e887910da3fd42ff82c503ae08547a98a608503105c39742639db635ac74f8e831b96098c05c828119010ab615689ac93b70b0c162804f1e611a5e2e98f8e855b2ac434b82ac8f7f2cf43df8b7a8d2f2e444ed869693db35ac1e68ed08d2f0c1c7fa85ff058a21b432e8697042a073c7a88a6093b7129443cc65d060e054c18785cb059608541b382d3869a1142156cab105a62e4424183090cba18f415685f910f10b4e55882d317210816313829f15de1974184820504120b5a169c2d309de2dea4b1cf7b059522be1448f4d1eb2075c7e88c74909f0e44237c46f0bce149a169c65d0612213c4368cd30c7a17fc31282c50b6a3b6c43c82d312c521e6184865d0c7a17fc16285fd10da11ec07d908d0a66208c0e78fa707361652169c04f0226009c1e28ed10ac2086c1d782d2909f127c59e8561115e2ba442788791705030e1848aef15e20a7c31389f30186247a43cc3911619099e18c82671d710a1604b8284863f27b443c89db1426059418f410580d227f407a81051df907961be81e521f60b0c08190088e93149c2f3847286fb07942c982c906fa18246c2437d83ca0b241be86090e9125ae185896b0c0a40a26f4c1df1bd125ae30a858d217a075c14586c30206025c12b414983ca05247df896b074e2232804c39d11193fb61ac82c49fd7061439b4fe3873e22327f0c06913fa210e08580f91df90c9606b832484ef09dc18c47f797921bc45e1428d8fee0a344214f8f8b6a3b6a7bfc4b119a119b6145858d0cd9369647482249b273c0453948e391c6364a591c22d1e0907a60ef81e88cdb095c4748b228293432c33681f10c1205226ccc3c506f611ea1acc60b06b136561508da48ff7190c6ca41e98ff607a265cc63f1b31304632e8cb891f7009c47d490780f6241a26bc45f09ad2e560db8c1084030bf4100406f80ba01ba042c02f01091ac602f86b080e710fc03949f3853e27ca26cc19909b11ade09d86b690df3dfc5c645098172142234ec13b0d39121e243886e85a70b4c6b548958cbe2e52243c895090e1244487461d860a3e3c30e4f7b80a231d24c7c68d131e04b2411cf591ef5123e532848f10453f7e2c68674850707f414182249fbb087c18c4fd180863f2e62e82249ef70a247a68305021e3dea7dec257047f0a0c11f4f7b98ba3dea7d4c60b057a3ea27bdc1d71e3208921ecccb707ee046c7bd41f387b207ca4c8c60d083a11dc4c8494d91c6135c702470b8c2a1c2c4a682e29f63077402882ca9f5b182c7d4c4d706b13e9e17f824905950d6615182ff06b222327cdc30b111a3e6a230c3050c16118422f83949f372c4c012839483d304346c7847f03d23e6a7d1c12d0d1a118423e4da5861636944a8482d83ba41ca40bc817066620b270ace150272358a7d0c16d005533760608cdc9e73005c2654b6f96de134c5bc4a89a16a2a222c4c5890c223ce2702cf9d03ba073c7024f9d85860b2c084888c9c0b22ac44682c48eb738144f544ff85461d6a06ac16d12f6035427f835f21d53e6e0ea8f049f330e7c01543fd83be) (ReplayFast.packedGroup 6 0x2ef604e89fd1602129452f84a109060b2c06b8f3f161a1e1a5d5c3910e912e560ee907095c32b843d88ef0960718fc16582c30206182c2ff860916052c1678485d31592230c522429b951a290c14d8b0496f7009c1f984651c0d2c4e6068b12965f40c482e8bce963b2c345c342638b0a098c2bf4b0d871e0e44587431d863a29ea583ce0707e63e6a582c31d151924d60058583126a3462581c615077a161468c4b01813a06ba57fc5530ca52bf670a8ebe95df0d5475f4adf84360b0a54cc81b1bd62062501cb7115320ccc5014ad78cb618f24f9c4951e1227ca558c31d14dd29ce78486b2940b18fc603462f8d66174c76146198c32125c317483f8cb620fa4fec09d035124be497844c93e71acc75f498f8ac612ba4b1d03113c5223615084e511190f261e490ed1fe202c40e045a78b4e04b247cc63f07363d7471248bf8b0222fc2bf48af82ee0712449cd77079a3b92436c92f078d20de8489031179d20d62b78470905b2f4c8488bcc8f6b30340154393a12214b43da903107262d7a413c35d0449208e1f98e0688c321bc23047e1833a39323c3c47516811d7e125881c8ea702647e14715895615d626f85748dcb137c78485748c4b064420f461d989a13222bac8ff1db115061c98b6888c32eac8438b628823095c2c38eb887c32bfc6f58b0286b3231c5d28a8d177a290a1a6c54d04490c264578a46860b185407b8109057a3bf430642d3960a2a9c5834205a23e12c47d482c883ab104448c848d0ffd030e01383ae813b075418280c3013a0b2c0d0804483ab3d1c061c09d040a0b4c18481a103aa030c558887a85a7081404e81a5094e18742574205813a081418481a50cba40dc43688930c2a08541b381d513de0b4a178c10d14e50816102809d060a07541788533073a3e72178c1d5013a068418281a509261bec10288930aca0b5c70282f103ae0d341ac83750c2a1b1c2a082a109c90d667848081104d0d36449809d040a0c140d081a5092607542b282d7131e0d64702837506e60bc410486fb0c2a092c0c580d7099a3c2420b81a51502237451b8a1d213a28ea178c2cb13d63814014819105e219242c98585106d0bc662584e48503185415e8787016208ea102c09d034a0814182889308a6163c0ef8fd2840b02740d08893040a1594182809d05ae381428d898f140a198c1d28453050208240eb8f3101023c2416988dd14550a063318f4b0c16082c59e83828417114c1f08450840b02740d2809d140a068424a86fb211a224c1828e050aca146c18284510ebe10c421a85fd0c16348416141d5813a0694449845281870694254409d860a030c30e8b0d0c2a0754178809c83fb1e9c19e81cb96860b9204ec1d501861b947d88205013a2bbc16189eb059617fc15180671f2615242b281cb03fa08920e5c565041608342d9854e813b030c37282050502118423e86e51f62075c06181d5040a0a0430e81df10460d6404e81cf0a920dc41b984610aca263c10a820903860e1431f8615057e1504667826920723d6c783842103962dc42968afc83970c6c0e542818c3a12bc23c866305962bc47a68951039e08541b3834d0501081637280c3040a0b2c23c886c840b1b947d885610186075457b8b5708c2311c49a855b1e42197431f861d0386075c1048215040a02741b3898f0c4a18f42ff82c50e5e114c140842116420d3456c831b0aea072c41688f9086635b46a18e111ad1072e79781cb1ada35446a18d671ade34c466e8d688397072c4c3871502720f3c70c47159db2386c7688edb1dae337472541cb83960f3c38a8e7f1c8e386412d80b90fc1072e0e58e8283fb08340fe46e58dca030c230847b0186187427e84ae8dcb07540618af70dca21b424f84528dcb030c30e81dd039e3c1423d8625893e06aa102c61d0409075606186250dca198c0ea8aef05860b2c30282a3021e1d4c2a4883507363e4c7928594906b075437280c30586182c41a48af91962a4c5de8bae83ab0754449ccbf051e347c30a8c5290eb3c24429483589fa11ea0eac0c3106a014c0ea862501861b9441a805310ea073c1ac85490b2a0dcc3a980ab06ba347a16bc1ff05ad21d623c82c50c0a22345588753073e165241ac0c3106a118423d4837847208f40588b1c906b13f437248238aca082416b475f88a61144206843107051b964fe80c283ab07541cf85488c4b030c30e88228a932234312446b8cba1d7a061c30501862c0410d80c2877b0fa47cd428188d63d6a061c0c30c2a0a04178c66107790a063728281060a030c178854915de13fc4b18f5100161592419c1df0ac920b641b90311069152614090690186077c0ee81d705e222bc04e8453089a10d42b286e5060a198c1b381df01860a040ee81cf03ae224c2a482f1105a2dec1028875106623e46a88d671ade14f457348f9930e27cc09c8e191b4e23e470f49f39b963b4447c8eda930f3a0c09c8e0a915f32e40d5489387520ebc363802704e2224a416c9e5078a0f1c8338601004e02c42bf8113172a09a22a4c82d060a13f41788beb076f0edc45742f18dca0a0418280c305e20b0c4f582cb044a17fc63a854d0a9201244c389018b0e312a449c23702262542178c1d70502030c28c863f05e215542ad8495095a0c144168cb90752113421888af16e22bf44498adf12022cbc56b482d8502)) (q (ReplayFast.packedGroup 6 0x2ee0398e0501ba01cc01481ef013a02ec11e801d004e00a4363839307e603fa0f7c559080503fe04c80fe81bb114c04e80dd073a128405d84530d8e01cc06e831f05e20e14184809d068e3b0c3d8820b0a5a213c0e1843e81bb01cc22980bb0d8e0c7c04e83fd0ac21284184809d068e3aec06e837b00e607bc05d831f08a61b1c43d8309013a0d1c63184c7065e0e44570432f8a72082e5b08e7881bb02741a3807310f60c2418f8027041613c4161902d0436082409684a901ba0d62184c31f013a3c243598561065e0e14184432f813a01cc78486b311ea15844f0831f10f60cbc362431f88a601cc18f81ef06e227fc272431f813a01cc2298f090ab61acc3328347063e0dcc055841721190c7e2ad851b003a00a443d856f0706119418f456f8ab60f9c18f44f18c1621e21fec09d1e120d1c35985650ba607a41fe84b106aa3bba21fc7a901b902ee03980bb1c09100e0eb8bf70cd902ee05d8403087e156c1e3440380e602ec1b8887b06f607bc04e83471e121acc201831e882b077c005429b8a8e15920f7c3791c0902ee04e8347053602ec05581ef0b1613c20f7c0bb053601cc20a81ef0ab616d229cc8130cad07be2b085391f620bc41d7802906ee098c0eb81ef063114e64ff84e51c09105604e8347017602ac14d8665211a3c24359841700e610541de902c882b01cc43d84ab15dd02ee14d84150ac601cc14d84150c2a14e48168605017514e6039809d05363814784837310f61acc20a858b068e12c41aa8ce309e31734846441580e6027470283e91e120f9c01385b5082a156c04e83470d661994278908c882b105407fc0ff1f8513c63028adf0d4d100e6f384c6877b182c30483bc87df14b458343bd870638121c9c51f117d0d6646e8afd15310a6e2e78452844f14e419c878b149901ce0398359077901ce1c9829b00e627f46ca802705422e5404e83bd1cda22bc23184c707de346c36384d1044e196c2ad863d0c2e19444f68b890b3a2e3a113cf091bd215942688d9508c6254406b89eb038600a46f48f630a3627441c18617070a19442788403044d13c667d84038b3620b21f7c3bd072601cc4fe8d95013a009c15088af08c613c426343bd87260a6c03989fd1b2a3ac404e8027054222bc23184c709c602c422086c70eb50e4e14d807313fa365401382a1013a0f9c457435980e60a84321861513fa3654655837b004e02742a583c7164222ba14dc29b00e6057630a815c853701cc4fe8d95004e0a8404e88af08c63cbc58f844c850b14b45e641e5846602ca039c9fd172a0a6c814860900e6157c2aa859121f63e6c1b981e51ab608fe21a891283cb075c81482a3047e0792039c9fd0536075c039828516010cbe1c8830993c2433c4f14285894a20fa039c9fd0536075c58b8615050a40a430280730d862e547cd8c0d0726027478483590d6642f406b834714be0ef41848ec3065e0f862cd8b68865f0e4419743bd9e121acc1414393813a27f414d81d7162e42f406b8073172a3e6c52f828b0d8e0a0e2cb8afe80e70a1414d89fd12d60a6c4fe80730aca40a415185ff0c0a182c85e81d70c2a08fc14185df08210a0e0a7828280e727f414d81d7162e40a45ca8f9b0aca161c304860b00e60fbc667407384560ea42dd8072850b0a6c85e80d713fa075c58b9029054602741a38b95050a2c4c52f8393013a0a2a1c9cf09063f129c1d284df11fe3bb2145c9e10d8a1d2488b428593fa0a6c0eb902905462e54145828508a50a2e14d81d70b0e0c7c14582570ab232f46d2431f8536161c8148605013a1994846407380e60e0a14dc29b0ac6157c14d8b01089202744fe8b0108060c7c52f83a9068e0ef478487bd0d660e4c5868cdb0c2a0b0c30583df8bfe3c9a1decb01053618542a2431f8ab20a6e4fe8b95063e0a6c0ef8bbf1f350a6e4fe8b01063e0ef4201809d05360f7c252883f03860f84250ca231b2629421f0c963212214b429483e1072214145af43df813a15ba1decb95077a2c0c7cd81cf0a3e098a14dc55b013a27f418f83df1e122c04359829b08063c243598a5f0942070c42d44a185960b0c06b829317562ac21efcb95077a146458181cf04c50c7e4fe8b950c2a0c7c0ef82cb058603cc30586050bfe1824151893504790c7e4fe8b0108062e5418f8a6512de196c252883f0c7a073c25083a9013a0f7c55644a18cb618547f784a10b290f7e30b809d13c2194c56a8b4b07be1fdc5448b5916492d2e2fd85fd10da3e6c1c183ef87de1132583ca8d179a2b1c28e8bc695ab28f46f58a4094cb156c4b7c09d063e1ef64f08f0905350e4e0e183928adf3c242e986b31efa2c12250cb7b1f350c7e250831f13fa2e545808403075215bc32d883f0c7a070c0e785fd0bf621b47cd838307a614b4294850515ce2f8456a47498d66122c362456f8aca12864fe8b01080602742ad8f090d66297c58687bd05960b0c06b82930e922ac218fc9fd1602100c04e84a509420c7c2b244a194be3c2458690db1721100e2508bce863f0c7c0e7892e863f02745de855b14be27f45e78b9505960b0c06b80f30c160a4c5838bd3063e122c201832f8ade11ca18fc09d063e02744b78a65214e0cbc5a5816511492f4e1d48a5f068e3cfc3598b0d1dc12f3e0838d8c977b02744fe8b01094a297c2508483177a070c79f8b0d0a59) (ReplayFast.packedGroup 6 0xcaa140c1dd039e3dac079826789ca00aa131c69115c600aa124cc17006508e61788e04840b073c2328823049107de3ad81fb1c4d07ce0f685050a7d07a6220891283af0bcc019418f821e0bfc2c288f88067063c04e8073061a00cc78486b306a5063e04e8073061a00cc78486b313f242e452b415d97962cac5e38b59174905260c188ca81bb23fc77a403382ba00ca033c667141500ce0338073061a02740198f0901ba2b3452485d311850376019809d1e1201cc18680670ba603740a483fd06663f3c522414980e600cc04e830d00ce37ac58240dd813a00cc7848073061a2b2c0338e091591019e2aa806680670274039830d01ba00cc042cf09161500ce04e8073061a037478486b300ce155420a851303be088c108821f061607a4019830903ae05240c7403383d21acc1a385130b06021431f81f3040a2c9c0fb83191fae02341d58d5b12260dd4220812d098e05f411c84ad092a00cc74581b51cd508e63158304840b0d4467741f383d21acc289863f0c2a063c5938ce506fa18ac6c2418f86a2063a0f4c6b31bd62b220ebc63f0c2a0b0a06ec09d00e60c3406e810d9e122b348638a4881bb01cc18680670aaa08bc784810d01ba1714039830d00ce15541178f09021a063e403893e81bb167406e410d813a01cc186830b00ce155420a81df0a260a8411a8f090b062b2430f859d021a2b3c0f48ac10aa22aa2086cfb300a20a84329832d065603147cc8f6081ff24f42e28ac681bb291421e893e80cf01cc18680670ac902167f88c250afd019e039822301ba03fc1de861503ae043416485ff0c0a182c7d9818f04ce0ea40398085075a02741868f090d660a94304821f042207cc04680670506153a0f9c26708223f0c27980b11a763aca0c7c3bd01fe075c08682c90bfe182c04e8073061a3ecc06e8615043e084418c83a9075a120c0f9410d81fe075c06e83bd00e604347ee83a881ff037404283bd00e60c3404e86150432084407f8fb3059218140c78f571f5a12dc24185ff0c1618540f9c2390b2e18d41e4418f8c0a18541d4818f08063ca20c7c2a50546182413183eb040903fe15e810d060e0ea438e84e481bb0274039830d01ba075c07f8fb314be0d1c1de824111c614dc158821f04220c64784818e81ff0ef404e807301ba3c240eb824111c614dc18682b1043e084418c80ff068e297c0c7c6b3163a35c47338e891d4a320c0da825b03e503fe03983bd013a0af438e40dd81fe0374039861504323ecc164860b0c0a0f7a07fc3bd00e60af404e80dd1e120c34471830b05a61c741a386b3095a1a9c15f854b0501037606e8519077a01cc10c8211059217fc07f85b10862153a07fc2c901fe223422640ff80aa023c22640dd877a01cc15e82c101ae027418688e301fe18fc1858615043e084406e8347095a063c14582be831f152c4ba40dd821203fc3468235115612b424a8f3f031e1b1c58e82cb01320cbc06e418f8b2e2bfc196832b031e3cc458e832e81ff2dc407f4403882e16521fecacb0666291a1e4c6b315fd08e628c854f0a3218fc2a38c4f101602c411c40339aee3a2c7558e6b1bfa388c7758e4f1dca02e4019825b017a065435843bd813a01cc18581a88707105c794435990c6166c432432f9d1e1f5c71482d111cd0b2e0f7844c8473161c5eb408580e6088c0424205859601347e1408580e60c3404e86650616185410f82190422114c1028085132e199430a8205010a27bc27f8a05204608e2042c35509621bec3328347035a05fc8468f090d663a2c7558e6b1aee021420d8dd2840b06b46c782051ead0c7e7f883c900520e4a15fc31f057e224a18fcedf1ae20f3c7704309874e3f8a161c4770e1d0afe1e883cb1ae5037625684951dc102ee3a8841e80e7185403980bb01ba151415f889507150afe05d861501ba151415f81d70ddd0afe05d861501ba1514161860b0c0a17fc2db8f2681bb0374150895100e6027438e40dd80e6381406e82bf205200a411e40dd8176037432d85ff063d037606e82bf0b6a027478483470c5d0afe0398e0500e60afc162810d01760c2416181df0c7e1c2406e81cf205221b428f85850752196c2bb83830bfa0c7e27e863c86130afc16181df063d0afe03980dd1c0a0074151860b01760cbc0eb81df057e0c2444683f306b2268443683a907790d6606e8833065f02ec19784fd107d0cbe03980dd0c12381418f800b0b060dcc11f857e863f03742b24309857e075c165c2a5111a1d4a06ec073013a0374150871d12a103fe5018e9281bb01cc06e82c5021a40a41618555205a169c04e83470ab6086c1048495095a237478483470d662bf440e40dd80e602ec0d18e050ab60a9415186090bfe02741a38073025a03741b8854d0a8e21ec24a84ad11ba03fc40586c70b0e24ba07fc3471e121acc5238bff14910376152812d0ab6155430485ff013a0d1c05d807301ba42f4165821b041234842d98f0901fe0c244a68495095a23743af43098c2a16542808fee81ff01cc85e82a5003a181405d861502fa3f0c2df8ea681bb01cc2ad809d021a0d1c25689f2817701cc30a80bb0c860a8470290290102147c06e80ff0b0215fc3a685590ac618aa178c17108c60fcc26641ef81620d2a07fc0bb00e60a8481480811c0a0374363845281bb02745f7807301760a844a8818b0655))) (q (q (ReplayFast.packedGroup 6 0x7a42bf424984c6181c12442758b0a02c41f28435038103de78280f684df09bc3f08dfe84df06540cc8e1c84cf08d4015426387d6101a124c4fb1bce308a0e5c1cb19ed08fe11a897a825b252409682af065508e66238b14840b0cb45db41f78a0a23ba0f8c99d0ad240820e6c47d039a11ec5ab811083bf117c6cf41dd83322002037c03d00dd075e0bf87ee839f05fc13741cb879a33aa0dec6610ff5063e15382ef065505ce2cb8a2682bb181c421847e82570bec09541498032042c7e14141854e0cf40de81ca82570894093c14303b1035669487d91e0a00ac23c80d4824b0a24376411b83e2210c3b0410fa10a260a084c7011901041e098815e82070fac11f84fa811306d4002808881ff165c6ad40fb96de167422c40f78c7e36ca079c30b1d91037628c880a80cf181c2bf403380ce0374150803305e607fc45e813d1ed50376033809d0c2a0374019829f0c5207fc35c8ff90692049c058827518c903760eb806705ae00ca039c04d1f79019e033830d00e600cc14f86271aa62dfc4aa82f680e700cc06e80f701e603fc0338627058e0a7c1a2830d0ac201cc30a8c9f05d60b9c0e781411f6e0bd438590370e9a0492079c03301ba03dc079806681ef019c313829f061a03ec083890504120bda079c627061a03fc16540dd80ce172c019406781ba00cc179834500e6185407b8e6d00ce18b470280810ba21b1a033c03305e603741a280f700e639b460b81dd039e3dac150810300ce1c0c23280c501e60e52081c03301ba03dc0398e6d182e07740e781031b2a1b1c2d6810908ca138c7aa410981ee01cc06e8033182e0bcc7368345039e3dac0c783a51e12137c47f84a71db1040e01982f301ee01cc06e8e6d068a305c0e78f6b031e0e9478481dd022612ac7b080c90be215d207bc0331f0e159206ec07301ba00cc1a28b7f182e042407b81cf04cd03ce1f3828281bb03cc06e809d1e1201cc08182c301ae11241d28a7b02922ad419884710bd60c72081c0f301ba00cc179834500e63c2430a863f0586092436183a50502262c38a40f380e609240e781dd058603ec3da82c301ba01cc224810700660bcc7848493095e15d206ecf0901ba027412481c303be20dc58340dd80e6027401983451e120b0c06e80f3020613947cd40f381ae262c5c984610b3a249c2e28ab481bb01cc019834501f6043c13381cf182d01ce0eb80dd01e60a844f58951025603dc0ae811b00e505760eb80f3054240a406e838b03ae03740798d0913d6077c78482a112a2035c0e1812b04720574102886e81e703cc0eb8073068a1bbc60b414991c2351a079c0dd03ae3c24079814900e60d147c38d5316fe305c06b81c3039e3814229856307260d541f9815d906a2d8c8188b5c829303cc06e81d71e12027430a854500e60a7c7c38d5316fe305c06b80f703860af408dc627128903fe1048c1681e703740eb8afb006503760eb811b12a2035c4f582a120523c24079870302c203742b1814917662e3206ec4530236190c30a8c531e1203cc0eb811b13d60374039828b03be0274150902912a2035c0e185d302ba1eb4416903101fd03760eb811b013a3d8c0d680f303ae046c4f582a120520374381817300e63d8c0fb81df0c86178c2ca87090ac903ce14281d700e6046c4f581dd01ba2544150861504c6189c6d180f305fd098e14281d70236254406b89eb03be070c15090291e12098a142c0dd03ae046c4f581dd039e11942a483f3099a3d8c1508073064e08240e540dd82360a840eb895101ba01cc4f581cf2052019c2b181dd050a0a2c22942a58b2e195a145c9d705fd0a1607d8f050d2224ec019426382ba1eb4102d031170d057615f8b2b118e297449e40dd82360a840eb895113d6073c814806701ae077c0e18f09013a18540ae83a9061608142a284df094e0e9406e420586160a2c15f82851df624f20aec1d7023602747b181ad03ae185408d82a113d6073c814895100ce077c2a285648237075c039811b068a0b4c0e7830482373c240eb8073023608147c3830b02ba09240e182a482bb046c16180f31e12075c039834502ba08147c382c7013a09240e181cf05e2160413185af20c10a965978b86840b041c161411b9e12046c24a830906160b0c06b87868237057432081d700e60a7c30a82c301f6043c10282a50c2e0924104845d0236389c4c684c8840b01cc1028c168613075c7c38072859701cc14f89db05d5057616581d700e605742b1830913ae114a184c2ff05ed0b2e0eb807302ba189c161829f01f6041c48282090491057678482cb0492077c0e1830902ba2bb41c78b1a86172c746e04309965e057215ec2bd160d0b2e0eb8073068a09240e782cb060b0824313829f1eb60b9a17fc627053e276c48f42cb858609240e180d70596075c0398f87013a3c2417882ff0cbe23fc1d2883509d62d5217fc61503ae01cc31f809d1e123e1c165824903864004178c3ef0f5a40c458342cb8c7e027416181070596160433a81ac85970b0c08781d700e603ec3488f870c7e0a7c30a82d3039e3c14165860c85a7305c03942cb8c4e1592164c1f903f608da161c1d71ed601ca15ec2bd057d0b062a08b32857f14ac2f3850508e62d8a15ed0310f590a961ec874d196d0a8e48c8b0f01062292145cac715922a7440f8aa8850732b426341cb8396) (ReplayFast.packedGroup 6 0x137a1cec0490322324404e8f48872700cc08a42db85b63a021bece830266261c09d837c86ff349438c82411522395a1becbdf1bd905ae283816a8533156c5a7406987d613ec303822b00d108de4048192824b3bfc4ee831882370cc411b40f1824a3fe2034c24f098d00ae01580f10abe184450280691bdd03c601586110c7e1644794402b8ac203c414f802a81e3076c7ee402b8532068c2af837d026601a4049817f048200ac08d8693075a0e943e7402b812614cc01580f118e10df61ce851518d50a6604985910c220df40198393004e00741ce829913fe3ca427e837f0c8643bc7e1439386fa024c2c8861108863ca47da891486fb01a40d8435d8c9e13b20b9c4d318d205cc32843418eae15b2186c1030fc90bfe65e81a318390bde29983a885eb22040748a1c85e7130c4bc42db86da100435a8989010d0b2623c811685873c2452442b382060202007c4b1001d0766019863f03b1040e31f8033020607660d3805482070acc3748f6f0466074417c833d020609a416182330afe093c16441038dd21e9c19e81d90206114a0ecc233049d040e0ec82c305f23dbc37482c902050b5e18688d88593181c2fd84c709a90b0e1198f0e856700cc31f81a100a907667d2820d03b107a60f484c68517042c78242878cb6267a0e9c301071503ae14381d315ce03ac30d8aec81d703ac2b08ae481d7074c57380eb0516296415982c905862baa164c3310d490b0e784856315d90ace0e980eb152e0acc0e980eb15ce19742b18aeb0b3a40c40e4831311ee3fa4681428b85162ba40e98bb315cd0ace3188aec8517074c5739031039208bc47b4287806625da0f3c3010565063e552818e83a7156c4f4402b83ce074c015411d817a047213ec25b0e7d01ce02980728477020411d42639ad235b425a8d428207161408142378b36101432b84b50e09083e320858504c6308c2fa84f483fb07240fe42098cc644ca0fec03312b107d609d8c8083e31d0c529813b026e34ca061c019018507863138ad6800b3a7c730825b0009074621a85bc829306c402acf0905f2012c308805503d607442b08149095a12540d281150ff237da0a4c2f90096184402a81eb077605220e8c56105f212bc24985550abe114c2ba86970a260b0a0a4c2f9009601540a4839303fa06940f881d103c214cc145878283e30be40d2861103d607f4112828703e2255c2898583046e1c445f341f18c2207ac23f8531195101561098055009615840fa84ad092a04540d2855f03e23c2417c81a50ac215d44be82c883eb012c17c814907260df46a441498ac212bc197855f08a50156025856105f2015425684951bee18d42b08495095a07ec0fc82f90ff206942af814912fa08dc0f8c45300d30a240ed831880ab012c0f881a505f2012c0f8839303f208340fa82db05c2184410480690136015429783a71eed015602a878283eb0be40258c7d03e3158417c84af09263f343724005800a1cfa0a4c4df02923b620f5c5fd05ad075e78485d2839f3c2447f41498e76345c0728812821f3c24435404b84fa07fc0f8833d041e052417c834f034a0d740258c1d008a3d1c78c82cf003240840ba8a8f08fe12b424a810e809707c41a0820f01660d740d282f904fa18a414181ff0a6e05241a78225009609040f581cf117a2a3c52a847d049612546b58e9f0cfa3a0a0e7c33d05f22d0c09e9021019e2c8423e84951c9637dc0fa81d702ca073a0f5c4fd041d012e17c81a5067a012c0f58bb90032013c8108175151e11fc2568495210a07d2079c49501e509f60f88341041e02cc0a484470ac907c617c81f104f90aa673f84291d0909f60a4827d051e159213ec20f0cc61dc2107c149095e124c0d5817f041e0aa42b2853703fe07d617c8e83067a0d041a782cd06ba3a7c12d81f5200a1b3c13e8c1d008a260a13ece831d3e096c6b58225017209f4120906085530be4147866119a2450c330833d05ea3e42107c2f90552083a177cf090ff10aa617c81f082930aa40a442e7851a167438342a989fa3da20a4c2f90c4e158c2ad865d1ed2183c25482f305520b9c0d58e2507760ef417b814905fe114a0a4c2f91ed212a41dd820102920bba1decf6909520be410085870292209a1ddcf19059e3dd2154c2f305f2189c141820105b60aa42b18af708a50bce17c82f2875b129c3328a6a8757134c45343958c8239ba10ec80d0439046e1d0811a872716440ed86111e9e3ffc791438b8c4e0c12145c11117be0094145437d8c221be42c18140868b070c005428b8592366c11b41058aaa144c1d081050daa078478287830516303a197c1df18b23e0c616431d886e2b420dcc4851671052631381b9050607ac69e8148861b2464074886a861307243ea43058cb61d620b5d0db02d615aa05dc0bb08a50bd61b3834105e90bfe60881251cdd0bde4688f5f20410806153833d04010bce32e8db705e50b5616a84d685eb160405983bb085e0702179c6551c4d0bc65a1861c85df367411242e78c4e183c16bc6070c16235a169c1df0fb20e8c08584808597279462b841e858f08b401542c39eaa346c27d42bf83fe22f215ec28d1bd61c1a156c63f1b410aa648e8c5d05cd0a7e110821b063107c60ff862903e10a2e1cd86c707d20ab2142d091135908761a4821c8507009415481f912090a0602383ae83d3)) (q (ReplayFast.packedGroup 6 0x14e029817f00760de421b806b1c76025c7428199006a37b405f801f1b763a0c0038c390d36038c0b484b3081e0fd2029c01f1b76012402086bc8077007c6dd804900821af404b8e851d0639fc02480351bda01ac71d80bf000e05fc01d80ae8093025c742806b1c76007c6dd8e8307a6325c64c8d5100a602e473b842f081e279473f83cf013e05fc02485d71b11027e01a8ded000e36047848e7d08da04d455d4097803e36ec2078439006a37b40358e3b017e007c6dd8e83000e032473e8097013602641c4817f003a354461c86b707ea1a6c04f84b318b5025e04b801d0276059a04bc0c91cfa130421c80351bda01ac71d80bf003e36ec7418007192e326404b817f18721a6c071813b07f223ec1c084b302d2027c0ca81970d3a382c73d8d5105ba04a209dc22b04d5032621c801f1b76325c8418b31055a13e4271406b803e36ec1e98c97193210bc207806b1d0a03240bf8cbd012e026c6a88053003a02e41fb8e770b0e32a479481ae8193032401a8fcd1932007c6dd840f085e3a0c6f6813b012e026c6c0801d1cfa3c241fb846d114a161c3848a8b089d04ee00f818d1b75032600f8dbb031a29f2035c40f09860bcc1368027003a05f41178098803f3a0c01a8ded000e04ec6a880b513ca39fc1e78ba3003e38ec0c086b70192014473e401f82760f4c035801f1d0904ee4f28035027602be0578e7c827739fc741813b1c1600d46f680070796077c13f8e8521ea3cbc21585cf1d0d04ee0a1813a84ff11b437186bb09da12620efcabd1e8a2aea035cd51016a014e7408e831aa210bc029844b006a37b40188007192e32641ff840f081610346dd8e7d07a201b40a9867b02fe3fcc0d78ca9150239dc73d837f0c9e3a1a029ce83006a37b46a88031000e01ac33c867300a639f455d81de80a7028c6a880531cae001c2e085dd0892173c73b8e870172097c63c86810da23f9413f8dbb0482420a029c53300a600d41b083a9188e3c141c1c4fd08f90d8664b8c99070509c61b98bfb1e55077e4f28e7e826f354472b80070d1e39da08cc40b1fcd032601a8ded030202fc33c80e3019205a2089c0351bda38ec0c08d51016a39f435b8e83085e3f9a064c199032e3a1473d84391e0d031e2ac8bea815f0dcc0238cc280a312cc78b404f8c9e39ea024c0351bda02fc214800709b212cc78b8e7d00772aec36f8c38806b04dc01a80c9018e009c1cb8e7f192e32641d64035872e39fc0ef8e7d00a23a0c01d803507a235440218033023211ec22f8a4e806b012471d80511d0600ec01a84e7000e302c3558f430dea19fc24c8469072600ec01a800719322e8c6dd85011f0a177c72d889e8093016c0898e85033a00ec1b081df00a22b64801804f029e354401a81a709660e5c73f84e7000e325c64c84310a0202cc12c8049182a3ca46dd8079174602d433c90790f723a042168379015e15cc743404984b200d427380491b7601e405a87b9085a09c4743411389ee00d2027c1150226013c4f5439780a20e5a0efc0eb18ae39fc02881df1d050e4e6a8814f07250eb6218854280a313f401a403b80a200ec73e817f006a062c71d8137000e065427b8e8518161a8c3578bdb096612d478b8e8083c73a1c12f8e76807700d401d80b51aa2010c0c8c1a31e3100ee01a803b09fa3a0a01dc137006a00ec0bf8007075a1b8c3458191010e39fc1ff84011d023cac259818b1c7606540f143ad800e3d0c605818b1c75064655d84f71d09054e5d180b51929047e2e085dd0b9e39dc743825f1fc901460c88dba802319cc35083b90022047a01ac03502a63a0c0288e7d1e8e3544128c3d101d501460288e7f04a20e5e74180eb03bf0f3c0ef4251806a054e0a984a880a300d40288bf30abe2cf20efcf471aa104de09e8e0a826b34b424e4035879200d409a8e7f03be293a09ac035026a32645098e83000e39f48018f1d15b204f47428e3b1c1631dc55d4035826a0ffc23480071932138423c8d511cfa00d40a981371cfe42fc1cb86db0d062e8c0368dbb0172094473b4137886230642284135826a054c74181df026e0eb473e43bb9e1212721d6ca4f1cfe0df61e580ea826f3a0c09a841908163a040a78dbb000e325c64c8d51026e39fc16dc3cf06de108c5d186790ce60ee209bc431220104d6003813508163a0409b8477098e3a1456c8e3b096a211a09bcc9b0cc23cba09ac649192e3264880842f0c4a06aa003c1371aa20df409984fd035605fc27e8133192e326409a818b1c7641ac73e8c53000e36ec09b8d51005e02d479684511d0a10bc16d4135826e35446f681351c163bcc09b8d511bda04d4705813319320e760198055025d0bc627e839d05e2032c0c94137800e04cc64b82cf026e138427e8f3304ab006412a82f1073b36a425842f189fa158c0d88f2d08a2114c32e842f032627bc0be8eb3095104de741813313663c646f68019026e4084705413b994a3c62088c1150222032423d400782660eb41ec840f1d02106c1ff83bb073a063471d81911bda02fc0bf8133192e326409a813b1c163a0c77982f1019e2a046548e851cf639dc21284b504ba02e400343d987760f2664b8c99077b314c22943bb873a06446f6813309fa3a0c09d83ad983a35421cec133184235440d584fd1d06261c09d839d1bd90bc609981991d0a033e73480cf05e2) (ReplayFast.packedGroup 6 0x5e40a98f6902d6158c0c0912711c906060b485050a4a0e140c081c30a55060632e863d0bf239bc144865d0c7a17f42358f690752311c4518f4708f905e60bc81690b3a430a0bcc65d02d2167431e86171fd219741b34177882e114a094c12916ad05ae0a990a482d311ac0b48f6902a64294512416988d6059601989aa82a7054c32e863d01ae17f4235816508fa2cea0b2c65d0c7a17fc06b82c508d6054c4d580e901ca22b40d0884c82a7158c32e81530c7a17fc06b82c50bfa11f432e89950ac22cfc59c8deb065a340c462890a82a7197431e85ff01ae0b140a98563138e26ba0a9c0e901ca158c0a081a1138e22c20a0c9c710a104ee4a980e910f9037631480dc826f00cc077413581b229c2095c0e50f1904a60128f7101850486019814882230444240411f8206050208cc2ab07a9044e107824881df3c244ea40098b620022071c581063d033e7d08a0a81970be468140c985120d3c10087a71ede1ba419e82f904d20d9c6258663031a06ac0958f09026608bc2da82410ba639947518ec304ba14241098d6e815f120c427409f86622b3204bc7ff11b2039448c408b87a615aa020c04111cd01c646c891905ae1e32036d111071a03aa029c2f512b1013e28a8534809302dc0ee403f8bb200fa020c1fd148500fe320858b007e0fac01a80410c9a17dc50582310889010632084c30c9a185400b403f8b16190432685f5098e00ee2248cac806f095c04882c6806b08a422240318b3605aa000c7f90001007e0498236802b28246b74011912e00445518563003d00461a78031112e00545a7803300222662018c55b112d007e5a9865d05320c4c57a40158ac22d32008c01116a6186c2b18b5480232a8c49c81c9121e1474533822f17662d42003c9390509000e0758011002a0f041bd83c7000e39f40018d51006a0f4474184fd08a211fc04b401588620042003cc570021000e01a8c970006056c4ec8c1d0091000e0088c57002210c40018e0b028631b2001ce831cfa00442188c971932086c72b800305da36ea001c0351bda02f402d80031d020db401f807d000e005433486d10d46007a003c0031d020db420080351bda11b401f8037073202f400381c701de1a6c018869e806f00d46f686d90dae00c636886a1003f2af4742811f1e5d004601a8ded000e325c008801f0062050c1678e7d006e3a0c240846d107500de0a182cf0f1e0bc2018c0111cfe325c64c8d5100620f3c85f8e83028e13f47fe80131d0e00dc20b80cf1502013c74240379932325c00f8d51006242fc73f83cf1d0613f401b8dbb02fe114c2ea85dd0bb2389417b8136806f13f420c83bc806300d46f6803100063a0473f800700e1007e0088e7f00063a0401a8ded000e00dc27384fd1d06007c09781431aa20b6c1e78dbb154236043718e7d0d76413a00fc03709fa004464b8c99003e00dc27b8e8509fa3a0c0088e7f00063a0400381431aa20b6c1e7809f1b7500de00880031d0239fc01a8ded000e3cd40d58d51028e3a0c16d83cf1b762a846c086e31cfa1aec23683ba803f07ac01a847d1d06000c6f68007035204bc5a187a71ed22bc471d84cd0ff21fc40df8165091d004601d8011006a37b470580bd00063a0473f836f0846017c03e80410d4634047f98c0307ba12cc2b380531d0a12d471d801f02fe06346dd8037010e02dc04586691cee09040d98ce6803f067401a8ded017a000c740842300fa001c0bb817900323ccc74181df1cfa08846c0801f1cee31146dd40539a3639fc0018e8106de108c705801100a60efc02086a31a020f742d08e8680d70c9c48e40419c1600d46f680070081014e01a8ded000e1b8c7a180418242302c6bd82cd1c7633cc73d403b9c1639fc0018e81006a37b40038d51006200ec0208aa0807700d46f68d510062004470580bd00063a0473f836f0846017c03e8007079e3a0c0098e8700763a140ce85a918aa1a8c35581b31a021b9c1ee83bf0ace168c64280b9016a39dc6dd824d19cd00ee64b8c991941004601a8ded1c1602f40018e811cfe108c00383ff007639f42008dbb002242fc0298e8509ee32b2020c6e30dce3d0c34189c91251004601a8ded017a000c7408423000e010465e86eb1e6605fc71d8e83032a0f2c61c80110d3500ee70583ff1cfe01b46dd80af1aa202fc742819d007602dc03540bf89ee217a01dc0af1aa200d46f680bd00063a04211805f00fa001c4948c851f92088401d8e77089a35fc21a8e86815f000c7408007015e0b6c74140af816a00d46f680bd00063a04211807d000e13f4229885f1d0a067401d8c8480db382c1ff80031d0239fc21180351bda001c64b8c991b02063471d8195015e39dc05f8d51006202e40368e8309fa0ef2036c3cf00da004433c40bf85fe0ef2057c04d1826175c7948452812f155c253403b8bba173c0f1401f84b202cc21a8e8704ca0c9c73d4003803e000c6dd842f081e3f9a001c07f0076007c01a8c970092000c4f290be8007325c01a801f007601fc6f680031c7606040248d511cfa00fc003815307fe044a024c4fd1e66056c12a400380f2007c01a8ded000e012470580bd00063a140ce8f0f04b227941548c85016a02dc6a8806b844239da029c5a90d561b9c6394049819639a201dc01f085e046200fc035003e36ec02480410076014c73e841304e1)))) (q (q (q (ReplayFast.packedGroup 6 0x213a053c49f02a502662ad89b680fb0d5c560407b9c122e3203cc033009501ae466859b119501a615a852a803f035c00f40199e120062032c58507ca10d42bf404d83b6032200cc185003201ac03280190e4a013438d8069009a006438d80790abe0ec439840699f821cda026c185009a08bc034406b80661c7a034c01900ca01ec3918fc50e49013600c804d1c020614393404d809a00640ee8a0100d2317c0c2873480d300647f5404d8032061439c40198f860194070801901e6049402687630ab6158c3dd86f10f95013680d87b2803303cc03480990102190c3078627054e013400c807d0e9a01aa03ec07d00f203f40c6807b00fa034c00c860f01320a9c32186270e9a01340798069010201ae2be84671275006604c806900f601f403c801902da06c41818e4900d636b2026c0690132020411a82a70c4e183c026816f004e03da026c0a70132190c02685c70241029e04c80a701e6137c034808100fa01e40c98327060237246e68dc30af6193c6e740a781e6044c180807b00fa01e472480a71b91044e0348099010208d4153862701e6190c307874d0afa24ec2f6828b08cd03ce019809900d20204089830101e5044e04c80690102044c092817b1c021cf20bdc74115f201e412390c70ecd04960348099010204943be81131c021dda092d01b0efd03ce153807b00fa19c40b8834303d23922069c3011c9102663b681c700f60c82035c40f013101a606981bd00d201e403e806b1e0e3742035c07d00d201e40de806b1bc603cc092406b837a01e403e806900d63dcc0f540d380d606f4034807900fa02c41a481ea80d303cc0358069037a034c3138347032d034e035806912c2183c7fb81bb209a034c0bd863f186106ee07981bd00f601e426e4197838e01e46ea87b309a61eba079c06909bd01ae0de806901e6190c500806b0816065a035c07d00f2241c117822d045201ac3708dd11bc63c6c092c64f1bc103f61808dc881e7190c1178a8b01e501a60de806902e23e7c1178907045a08a409288fb036202cc07e83ed037504961f180b280d300cc0df81251e2201a2092c1bf03c606f409241e380f61dcc41289ac824b1904545812500563fdc03e8079038e375c2cd8cfd0fbd06fe0de807b00f2078c0df8ff71b5e38040fe41bf8c822a2c0df80f283d737440e3c77b06621db20dfc1bd037e13140d8807900fa0c5c6e441bf837a19045458587037e071c2bf822b03d30fc405941c78c1e0ab403e80790afa18e46e441bf8b0e16cc2dd857903d106f60c68c6f012601ec03e81bd0cb216344fa8af90aba06fc3ca84bd0f2506fe0df807b00fa071c3e28cf50021071e03e8079203632c43d041bf80f606fc3e841bd80f607ac10481c7037a1dfa104c1eb0412024c3d9822f00fa38043c98d110f31082603d807d0fa612f43e541eb831a07aa0fec3310ed507ae7ed896683c701ec3b4882500661d1a0e3c07b20361df47e2876e81e7380407941bf8f4a29b43e341bd9f8a29c2079c07d0f2d03860de8b4701c201f403c86430c8231bc0df80f3185106fe7dd8c6e837b038414e8c6e81c300cc0de406580ca069407040f3862a3de2070c0650f86027407981dd01c21d2c39740e183ba03840a9809d094a120c33181e31cde071c0df41e380f601e4728871a83bb3eac63741c78c1e1d047f7806d1e821c5a0dfc07b00f2394439340f380ca1f0c0a984a5093e027403d80790e9e03cc38940e182a6027424f84a500f601e4070874f0e260694079c7210e5503860a9809d094a038407981a50e3d03ce0a984a5013a038407981a50e1903ce03c83b101e506f63a0870881e7054c2418f410c1e198c03680f2830f190c10440f38f5e1edc3c8858f1fdd038603d80791ca2061c070880280cb1ecc032901b0f5d019607980330eba06fc0de87eb0066019439c807b00fa02040b8822918be1fb456d8f3904d631ea0dec0650e7206f40898e010f3906f601981bf0eb9019603280330eb9019603d807900ca1d1472887ab030e06f451f406580ca1eac03e866f0fda071c7c487ea838f01ec11788250ee906fe68e8774837b0e1403e807907621f8c4cd83a10f3903ce01987410c821cba021cad30889003e099800f0086176c19f81ab037a157c22284a90752054c1aa8ec901c73c2418540438bc6176a007c00f0ac6111c0218f07042d010e0df800f0abe07645258133088e112402182cf13663c247f3848101e5010e14781bf0ab2003c2af80e3088e1124021822504723f9c1db404383b223a2007c1330ac6077400781c7059e12bc021400f822a0bbc00741dd8ac619840df863f0b02069409981dd0c99077e78488b2837f158c09981bf03be078c0f584fd049507ae349839c83c704cc2b181bf03be1a4c0f1839d0495078e099898e838f071c0eec61303b9077e0e38613022a06940eec3a51efd071e3498c52837f086c0998c1d12463c6400d823c826b04d44d341b392be269a0ccc0930175065e2298593017506560db8256830319844fa4045808a1a4a0bcc22d0101011e24080471e3d0446784892680871204021811082a70c4c2b1815282d715844d4416997d63be20a9c17902a600cc4d741538ac605e40a9816902d603ac59f8561170a0e442828e9d224e2dcc8558925072a2c620b5c16b0cba1d520b5c56302d605e42b08b8482d7) (ReplayFast.packedGroup 6 0x36e03089f1146a3c0c11788de818f01f403080c71582429c4f840c7a18e3c2451b407d914e01f405cc061155501f678482a700fa2e74313810880fb04847848b73017201841538135018e08bc1a9832d066e0cd4195816101e61f345d7859b0ada060c03e85e10a1a143c07380db04f6167c0cb40f3854e0cac7d2862701e5031e4998525018d04d609a89331256189c1a9832d0602079c633892d03da187c0fb4135854e08bc09a8353065a0cac0b08fa514b6236c5d788590c4e0c0c1744135974a2e841a9832d1766079c5cf412180c200cc4b68f09137a189c153810986a60cb41958fa501e70c0417440b980c200cc05c8f0312d902e603080f3128e3c0c05c40f39e062b02063c561125502e62b08ab880ef004c4cb406190fe00cc4d280b9018e0184100807703ba22d44e78a70819f12a40a940c780c202bc05c81530906080417e884709be033c0e380c6819f00cc06f84ef0269031e66a8120817302bc03081530906127c4eb80eb0ac2031c019811505fa02e461d8054818f00cc4018855107a0ca43f940b981be039444d40619e1201845ba40af80662692030c061012b15845b6407781e62cd2030c06101e62cd407580af02a5018601989a5143e229c85188468077144c0ae85150a2e0e9c06740318062015a009c0b901d6031c01d8013012a18443098cd7195e097c0308ccb0796332403b821b0752170464383ff0d9a0932030c013012a32bc08480c70bee183c30984310436084c643800317d60e9429b81a714c2307c0a181a30166018415f8fd904520822084c185018d01de01d8076818f004c11182490026088c0ad8cd080ef004c2f7860f042601da01dc03b0173088c009403b886a004c2e78095195e1844307844d0436091c2b28c871996084c29b800314c236ac60f824d0d9236fc1b586e7199a108c1df4013818e00ec0848013089202e201dcd2b02c6031c01d80b981d6184430983a90376183c25384f3017100ee05c803b002502e600986110c2617d408480eb033e02e406381bb0752102c22484c7047106ee69a81ca818f031c009419f8376042400980eb0c22183c309819f1a0a0f441d28449075233b20ddc0130c1e184c0dd83a5002606ec3078613094e33420ddc6110c2611241d4860f01c63322084c0b918020614425810917b1061630786130929058e3078613180206145f6413f9e122b32084c15117d900e67848936802700e400986110c1e03ac05c85650a6e0424600816317ea0f2c09f8bf882c72f8c600809517d21844309864b075210641ff825717aa06ec38c84430d1240140598dab04e62f92084c0390172184430780130aca14dc084813f88623c1a084c0eb012a1844309813f0212058a01cc0b90071067e3078613030b13f479e40b98c1e184c13440398172099429b8013012a184430980eb027e00e46008163997633dc1e68ceb075210646158cd114c20844653403981d6004c04a86110c2604245f48bf117f2097402f83cb17ea0ea4205841907fe2ff45ea8423007202dc1218163033e3cbc602410981d60254308860f0c26192c1e883cf19d232d41d4841907fe095c6138243021204cc0ea413f97c6322c1e78c8e8173004c21880eb01722f8c64783d1189e322205cc2650a9a151c21880b9089a03ac1328537012a1844309813f17d2330464983d121e632cc7dc841906e20c1c33c8c1b03ea30da09fc3ff04ca192c165809500260d340758dbf102204fc64e83d117c904fe32585f30afe14dc0da8d8b0d823ee46808679030a2fd45f88c0917fa0db421383dd1e12183c30983e108da12345ec8359110604fc5ee41858c1e184c1e88c7919e2125c24683e116cd02e604a82650a8e153429b8c01197633846838ca7017243cc53086c1200a30ac6808dbf1022418c67f8ceb07fe0db421383db030a12cc78e8d04837703ac30981bb1a4d09963088e0c802708641358cc917da184c402826501d6332c1e7801319a109ae5f6860f0c2603ac1e88cd104d313f425342658c2217cc2f7860f1a4109561e680ea848f1844307829a812b091c04a84311e2909366648419183d092630789c0812b091c527801d0c1e184c325821f0bba419459e82cb012a092409984951371092630781fd9e1207f2123c5dd1dfe37c211eca950b362a4a11cc60f039d083e2d0820e846f2f0c2cd8bc4841f16745e4420994e6331203dc55500f507f60d1885283d724445db41bb891606ea0f4ca8d039225920f1c4350899071e1d588a882cb06fc022c1e3037e07a40228b3b02ca21344eb8b7901930324075416583d20c040228b3b006626ac2448b7903c202bc075404583d201144c286591716275c5bc81c7155e05261a9835d0b8501160f4862700660594180838b05060524321863f0c8e01143498c1d1f7907a60e38aaf218e28920b2c165124207a44a38b8083d315840df41e38ac22e020e3c1c716f206fc0eec83902a5071e0df803302a61294426849f167626ac07282b7006626ac0df8295052e28941008a74837f3c245c641bd8626003a027c39f009d06ee248801080ef17cc30880768033006462a406f803201ba0cbc0190cd5061600c8d5e82f70064642416f803219a2092c0190df9044e00c8f8a81fb16d40e884350146211207bcb931e06249a079c4a302a5038653489b681a7158442a40c9890a)) (q (ReplayFast.packedGroup 6 0x9ea071c033006d037e071864301bd038e7fb80ab8156112405580910abe163407183a901f6085c08482230db903ee2f180aa81e308bc3e040ab8cc21634055805d015d02ae04e80ab01220d5425886610b1a0bbc08a8c49015d02ae2c6866101220c441d284a719a602ba048c1810cde02740488fdf032e069c43a800f06b602ac3ee842f05aa2452048c0910cc2163407880ae812306046de8216807f157c3e08335006e141c07590d705ad00de2af87c1066a00fc321858d039e137c00b814d012222ec07d8121004a00a40db803682431e0c78280d708f6120c25784e9181e06cc0908314829b190c2c6841f01f6053200fc58d069a024c00f8643007e1fec26f801713fe03ec0ca80d4803f0d3417a801f05e50d5e86b80ea869b06043e0855f066a141c3e082d705e607cc4e582f5191a424c02243438aaa0cd219fc55f128e0cd219bc555037d0cd67848b86847b3c2411e40959e1202520f4cf0903d101ee784807a81ef3c2407b42a39e120a8a029cf0900a501ae784806a83673c240d9409f9e12027a020cf090081025e784809680033c2400040719e1201c2194cf090d2d0c9e78487fc86433c246dc42c19e120b0218fcf0907c10c56784882086173c2472c42919e120a42183cf0914ed0c0e784849a85ff3c245a042fd9e122e4a17bcf0914550bd67848a7a85e73c244d842f19e12295a176cf0915850ba67848b0e85c73c2450742dd9e12242216dcf0913250b5e7848b1a85973c2454e42c79e122cca162cf0911310afe7848972856b3c244b242ad9e122562155cf0913450aa678489f8853b3c2450e429b9e12246214ccf0911e50a3e7848a3a850b3c2453142839e1223aa13fcf09152909ee78489e684ef3c2453742739e12239a138cf09111d09b6784888a84d73c2443b42699e122202132c7e71ec9097e784805711422e1a11bcf091286166c4a040f381e603ba107c20f046d096e22e804484af190c1538098823f0be408f424d9f8e0112056c0ad06a5060602e818081ab0e6c06a4241898e011208fc1a7023d044e3968044815b0cb405c405d83420934323828904ae023478c824d0c8e0a247ff8257011a0c6412086d30d261b2c02e825b0c8218fc1a7835b0dd602ac35683f9015a3fec7c08112849b086c34986410c7e0d6c055826d051202ac32086470c7e190c0d281950cee0c540588add07f21de40cc41138842044a124c58b0cc202ba123c6050c7e1e7a06ac3a301a909165368a9e847311dc18342099d963b1c25a8e4483ef07dc559856303e507de0f9855b03eb271c0b2401f803e03620f9cf091569004e00982ac83db004c4c841e7802616e20eac0131409074e00988948397004c74d41c7802616da0dec013101d06ee00989ee833f004c361419780261512031c01300c5063e0098bd6830b004c7864163802627120aec01305c5055e0098872826b004c4fb412180261e12084c0131e45041600990e081f7004c2eb40e1802632a206fc01318a5034e009841c818f004c79440af8026193204cc0130c1902564d880df11650116022809480c31fec229404580c221fc04e855b037a01144e38b7280c301840d0809910fe03ac2ad88571afa034a04cc061034a018443f809902a606842544099802621fc32e8061013227bc588409990fe01844678b1115ee15842ad8563018e39bc5b68099175a2ecc5d44099813a026405780e1221a28c453f8295216503865b790310392246a063c0610c06055c26f85b51e321d9407d87c8815f0264082894e813321fc04a82010066156c2b08099173e26dc53f80af01c2401a057c09510fe156c04c8563175215845cf8153090604242778b96813321fc04a856302a6120c0308099034a13bc5cd4099812a21fc2b0865d006626945b68deb118a0cb4065891a812b2aac04a80330132031c4da40998066025443f8563137602bc2ce8098815f025443f80990c3e07cc04a80af129e21fc2b189bb060237ac43f8627012a0cb41988c6712b9041685a895c815f00cc04a80af1376041421e88d2820b00cc04a81051e022572082c22f0066025405789bb08b626b2079c59b13590256863887f0ac62dcc0798a1f012a04141ab82791272070c43f89d701d6271c09085270bce04d446a8b6a826b091443f412180c20e3c1c88b0904ee2432082c87f00c2171c1c2855b219e011443f40f3812a251c079834f036103ce08280f3125a02bc4e38930820b21fc2ad8013020a0254084887f0cb60ab42b180eb10fe196c86f8bad093e43745a44109802603ac43f865b055a437c24f89c7174e43745a24105802621fc32d82ad0ac6431c51a8aa71465025604a887e81e7156c43f40c78ac221fa05cc1ff0c520a9c0c7407d871e03aa03bc5e50ca501867848b7500ee018403e89d7015e031c2e48a3480ef02e4030807d13ae02bc0638a350cb609e446f8561145e156c0758a311afa1474503807713bd02be784856316e901860578f0910a6034c03080af105603cc863881481e702bc784807d10a6074c057883d0fe600cc401889101cf0e4407540af81d618645ba88a700fa039c05788892146287a073c13300c214ea03ec87f0ac601f40738a8300c223f455f40e780c22aac0a4806100fa29c447e8ab681b7160c082407d80fa031e03090c7155501f6063807d146a036c5198e090b31) (ReplayFast.packedGroup 6 0xcd409a8a790745045e0d08874813b02741794113828a045a02bc9a719f20aaa00ec01f034a015c0ca801d032e008204cc3710131015e0898033003e0cd40ab817100ae04d40e38167003e015c0e381bf118a04d20b8c643021205c415f41c7846600240594171866a251c09a416784f603ba089c01d032e069400f802181ee07da00ec335003e008424181c702e200c4089859503d2182c150804506ce059c00e8ea70346270a0f4c1710bc60caa0e3c2d7066a25c43e0411384b6044c1b3847b069a30f20cac649003e161412f4135803e044204bc01f056211a4018845700d20b744428789012e068c24341218a0617840b94119854e09e41a8832d0656058467a90b707a60cd42aa81bf1c121f044fd8d5a80c7007c321829b00660aac0908b3f023206fc0318109153e09e409a90b7066904d619b8119803e0a6c0908b3f0c86187c2ce81190212171454f4121803e0a6c01982ab0062055c2af8011066a134c0ca8841150d018e00f80810a3200c400884d3003e020403183d30afe165c328865711da1884196816121ee0a72031c0310022134c0314119802200c4269910a822f045c033801f020a0384332855f066a04d400f81050cca157c19a811701c200c40ca811909a6048208cc01f01020414332855f066a00c418488751302115c16a86070a061a441d9811905ed065600f803105362a1c14985e5040a0caa08bc10501c2007c0188161022e19942af8335026a065414d8a8709a620a20cac12d006104d601c801100d307240738068822f05840188117002204b6183905e822f04d40b08031032a00c4269801f0102040c0b08117053a188432884bd0b2e16741e98216822f20c4018c1710061038601989a7055603840b08a6d02e103860188033134e134c3d184e880cf019c00f8643015e10bc3d3834f01022b4c11a803102fe0c6c1af81a101c20d8c195812d0c1215fc2d8844104060c1c70e8ea11d82393418780c104ba0cea033cad30165018e14884b88063190c05780670062018c3058f070655018e27c80448063190c084801f069a0114062860b07a60d6421b843b038a1f0450580630061019e00f808115a602cc1ac80c506ce110403340f18532231415f40d599fa0f5c16b4083845e01de3e0859b030e053200fc01f00ee05c432181c7030e0cd411787c10a0e020c06a409385fa07dc22d82f680ef007c3218077003e061c0498643038e0cd411787c10a0e03562b690930731024e0c38335012603141e9822f19fa1f02049c01f01260cac114860b01660d340224093803e0d34783401f803e07a40c38335045e1f04283801f02e2114c06f832b0c160d9c1e98570806334540df401f845e024c00f8187066a1f0401880ab01be43dc67e83d7052900c601882fc8127007c0dd8035012500c600f85c1006206ec049c0930cc900c60c38335045e1f042cd80311c6a1fa2018c0d50f81007e69b801f045e03c40dd8665045a061c19a8161003e08bc3e080f1022e00c40cac4d320be2cfa08bc1a105a503c63e082fd01ab2ed416b401f82c200d406a87e909a608bc00f905f05d1007e019801e81ab03c41eb84bd1a6d024e0498035006606ec2c9819306ca06841af8195065602ec15780d5022d07a6114824f01660d7406241d98aaa1f040c4c1bf03ae3f3a0c3c337045e157c29b811f83ae3f3c3e040c582e20db204ac0c51781020e32180778b26031a02ac1a7008302541468077034a061c02081d90106025408f828480830a3401982f3051a01dc02a82bd008101561468189006601dc43a82f9001e07a40eb85b519b201520f4c11f0066025415d80d9050615540f44041812a01020c4c66303aa06220ecc28d07450626146803305e607641468077034a061c04a8083a14a0624139808305c5061e03b828d006609ac04a818704da047c1344187812a0362065c9b30d2501de1468663030e0764065833d065a00cc17980ab012a036415b823d00ed061e146803305e602ac04a90a5056e0b9c16185e9113a03c2020c2bb056e01040c380fa874700cc179428581b20a0c14290e304d90c4e6988e1b06fe3862173c0fb056d0af604a90a484d34294134428d89fa054a04ac095034a00cc0d382ef0ac606940198095034e0bbc2ad83130cc60b9c1468af3034a00cc04a81a705de156c15e439d894a054a1cdc9c7037d0e662cd82c6872f436c19a4095814e069c43a81a5013a02521cac2f905590e4e53c8268872318fc5b286fe871f1ccc0fb438d82c20d9a1c5c1ef08a10e2612d847c870f08fc116859486af00cc1ab82db128e0b7216ac17318d2187c1e985ab037d03ce07982d48703096c12040eb876a03aa1bfc3cf01d50dee1c380ea86f312340754375890a03aa1b8c4b308cd0dbe25983fa82fb12cc0be4045899201121b6c4cb00890d9e266804486c3133c022435d87c601121adc3eb00890d661f88044869b136c022417182e2011219cc641008901ee2b0807a80e7006c03942478c86091a11cc3750471003e019800e8033016c00c41b983722b9218aca1906690b563e082d50f8215540a642d3895e0b4a16ac56701e63f3c0df40dd83fe037214ac2e3218e0b2a13dcb99037d085e66781be839f272c13641b7853a0ce413b41b39d5238fc25a8eac830329e4171414d91920cd2090c48709d200e207dc297052a))) (q (q (ReplayFast.packedGroup 6 0x138c00a400f8002003c02a801d095e0cbc2b2401d801e000406d8564802b0d6c1c0400f801e06fc4e382fc801f157c19a81bf0a0a00040488356801716042b2400180660bcc0008037001d000617a8001052e0bfc84c81de8003003c00f82f5001e008400f800100ba0ac462881a110ea219c02581b680030084000802b03b6310403d808d0f82002c2e18fd501fd003e007855507360002007c07100e5000601082fd015600740008015001e00d414d803104ed00d60078035000200840728116801f003c0108033072a00740008015006642d415a4035806600740008015001e008401a82b500760bec85a82ac807700cc17e801d006a269c155802110ea015c84e8475067216241248321066900d6007802105f20074000801505cd00060078021006600041888114800300cc010800f006a008400783110002008417e801d09560d546248248806b0c44177400180420bf4055809b0066003c17983110066008417e80ab003a0bbc00083551bb20a8a00ec00f00ce0082007c2fd0ab200740df8315001d00762af82fc801f008417e800f10ea069c01082fd0abe0cd4019801d055602ac14d81c9074a129c730401d803a0e9401a401d85fa0084007801c806b0bf42af806b0669008601d82fd004201a414c83a3006a09c454f804f112227347098385068a0cd2034c3a3056200d4010830b0076036403b82f0804300d41d180690106005c0104083806a01a41d180831c2602b2039c939066901a61d181c300e601a4038c33503920442034c035009e0e8c0e180730562002c1c2806900e101ce1d18035002e073c1d1808301d2013c3c68385001601ca041c0830076024a035c0e708dd013e0fb803b006a025c04f83a30f82013c2cd80e90681013e3e0826d00d60cc4382811b080a195c0b083d3009d02b6781810e813f00ec03b8f030221025e3e0803b063e020c03b8a9f0b8a0a6a049c0771e060a6a041c27711fa2a7a01ac093026a0bd447e8093026a00ec0418a9f05320bc401982bf10ce21d401a801303461992049c1f71e06020e01d8137007604fc59f808304fe027c1a94083802a024c0fe403b80660bcc0fb89cb010600ec17a408381060bfc44881de8107025c0418a9e8063157c01840978106025c019829b067e0aaa04bc017010623f413b40838abe01ce07383348043401c01082ba80c705d41b34015802a007c040405380e60572026ced31c8e12d4767403f9ede0804055810303ae1f04026814c806f020c00b80ab05f900d655387c0802f00cc01f807701be007c17980170c160cac0b0805303bd005e0c38335045e007c03b803703a60bcc01f80171182004445c80350fd1005e00f81df05e613b4268801706c20584029cc3305fd00fe03b81d3045e00cc01f4037806e01dc3218053033e08bc071403780a601dc01b81610c86067c03180971e6e004204bc187066a08bc3e0803702c223244df905e80c70914176405380ee00dc0b0822f0f82007c32184bf00660bcc02982c500c6060a029cfdf007d00de11787c100ee037c0c383350c8630fc0298fdf006e0352029c077003e037c61f90f705e60cac14982b700a6431c1854077845e01dc3e0810d176606fc056813e812703941bc8dd880cf0c44020406385d203a4162404f89a20db2018d0a1066900760d38874802b00742c18014804309b40748276802b190c010810900620054031806702c204b2010c01d009e144c01d8021006200540318093055218840b982ed00660afc42e81fc812700ec0108093218e0b0a049c01d026a01a62aa827a809f190c00f808102121f0401d8021012500ee2af801c80430a9c010832b065a04d43d381f306a20bf2010c03302c2007c00e804f004200ea027c015003a157c0898555037e110c0f2811e8043157c08180208077007c0b18643010204243e08031002a018c22b81351e160b2c16d8119058d005600f801d0abe01a40e1804f007614d41d3801502da099c0ec4015803a007c03481c31fc200ec29a855f012e013c1d38d290066190c753832b1c1e03e45ef81ed059221d47a38267165a18a417082d9037e16d419483130272005204bc01d00d2070c027801f007614d41d38d291fc2190c04b8ea7065603e41338081021231fa04bc01f003a01a40e1804f007614d41d3816d04ce1f042af8555031100ee304803a80d300cc32180690212019c0b08031060e252c1794069819a00742af86650087190c063401d826a0cd400e80b901ba00c4019804300d2025c4a389a6812f042c2d28307021612ec0b086871eda1202034c33503923cdc4d34043803e00cc06e8031003a020409a833500c601a402181210a560724070404381ba018c0198043066a025c19040dd803e051400e80dd010102e60a2801f003a020405c80dd8b02008205cc145003a00c418380b90aa60e3c17b40b9803e007404080ef00620c1c05c80dd065a0a92077c1bf003a007c0408335006603bc2c0803102ae03c403184570c3e40cc0348a6d052607aa034c01d066a04d403489a682af0094014826681e30cd409a82f31e0a18ca077c01f003a020411a801f028a00cc0df8135066a055c78280f11e0618cc07741578066007c19a81bf0a0a010c0ab8327058214aa0abc145037e0cd409a88c51e060afa021c01d028a06ec0218664828b007400f82b305ee) (ReplayFast.packedGroup 6 0x88410d804708fa120462385fd009a036c00d8319110e3c4a014ced31daa193c75e401982d212d47294001805200e4005800900661144797844d03460f1c02f806701420dfc000815f00ca04a40518871006a0e02000c0a10072017c03380010bf617f40d180091e5e04cc005821b029e08841098003003204a420b80a3083203f412080ed17820964137803d1b9a3a8487f8a611cc500f621481650a7a37e47518e1f1b9e02f405b817a80330df46f98e5d1c2e3b2c05e81b5007a067400c80eb02c9028601c805f00ce00042fe81a309ce002479781331c323b4c0ce80a1043601d40a782131cbe0e0c6fa8003036a00f405e8abd00321aac1b486f5075e0c0c2368ec481433b4c01c80090066057c6b382511d8a04a405188711d9e0e0425a8bc11c8d019e0d180ab01ae04a40328d6704a23b12032c37d06fe359202fc1a300123cbc01c8ed91da2019c02f80ab01ae04a400f405f80be002c70d819d02ca03ac032406780123cbc76c803900663d1c00f8129014621c476b8381096a2f0472540659c3604cc0af8df70436084c05e89291cc2000c35181b5007a05ba021c2eb05ca0a9c048402980121144226809f00f617f42fc802908f6105c06340298012114404f844d00160f1c0148043010600e40058009020a072c0de8417041e3b3476a837d1db5010e0de85b48053002422880e1025e002c1e3802904263c440324029811a00e4005803300521fd4021406581c2023400580dd02ca28b400140298496028400e4027810225ec1b9857e804b03840198083078a009c4ad8106803700a400d8066802b0094004800b0072019401483c5002a22dc01c809f015a38b400d808d01ba0644010406580720054228404381ba008200ac431016200a400d8e2d002a114c04f81a3015a3c64042802101ba0e1c02140159c5a10bc05880290036110c4ff80650102024400a809d008207e443440158016006c0198e2d13fe019404d8165002a13bc3df81b90fb60dd448140658d220192067c0cf01ce0352015c02b07150006143800081d300ac10e40e38056205a070c1e10001037e01581ee81bb00ac11340db805606ba06cc02b1945035e394800081ab00ac4f040a180560282067c02b0d89032e0158c9a819300ac5e840b980560712059c5c7000102b686f8000815700ac79d40a78c72000204fc65b000102763138000813700ac0fb409780562a7a049c02b153502460158348811b00ac1a3408b80562b12042c02b0695020e01581a880ff00ac417407d8c76000203dc63d000101e601588f080ef18dc000407389460002038c49f000101ae2698b7680d30c5c0004067847e05e2031c02b0361018610780e7041501761098002806f02c4219803680af3c846cc40558002158c02b89ae809f00ac0d6404d860a0002008c011007601061808000802300040208011007613f40f040418056002454f8149167d00ee0158a9f218e2842015c0010056015401d81dd002100ee000856100020024020803b00ae01340278b8501ce436c34c8b8e80af002c0fa404f970a449c492404d805600ec45880e9167d005e00b836c8097039c8674041800206940d0802b019d00fe6c38d83096a351201dc001006600ac01d839d134e2654064816a807700040158153008212a201cc561000100ae00081530056128c05381aa806f3c3c1c040359782098a018c1bb00c100ae000865d02a618ec2b1802b014e114c22881d5030a02c411d4017802e0822015c0010056054c2518603019611fa015c00102a6128c015872f0c760b3c349402b8002029c2ea8176804300840158d7304a23b92015c37d04aa35da010cee11ae20dfc76f401d9ac63afc1bf82511d7a3c8475d401784c60954026401594421bc45be400fa19e0592005c55b000100262b18000800f000405381a8800300242aa80010012157c003801707360212003c00701ee157c004c01d0002005c00388fd05e9001e0fb800180aa001c00080091a6e310c17b400980420bd2000c021000e003c005803300020054018802b00121f0407980fb006a0e141d08396806b000400487c104b6093423d80d7095e0ae407a81c300c614441e983351f2a072411b402b806200540058555005500c6003800104b6008401982f305ce0684192401580160d0c00a82d700fa1024296807f21b6070c48087c0802b002c00080310013002400a403180660bcc010800f0002096c3e08507119215c411e83d3071a2092010c037000e002c019802100620d0a010c03300420cd41798111039214b401c838501ae00d201cc335224e027201ac00109020934241830709d100c600089a7051e00e40e4911b224e14a41c280d70bce11fc126860b060e0992015c033066a001c088802b03020b6a015c033066a001c088802b072609aa015c33500fa40d2003c00b0c52001c01f830c800f003c003845280431554005400780161554003401f9ad63b2412a8ed0800f0be40038079095e124c66940078016003c0ff82f9003a007c3e0803305120bcc19a800703863f2c09388c9065a314411e401f801208ac059401d866a0444019894705e5003e2ac800b8016157c007400b801606fc3e08d910669003e00581d700aa1f040df800f0a16000418384d101160e02007c00b03ae1e040df400b801e160c005400f8002003c31f8d96802b)) (q (ReplayFast.packedGroup 6 0x286c53c89170026082c4614007a18e01fa000c00f000e013c0008007002e00c2003c00d002a002401c8001002e004423d8007019a0a2c11a822d04622e0a003c00f000d004600a800b00ae0044006c00b001e00240068001002e033400a8481001e00147d1800b0012006420b844d01be07c404d81650666271c5144001800a0004273800f00c5000606e808d003a002c23480710d2a015c27b801b0712120423e80511092008400081f1003d00867758eed096a393a00fc3030de61a8400f837f1dce388455e8dfa803f35e46998abd1a45006e00580570022006a00ec09b218e288200dcf470041000600082ce80070014001859d001228a2001c0030066167400489ae8007431c00d8623002a1154001801b0b3a039c00f83790039007e23a80e5003b003c004807e803716740048039170900060ac80008033088c0004017814e000200ac07d000100467a3801107420e7c00a863f06720dbc1034015802200040538531015d004600080111e8e11dc0a8840b082e032c06c83670dfe029c057401180023d1c0198477027a05440058b37064607340bf818b06ce02fc1c88063018e006c10c85d504a611340f18421002e00040208085002a004400c8d0d198e139c5d8801d1a9e355c0248d3e803b331c01f8cdf1762007469781b31ac20b444e9401d816e318409286e70d0a1afc83e8d4c803335746a58d751aaa344c6178d38802b005400c801d096a38c475a8e971bbe3bac05b83c2803b38f472a8e431c7202246da40199cea38cc75b8eed1bca30bc74c401580323bda008c37f0022007c7488ddb1c563b8c00e8e7080230dfc0088db11c6e380c1218014803f12d47178e731d2a3774773801d818204e416880a48037087c00040178422000200ac1390ded00466a0837f1c81003e0348000800b0104000c00109fa002c0008063000a01dc016800902662fac229800f002a005c008401588a60ffc01780b5190219ec7f9808702fe036a008cdc504aa371a007c00100ee00b40bb80ae800b0024796800100c6003c0a38009000a10d461a4005800a002451c81fb03a1003e008821b002200240318d6d1ade00e410a8d59002a408c0074015828e0002008c00100c6004410681470029005e20d80ae802b001404e8a15151e0b9412b8fae80230014000806302660b340088d6f1d463b74732814b02aa387c6fc811d0d523e5c13e805c802300e400280111ada08946ac81fb001e0b7c3278d62801f0014349809d001200040318073026634c400a8d6500c2159c00b83c703ce180418e82a70b0e003a00bc0051aca067402d842d059a359c229836b07fe048c3518fc91a0235fc1ee8d0f1b7e35a200ac19d00b610b400282cd0752048c7e48d7f0832343a008c06302b60002007c005013a091c074818e800b00e4002800b001e00240b2809b00222e14511859d0666408c01581d11d8500460258164801f00ec0008073000a018a006c14102c9001627e80008007025c011847c800300e400d80090002000c070800b015a19240588005001a004471680c301b6191404e8f2f086a10bc0078015002e0a9c11780d30a46026200bc0390036000c04e8009015a1924322800101c2036c0588005001a00447978435085e003c00a84190186018c048817d032604f451c897f1a15005612080c50c0e182c2bf8052801f0024000800301c202b432480b1085e10d479780db001e03140e0400f800202c4004800301c2001400580ad0c9200340088385001e000c07080090072006c7978b77037201ac76c401181b60664797842f086202ec04790e5002d003600180e10012114a002c09d042603240214003800202c4005800903a2000c1c28001000a036c06f801b0072002c004842f0862114c4ff800d00c2020400880cf06fa3ba2006c453085e27fc2c2857f0d8e09d405d8521001900460308081019e3bba001c00101be00240018f2f086a25a2001c011000202c40058039003638b4101800301be10d42188a2d02c9004601c801b018604c401c80010036037c002806301b60024797843508620ea420b80110162002c7168203000604cc0af8313031608e41688883145228845dd804480230ea4716807505020a7c1bb802701b9001600080df000a000400d803900123cbc21a8443075225a2002c00101be0024002837d1e5e10d42188028800b0004058800b0036004404180150406000c097809f00f617fc06f803908423afc70d88dd019e09840cd832b007a06346fb8dcb00b235ac110821b0009004600080df003600e401981a3003a007c0af80350436084c00180251d7e37dc70d8e6111ba01bc008837b02750096000837d0862028200fc1a3003600e40058143026200940948067003d00d600e81330002037c0af821b0426000c01a8e171cba3aec0da80a8806b000400d803908860ea200ec0330072006c00e8f47013e01ec2ff85fd0002037c0058009034600940108f2f085e037412080950171007606187f5034621c200dc0010012006c05680e10c92018c06d80471d5e02cc3038435085e114c2bf80d108323c4c59180808037000400580df0d2a006c00e80dd006a011c02680370f35011e031810101b500de0008695006a037c01c804d0bfe00f4094810101722f0401b403d81b20caa01ac47d02be17f402680628037000406f80391e8e) (ReplayFast.packedGroup 3 0x1980390016001c001809b000a431c0004007800a003c02a8003000e218442e8a3c800f003c02a800301ce001c0958818800f431c04d40018002285a001c0010072001402a8015002e002400c800d0df6271c0018a411436141407390ab150a28340c288e48007271c00a8019001a1bec0048017007201540038003011629e40c28078800f000402a8007138e0034004803900222d6c0368b28802300044e380090a0a000c04b90ab0125000e00188c2800f271c0048006801b002402a800d06f2001c006837900720014007804b01c637aa003c005001e001c40d400d8002002400b8039000a14dc04b89c716b6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29352 : (runProg 6 (evenMask 217) (s29352,get4 s29352 0) p29352).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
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
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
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
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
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
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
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
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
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
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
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
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  intro h28 h30 h43 h46 h54 h58 h61 h63 h64 h79 h80 h84 h85 h94 h100 h104 h107 h110 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u104 (R u80 (R u71 Z369 71) 80) 104)
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u21 := (R u85 Z1023 85)
  have u40 := (R u104 Z2030 104)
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
  have u191 := (R Z3882 u208 208)
  have u69 := (R u85 (R u71 (R u65 Z232 65) 71) 85)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s29352 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4785,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z958,(R Z5450 u100 100),Z958,Z958⟩,⟨Z1931,Z6014,Z1931,Z1931⟩,⟨(R u121 Z2958 121),Z7179,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z263,Z4964,Z263,Z263⟩,⟨(R Z1207 u20 20),Z5562,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R Z2188 u110 110),Z6284,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3357,(R Z7591 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z479,(R Z5256 u100 100),Z479,Z479⟩,⟨(R u84 Z1429 84),(R Z5699 u100 100),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u104 (R u80 Z2500 80) 104),Z6664,(R u104 (R u80 Z2500 80) 104),(R u104 (R u80 Z2500 80) 104)⟩,Z3823⟩,⟨⟨Z657,(R Z5359 u100 100),Z657,Z657⟩,⟨(R u65 Z1704 65),(R (R Z5802 u43 43) u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2800 126),Z6860,(R u126 Z2800 126),(R u126 Z2800 126)⟩,(R Z4474 u100 100)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4816,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R (R Z5474 u43 43) u107 107),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1977,(R Z6064 u28 28),Z1977,Z1977⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7258,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u7 Z309 7),Z5017,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u121 Z1268 121),Z5609,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2281,Z6422,Z2281,Z2281⟩,⟨Z3422,(R Z7694 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R Z517 u43 43),(R (R Z5280 u43 43) u107 107),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R (R (R (R Z1471 u21 21) u30 30) u61 61) u157 157),Z5734,(R (R (R (R Z1471 u21 21) u30 30) u61 61) u157 157),(R (R (R (R Z1471 u21 21) u30 30) u61 61) u157 157)⟩,⟨(R u121 Z2551 121),(R Z6738 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z4062⟩,⟨⟨(R u80 Z796 80),Z5379,(R u80 Z796 80),(R u80 Z796 80)⟩,⟨Z1755,Z5824,Z1755,Z1755⟩,⟨(R u63 Z2836 63),Z6897,(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z4559⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4864,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1076,Z5496,Z1076,Z1076⟩,⟨(R u71 Z2023 71),Z6138,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7346,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u1 Z398 1),Z5040,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1328,Z5630,Z1328,Z1328⟩,⟨Z2332,Z6530,Z2332,Z2332⟩,⟨Z3500,(R Z7738 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z576,Z5308,Z576,Z576⟩,⟨Z1584,(R (R Z5759 u43 43) u107 107),Z1584,Z1584⟩,⟨(R u116 Z2640 116),Z6768,(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z4239⟩,⟨⟨(R u85 (R u65 Z856 65) 85),Z5399,(R u85 (R u65 Z856 65) 85),(R u85 (R u65 Z856 65) 85)⟩,⟨(R (R Z1813 u100 100) u107 107),Z5850,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2878,Z6985,Z2878,Z2878⟩,(R (R Z4614 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4889,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1146 7),Z5538,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2119 121),Z6206,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3305 126),(R Z7527 u28 28),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z453,Z5215,Z453,Z453⟩,⟨Z1385,(R (R (R Z5672 u43 43) u100 100) u107 107),Z1385,Z1385⟩,⟨(R (R Z2451 u79 79) u127 127),Z6586,(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3645,Z7772,Z3645,Z3645⟩⟩,⟨⟨Z599,Z5336,Z599,Z599⟩,⟨(R u80 Z1649 80),Z5780,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u116 (R u84 Z2707 84) 116),Z6838,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,(R (R Z4334 u43 43) u107 107)⟩,⟨⟨(R u84 Z906 84),Z5425,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1898,Z5968,Z1898,Z1898⟩,⟨(R u57 Z2939 57),Z7024,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4686⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4795,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z5457,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),Z6026,(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2962 121),Z7211,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z270,Z4976,Z270,Z270⟩,⟨(R u84 Z1219 84),Z5572,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2255,Z6370,Z2255,Z2255⟩,⟨Z3375,Z7597,Z3375,Z3375⟩⟩,⟨⟨Z483,Z5266,Z483,Z483⟩,⟨Z1433,Z5709,Z1433,Z1433⟩,⟨(R u57 Z2515 57),Z6708,(R u57 Z2515 57),(R u57 Z2515 57)⟩,(R (R Z3939 u43 43) u107 107)⟩,⟨⟨(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142),(R (R Z5364 u43 43) u107 107),(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142)⟩,⟨Z1718,(R (R Z5807 u43 43) u107 107),Z1718,Z1718⟩,⟨(R u126 Z2809 126),Z6870,(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R Z4498 u100 100)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4828,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u85 Z1051 85),(R (R Z5478 u43 43) u107 107),(R u85 Z1051 85),(R u85 Z1051 85)⟩,⟨(R u7 Z1995 7),Z6080,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3059 121),Z7268,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z5022 u43 43) u107 107),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u121 Z1276 121),Z5615,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2290 u100 100) u107 107),Z6436,(R (R Z2290 u100 100) u107 107),(R (R Z2290 u100 100) u107 107)⟩,⟨Z3428,Z7699,Z3428,Z3428⟩⟩,⟨⟨(R Z540 u79 79),Z5285,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u85 Z1490 85),Z5740,(R u85 Z1490 85),(R u85 Z1490 85)⟩,⟨(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),Z6744,(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178)⟩,Z4082⟩,⟨⟨(R u80 (R (R Z805 u72 72) u79 79) 80),(R (R Z5384 u43 43) u107 107),(R u80 (R (R Z805 u72 72) u79 79) 80),(R u80 (R (R Z805 u72 72) u79 79) 80)⟩,⟨(R Z1759 u100 100),Z5829,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2848,Z6910,Z2848,Z2848⟩,Z4582⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4869 u43 43) u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R (R Z1101 u21 21) u30 30) u54 54) u150 150),Z5506,(R (R (R (R Z1101 u21 21) u30 30) u54 54) u150 150),(R (R (R (R Z1101 u21 21) u30 30) u54 54) u150 150)⟩,⟨(R u104 Z2070 104),Z6156,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u126 Z3201 126),(R Z7356 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u65 Z422 65),Z5047,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1339 u94 94),Z5645,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R Z2344 u110 110),(R Z6538 u28 28),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3506,(R Z7744 u28 28),Z3506,Z3506⟩⟩,⟨⟨Z580,Z5316,Z580,Z580⟩,⟨(R (R Z1603 u79 79) u127 127),Z5765,(R (R Z1603 u79 79) u127 127),(R (R Z1603 u79 79) u127 127)⟩,⟨(R u116 Z2646 116),Z6799,(R u116 Z2646 116),(R u116 Z2646 116)⟩,(R Z4266 u100 100)⟩,⟨⟨Z882,Z5404,Z882,Z882⟩,⟨(R Z1817 u107 107),Z5857,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64) u184 184),(R Z6995 u28 28),(R (R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64) u184 184),(R (R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64) u184 184)⟩,Z4630⟩⟩,⟨⟨⟨Z156,Z4933,Z156,Z156⟩,⟨(R u71 Z1163 71),Z5545,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2136,Z6224,Z2136,Z2136⟩,⟨Z3319,Z7532,Z3319,Z3319⟩⟩,⟨⟨Z459,Z5231,Z459,Z459⟩,⟨Z1390,(R (R (R Z5676 u43 43) u100 100) u107 107),Z1390,Z1390⟩,⟨(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),Z6602,(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176)⟩,⟨Z3661,Z7781,Z3661,Z3661⟩⟩,⟨⟨Z621,Z5342,Z621,Z621⟩,⟨Z1659,Z5786,Z1659,Z1659⟩,⟨Z2731,(R Z6842 u28 28),Z2731,Z2731⟩,Z4371⟩,⟨⟨Z910,(R Z5431 u100 100),Z910,Z910⟩,⟨Z1903,Z5986,Z1903,Z1903⟩,⟨(R u57 Z2946 57),Z7044,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4714⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4800,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R (R Z5464 u43 43) u107 107),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1956,Z6034,Z1956,Z1956⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7241,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z292,(R Z4996 u100 100),Z292,Z292⟩,⟨(R Z1232 u72 72),Z5581,(R Z1232 u72 72),(R Z1232 u72 72)⟩,⟨Z2259,Z6400,Z2259,Z2259⟩,⟨Z3384,Z7612,Z3384,Z3384⟩⟩,⟨⟨Z487,Z5271,Z487,Z487⟩,⟨(R u84 Z1437 84),(R (R Z5717 u43 43) u107 107),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u121 Z2535 121),Z6724,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z4010⟩,⟨⟨(R u80 Z689 80),Z5370,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1726,(R (R Z5812 u43 43) u107 107),Z1726,Z1726⟩,⟨(R u126 Z2816 126),Z6887,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R (R Z4519 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4836,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u85 Z1060 85),Z5483,(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z6108,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),Z7279,(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z5026 u43 43) u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1288,(R (R Z5621 u43 43) u107 107),Z1288,Z1288⟩,⟨(R Z2294 u100 100),Z6500,(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3445,Z7708,Z3445,Z3445⟩⟩,⟨⟨(R (R Z545 u79 79) u107 107),Z5289,(R (R Z545 u79 79) u107 107),(R (R Z545 u79 79) u107 107)⟩,⟨(R u63 Z1557 63),Z5748,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u116 Z2598 116),(R Z6754 u28 28),(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z4099⟩,⟨⟨(R u80 (R (R Z809 u72 72) u79 79) 80),(R (R Z5388 u43 43) u107 107),(R u80 (R (R Z809 u72 72) u79 79) 80),(R u80 (R (R Z809 u72 72) u79 79) 80)⟩,⟨(R Z1764 u100 100),Z5835,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2863,Z6925,Z2863,Z2863⟩,(R (R Z4594 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4873 u43 43) u107 107),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1114,Z5515,Z1114,Z1114⟩,⟨(R u104 (R (R Z2081 u72 72) u100 100) 104),Z6172,(R u104 (R (R Z2081 u72 72) u100 100) 104),(R u104 (R (R Z2081 u72 72) u100 100) 104)⟩,⟨(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),Z7367,(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u65 Z430 65),Z5198,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1358,(R Z5656 u100 100),Z1358,Z1358⟩,⟨Z2401,(R Z6554 u28 28),Z2401,Z2401⟩,⟨Z3550,(R Z7750 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R u80 Z584 80),Z5320,(R u80 Z584 80),(R u80 Z584 80)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z5770,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u116 Z2693 116),(R Z6808 u28 28),(R u116 Z2693 116),(R u116 Z2693 116)⟩,(R (R Z4278 u43 43) u107 107)⟩,⟨⟨(R u84 Z894 84),Z5412,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1833,Z5866,Z1833,Z1833⟩,⟨(R u104 Z2912 104),Z7003,(R u104 Z2912 104),(R u104 Z2912 104)⟩,Z4651⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4947,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u85 (R u71 Z1171 71) 85),(R (R Z5552 u43 43) u107 107),(R u85 (R u71 Z1171 71) 85),(R u85 (R u71 Z1171 71) 85)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6252,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3323,Z7546,Z3323,Z3323⟩⟩,⟨⟨Z467,Z5244,Z467,Z467⟩,⟨Z1421,(R Z5683 u100 100),Z1421,Z1421⟩,⟨(R u104 Z2485 104),Z6626,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3670,Z7795,Z3670,Z3670⟩⟩,⟨⟨Z635,Z5349,Z635,Z635⟩,⟨(R u65 Z1689 65),(R (R Z5792 u43 43) u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R (R Z2744 u21 21) u54 54) u61 61) u181 181),Z6848,(R (R (R (R Z2744 u21 21) u54 54) u61 61) u181 181),(R (R (R (R Z2744 u21 21) u54 54) u61 61) u181 181)⟩,Z4406⟩,⟨⟨(R Z938 u20 20),Z5435,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1911,Z5994,Z1911,Z1911⟩,⟨(R u121 Z2950 121),Z7120,(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R (R Z4742 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4808,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z5469,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u104 Z1963 104),Z6052,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7250 u28 28),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),Z5010,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u57 Z1245 57),(R Z5596 u100 100),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2264 u43 43),(R Z6412 u28 28),(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3390,Z7627,Z3390,Z3390⟩⟩,⟨⟨Z491,Z5275,Z491,Z491⟩,⟨Z1443,(R (R Z5722 u43 43) u107 107),Z1443,Z1443⟩,⟨(R u121 Z2544 121),Z6731,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z4042⟩,⟨⟨(R u7 Z720 7),Z5375,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1737,Z5819,Z1737,Z1737⟩,⟨Z2826,Z6892,Z2826,Z2826⟩,Z4539⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4845 u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u85 (R Z1072 u69 69) 85),Z5491,(R u85 (R Z1072 u69 69) 85),(R u85 (R Z1072 u69 69) 85)⟩,⟨(R u71 Z2018 71),Z6128,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u116 Z3115 116),Z7316,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R u7 Z340 7),Z5032,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5626,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6512,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3488,Z7731,Z3488,Z3488⟩⟩,⟨⟨Z555,Z5298,Z555,Z555⟩,⟨(R u63 Z1566 63),(R (R Z5755 u43 43) u107 107),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2626,Z6758,Z2626,Z2626⟩,Z4115⟩,⟨⟨(R u65 Z845 65),Z5393,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1787 u43 43),Z5843,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2874,Z6931,Z2874,Z2874⟩,(R (R Z4602 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4879,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1129,(R (R (R Z5523 u43 43) u100 100) u107 107),Z1129,Z1129⟩,⟨(R u57 Z2091 57),(R Z6194 u28 28),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 Z3301 126),Z7494,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z443,Z5206,Z443,Z443⟩,⟨Z1374,(R (R (R Z5663 u43 43) u100 100) u107 107),Z1374,Z1374⟩,⟨(R Z2423 u43 43),(R Z6568 u28 28),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3639,(R Z7763 u28 28),Z3639,Z3639⟩⟩,⟨⟨(R u80 Z589 80),Z5325,(R u80 Z589 80),(R u80 Z589 80)⟩,⟨Z1637,Z5775,Z1637,Z1637⟩,⟨(R u116 (R u84 Z2699 84) 116),(R Z6829 u28 28),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,Z4299⟩,⟨⟨(R u84 Z902 84),Z5420,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1885,Z5958,Z1885,Z1885⟩,⟨(R u116 (R u104 Z2921 104) 116),Z7012,(R u116 (R u104 Z2921 104) 116),(R u116 (R u104 Z2921 104) 116)⟩,Z4667⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4956,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1197,(R (R Z5556 u43 43) u107 107),Z1197,Z1197⟩,⟨Z2177,Z6268,Z2177,Z2177⟩,⟨Z3351,Z7581,Z3351,Z3351⟩⟩,⟨⟨Z473,(R Z5251 u100 100),Z473,Z473⟩,⟨(R u84 Z1425 84),(R Z5690 u100 100),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u80 Z2490 80),Z6642,(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3752,Z7827,Z3752,Z3752⟩⟩,⟨⟨(R (R Z649 u69 69) u79 79),(R Z5355 u100 100),(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨(R u65 Z1698 65),(R (R Z5797 u43 43) u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u85 Z2758 85),Z6853,(R u85 Z2758 85),(R u85 Z2758 85)⟩,(R (R Z4434 u43 43) u107 107)⟩,⟨⟨(R u84 Z945 84),Z5441,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1921 u69 69),Z6002,(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨(R u121 Z2954 121),(R Z7136 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4749⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4790 u43 43) u107 107),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z969,(R Z5452 u100 100),Z969,Z969⟩,⟨(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),Z6016,(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2959 121),Z7181,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z267,Z4969,Z267,Z267⟩,⟨(R u84 Z1209 84),Z5563,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2242,Z6292,Z2242,Z2242⟩,⟨Z3359,(R Z7593 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z480,(R (R Z5259 u43 43) u107 107),Z480,Z480⟩,⟨Z1430,(R Z5702 u100 100),Z1430,Z1430⟩,⟨Z2507,Z6672,Z2507,Z2507⟩,Z3854⟩,⟨⟨(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142),(R Z5360 u100 100),(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142)⟩,⟨Z1706,(R (R Z5803 u43 43) u107 107),Z1706,Z1706⟩,⟨(R u126 Z2803 126),Z6863,(R u126 Z2803 126),(R u126 Z2803 126)⟩,(R (R (R Z4478 u43 43) u100 100) u107 107)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4817 u43 43) u107 107),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R (R Z5475 u43 43) u107 107),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R u7 Z1990 7),Z6066,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3033 57),Z7261,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z312 7),Z5018,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u121 Z1270 121),Z5610,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2284,Z6424,Z2284,Z2284⟩,⟨Z3424,(R Z7696 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R Z518 u43 43),(R (R Z5281 u43 43) u107 107),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R (R (R (R Z1472 u21 21) u30 30) u61 61) u157 157),Z5736,(R (R (R (R Z1472 u21 21) u30 30) u61 61) u157 157),(R (R (R (R Z1472 u21 21) u30 30) u61 61) u157 157)⟩,⟨Z2556,Z6739,Z2556,Z2556⟩,Z4067⟩,⟨⟨(R u80 Z797 80),Z5380,(R u80 Z797 80),(R u80 Z797 80)⟩,⟨Z1756,Z5825,Z1756,Z1756⟩,⟨Z2838,Z6898,Z2838,Z2838⟩,Z4566⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4865,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1088,Z5497,Z1088,Z1088⟩,⟨(R u104 Z2058 104),Z6142,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7349,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u65 Z415 65),Z5042,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1336 u94 94),Z5636,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2336,Z6532,Z2336,Z2336⟩,⟨Z3501,(R Z7740 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u80 Z577 80),Z5310,(R u80 Z577 80),(R u80 Z577 80)⟩,⟨Z1590,Z5762,Z1590,Z1590⟩,⟨(R u116 Z2642 116),(R Z6769 u28 28),(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z4246⟩,⟨⟨Z864,Z5400,Z864,Z864⟩,⟨(R Z1814 u100 100),Z5853,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64) u184 184),(R Z6992 u28 28),(R (R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64) u184 184),(R (R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64) u184 184)⟩,(R (R Z4615 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4899,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1148 7),Z5540,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2126 121),Z6208,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3306 126),(R Z7528 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z454,Z5218,Z454,Z454⟩,⟨Z1386,(R (R (R Z5673 u43 43) u100 100) u107 107),Z1386,Z1386⟩,⟨(R (R (R Z2452 u79 79) u107 107) u127 127),Z6588,(R (R (R Z2452 u79 79) u107 107) u127 127),(R (R (R Z2452 u79 79) u107 107) u127 127)⟩,⟨Z3647,Z7776,Z3647,Z3647⟩⟩,⟨⟨Z606,Z5337,Z606,Z606⟩,⟨(R u80 Z1651 80),Z5781,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u116 (R u84 Z2710 84) 116),(R Z6839 u28 28),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,Z4339⟩,⟨⟨Z907,Z5426,Z907,Z907⟩,⟨Z1899,Z5974,Z1899,Z1899⟩,⟨(R u57 Z2940 57),Z7026,(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4687⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4796,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z1001 84),Z5460,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u104 Z1951 104),Z6028,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u121 Z2963 121),(R Z7217 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z272,Z4977,Z272,Z272⟩,⟨(R u84 Z1221 84),Z5574,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2256,Z6374,Z2256,Z2256⟩,⟨Z3376,Z7601,Z3376,Z3376⟩⟩,⟨⟨Z484,(R (R Z5268 u43 43) u107 107),Z484,Z484⟩,⟨(R u84 Z1434 84),Z5712,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u57 Z2518 57),Z6713,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3974⟩,⟨⟨(R u80 Z679 80),Z5367,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1720,(R (R Z5808 u43 43) u107 107),Z1720,Z1720⟩,⟨(R u126 Z2812 126),Z6878,(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R Z4502 u100 100)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4830,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u85 Z1053 85),(R (R Z5479 u43 43) u107 107),(R u85 Z1053 85),(R u85 Z1053 85)⟩,⟨(R u7 Z1996 7),Z6086,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z3069 u107 107) u127 127),Z7272,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z5023 u43 43) u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1277 121),(R (R Z5617 u43 43) u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2291 u107 107),Z6440,(R Z2291 u107 107),(R Z2291 u107 107)⟩,⟨Z3430,Z7701,Z3430,Z3430⟩⟩,⟨⟨(R (R Z541 u79 79) u107 107),Z5286,(R (R Z541 u79 79) u107 107),(R (R Z541 u79 79) u107 107)⟩,⟨(R Z1496 u94 94),Z5741,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z6747,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,Z4083⟩,⟨⟨(R u80 (R (R Z806 u72 72) u79 79) 80),(R (R Z5385 u43 43) u107 107),(R u80 (R (R Z806 u72 72) u79 79) 80),(R u80 (R (R Z806 u72 72) u79 79) 80)⟩,⟨(R Z1760 u100 100),Z5830,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2852,Z6913,Z2852,Z2852⟩,Z4583⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4870 u43 43) u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u85 Z1103 85),(R Z5509 u100 100),(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨(R u104 (R (R Z2078 u72 72) u100 100) 104),Z6158,(R u104 (R (R Z2078 u72 72) u100 100) 104),(R u104 (R (R Z2078 u72 72) u100 100) 104)⟩,⟨(R u126 Z3204 126),(R Z7358 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u65 Z424 65),Z5052,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1340 u94 94),Z5648,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R Z2345 u110 110),(R Z6542 u28 28),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3545,(R Z7745 u28 28),Z3545,Z3545⟩⟩,⟨⟨Z581,Z5317,Z581,Z581⟩,⟨(R (R Z1604 u79 79) u127 127),Z5766,(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R u116 Z2647 116),Z6800,(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z4271⟩,⟨⟨(R Z885 u20 20),Z5405,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1820,Z5858,Z1820,Z1820⟩,⟨(R u116 Z2905 116),(R Z6997 u28 28),(R u116 Z2905 116),(R u116 Z2905 116)⟩,Z4639⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4935,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u71 Z1165 71),Z5547,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2140,Z6232,Z2140,Z2140⟩,⟨Z3320,Z7535,Z3320,Z3320⟩⟩,⟨⟨Z460,Z5233,Z460,Z460⟩,⟨Z1391,(R (R (R Z5677 u43 43) u100 100) u107 107),Z1391,Z1391⟩,⟨(R (R (R (R Z2477 u16 16) u46 46) u64 64) u176 176),Z6614,(R (R (R (R Z2477 u16 16) u46 46) u64 64) u176 176),(R (R (R (R Z2477 u16 16) u46 46) u64 64) u176 176)⟩,⟨Z3663,Z7783,Z3663,Z3663⟩⟩,⟨⟨Z625,(R (R Z5343 u43 43) u107 107),Z625,Z625⟩,⟨(R u1 Z1663 1),(R (R Z5789 u43 43) u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z6844 u28 28),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,Z4379⟩,⟨⟨Z915,Z5432,Z915,Z915⟩,⟨Z1905,Z5988,Z1905,Z1905⟩,⟨(R u57 Z2947 57),Z7045,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4715⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4803,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z5465,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1957,Z6036,Z1957,Z1957⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7244,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z293,(R Z5000 u100 100),Z293,Z293⟩,⟨Z1235,Z5582,Z1235,Z1235⟩,⟨Z2260,Z6406,Z2260,Z2260⟩,⟨Z3385,Z7614,Z3385,Z3385⟩⟩,⟨⟨Z488,Z5272,Z488,Z488⟩,⟨(R u84 Z1438 84),(R (R Z5718 u43 43) u107 107),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u121 Z2538 121),Z6725,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z4011⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z5371,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1729,(R (R Z5814 u43 43) u107 107),Z1729,Z1729⟩,⟨(R u126 Z2818 126),Z6888,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4523⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4840 u43 43) u100 100) u107 107),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u85 Z1064 85),Z5484,(R u85 Z1064 85),(R u85 Z1064 85)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6118,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),Z7287,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R (R (R u71 (R Z333 u69 69) 71) u72 72) u79 79),(R (R Z5027 u43 43) u107 107),(R (R (R u71 (R Z333 u69 69) 71) u72 72) u79 79),(R (R (R u71 (R Z333 u69 69) 71) u72 72) u79 79)⟩,⟨Z1296,(R (R Z5622 u43 43) u107 107),Z1296,Z1296⟩,⟨Z2295,Z6502,Z2295,Z2295⟩,⟨Z3446,Z7714,Z3446,Z3446⟩⟩,⟨⟨Z546,Z5290,Z546,Z546⟩,⟨(R u63 Z1560 63),Z5750,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u116 Z2602 116),Z6755,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z4106⟩,⟨⟨Z811,Z5390,Z811,Z811⟩,⟨Z1765,Z5839,Z1765,Z1765⟩,⟨Z2864,Z6926,Z2864,Z2864⟩,(R (R Z4595 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4874 u43 43) u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1118,Z5516,Z1118,Z1118⟩,⟨(R u104 (R (R Z2082 u72 72) u100 100) 104),Z6180,(R u104 (R (R Z2082 u72 72) u100 100) 104),(R u104 (R (R Z2082 u72 72) u100 100) 104)⟩,⟨(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),Z7379,(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u65 Z431 65),Z5200,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1361,(R Z5657 u100 100),Z1361,Z1361⟩,⟨(R u63 Z2404 63),(R Z6556 u28 28),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3611,(R Z7751 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R u80 Z585 80),Z5321,(R u80 Z585 80),(R u80 Z585 80)⟩,⟨(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160),Z5771,(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u116 Z2694 116),Z6811,(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z4290⟩,⟨⟨Z897,Z5413,Z897,Z897⟩,⟨Z1871,Z5869,Z1871,Z1871⟩,⟨(R u104 Z2914 104),Z7005,(R u104 Z2914 104),(R u104 Z2914 104)⟩,Z4663⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4948,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u71 Z1172 71),(R (R Z5553 u43 43) u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z6256 u28 28),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3324,Z7549,Z3324,Z3324⟩⟩,⟨⟨Z469,Z5245,Z469,Z469⟩,⟨(R u84 Z1422 84),(R Z5685 u100 100),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u80 Z2487 80),Z6628,(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3725,Z7800,Z3725,Z3725⟩⟩,⟨⟨Z644,Z5350,Z644,Z644⟩,⟨(R u65 Z1692 65),(R (R Z5793 u43 43) u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2748,Z6849,Z2748,Z2748⟩,Z4407⟩,⟨⟨(R Z940 u20 20),Z5437,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1914,Z5996,Z1914,Z1914⟩,⟨(R u121 Z2951 121),(R Z7129 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4743⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4810,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z5470,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u104 Z1966 104),Z6058,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u57 Z3020 57),(R Z7253 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z5013,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R u57 Z1248 57),Z5605,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2265 u43 43),Z6416,(R Z2265 u43 43),(R Z2265 u43 43)⟩,⟨Z3412,(R Z7689 u28 28),Z3412,Z3412⟩⟩,⟨⟨Z492,(R (R Z5277 u43 43) u107 107),Z492,Z492⟩,⟨Z1447,(R (R Z5723 u43 43) u107 107),Z1447,Z1447⟩,⟨(R u121 Z2547 121),Z6734,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z4055⟩,⟨⟨(R u7 Z722 7),Z5376,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1743,Z5820,Z1743,Z1743⟩,⟨(R u63 Z2827 63),Z6893,(R u63 Z2827 63),(R u63 Z2827 63)⟩,Z4543⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4859 u43 43) u107 107),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u85 (R Z1073 u69 69) 85),Z5492,(R u85 (R Z1073 u69 69) 85),(R u85 (R Z1073 u69 69) 85)⟩,⟨(R u71 Z2019 71),(R Z6132 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u116 Z3117 116),(R Z7322 u28 28),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z387,Z5033,Z387,Z387⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5627,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z6518,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3489,(R Z7733 u28 28),Z3489,Z3489⟩⟩,⟨⟨Z561,Z5299,Z561,Z561⟩,⟨Z1574,(R (R Z5756 u43 43) u107 107),Z1574,Z1574⟩,⟨Z2631,Z6760,Z2631,Z2631⟩,(R Z4206 u100 100)⟩,⟨⟨(R u65 Z847 65),Z5394,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1788,Z5844,Z1788,Z1788⟩,⟨(R Z2875 u127 127),(R Z6961 u28 28),(R Z2875 u127 127),(R Z2875 u127 127)⟩,(R (R Z4603 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4881,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1135 7),(R Z5526 u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2093 57),(R Z6196 u28 28),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 Z3302 126),Z7515,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z446,Z5209,Z446,Z446⟩,⟨Z1378,(R Z5664 u100 100),Z1378,Z1378⟩,⟨Z2429,Z6572,Z2429,Z2429⟩,⟨Z3641,(R Z7765 u28 28),Z3641,Z3641⟩⟩,⟨⟨(R u80 Z590 80),Z5330,(R u80 Z590 80),(R u80 Z590 80)⟩,⟨(R u80 Z1638 80),Z5776,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u116 (R u84 Z2701 84) 116),Z6830,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,Z4306⟩,⟨⟨(R u84 Z903 84),Z5421,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1893,Z5960,Z1893,Z1893⟩,⟨(R u116 Z2922 116),Z7016,(R u116 Z2922 116),(R u116 Z2922 116)⟩,Z4679⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4957 u43 43) u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1202,(R (R Z5557 u43 43) u107 107),Z1202,Z1202⟩,⟨(R Z2183 u110 110),Z6270,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3352,(R Z7588 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z476,(R Z5252 u100 100),Z476,Z476⟩,⟨Z1426,(R Z5691 u100 100),Z1426,Z1426⟩,⟨(R u104 Z2497 104),Z6644,(R u104 Z2497 104),(R u104 Z2497 104)⟩,Z3756⟩,⟨⟨(R Z650 u69 69),(R Z5356 u100 100),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u65 Z1700 65),(R (R Z5798 u43 43) u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u85 Z2761 85),Z6855,(R u85 Z2761 85),(R u85 Z2761 85)⟩,(R (R Z4435 u43 43) u107 107)⟩,⟨⟨(R u84 Z948 84),(R (R (R Z5445 u43 43) u100 100) u107 107),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1922 u69 69),Z6004,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u121 Z2955 121),Z7138,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4775 u43 43) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4791,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z997 84),(R (R Z5455 u43 43) u107 107),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),Z6018,(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2960 121),Z7185,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z268,Z4973,Z268,Z268⟩,⟨Z1212,Z5566,Z1212,Z1212⟩,⟨Z2253,Z6352,Z2253,Z2253⟩,⟨Z3372,(R Z7594 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z481,Z5262,Z481,Z481⟩,⟨(R u84 Z1431 84),(R Z5703 u100 100),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u57 Z2509 57),Z6690,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3866⟩,⟨⟨(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142),(R Z5361 u100 100),(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142)⟩,⟨Z1712,(R (R Z5804 u43 43) u107 107),Z1712,Z1712⟩,⟨(R u126 Z2806 126),Z6865,(R u126 Z2806 126),(R u126 Z2806 126)⟩,(R Z4486 u100 100)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4822,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1017 84),(R (R Z5476 u43 43) u107 107),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u7 Z1992 7),Z6068,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3046 121),Z7262,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z314 7),Z5019,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u121 Z1271 121),Z5611,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2287,Z6428,Z2287,Z2287⟩,⟨Z3425,Z7697,Z3425,Z3425⟩⟩,⟨⟨(R Z519 u43 43),(R (R Z5282 u43 43) u107 107),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u85 Z1484 85),Z5738,(R u85 Z1484 85),(R u85 Z1484 85)⟩,⟨Z2560,Z6740,Z2560,Z2560⟩,Z4071⟩,⟨⟨(R u80 Z800 80),(R (R Z5382 u43 43) u107 107),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1757,Z5826,Z1757,Z1757⟩,⟨(R u63 Z2839 63),Z6900,(R u63 Z2839 63),(R u63 Z2839 63)⟩,Z4567⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4866,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R (R (R Z1098 u21 21) u30 30) u54 54) u150 150),Z5501,(R (R (R (R Z1098 u21 21) u30 30) u54 54) u150 150),(R (R (R (R Z1098 u21 21) u30 30) u54 54) u150 150)⟩,⟨(R u104 Z2059 104),Z6144,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R u126 Z3195 126),(R Z7354 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u65 Z418 65),Z5043,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1337 u94 94),Z5640,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2339,(R Z6534 u28 28),Z2339,Z2339⟩,⟨Z3503,(R Z7741 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u80 Z578 80),Z5314,(R u80 Z578 80),(R u80 Z578 80)⟩,⟨(R Z1600 u79 79),Z5763,(R Z1600 u79 79),(R Z1600 u79 79)⟩,⟨(R u116 Z2644 116),Z6772,(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z4247⟩,⟨⟨Z869,Z5401,Z869,Z869⟩,⟨(R (R Z1815 u100 100) u107 107),Z5854,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R Z6993 u28 28),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184)⟩,Z4623⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4901,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1149 7),(R (R Z5542 u43 43) u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2128 121),Z6212,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3315 u127 127),(R Z7530 u28 28),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z456,Z5219,Z456,Z456⟩,⟨Z1388,(R (R (R Z5674 u43 43) u100 100) u107 107),Z1388,Z1388⟩,⟨(R (R (R Z2453 u79 79) u107 107) u127 127),Z6592,(R (R (R Z2453 u79 79) u107 107) u127 127),(R (R (R Z2453 u79 79) u107 107) u127 127)⟩,⟨Z3649,Z7778,Z3649,Z3649⟩⟩,⟨⟨Z609,Z5338,Z609,Z609⟩,⟨(R u80 Z1652 80),Z5783,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u116 (R Z2713 u100 100) 116),(R Z6840 u28 28),(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩,Z4354⟩,⟨⟨Z908,Z5427,Z908,Z908⟩,⟨Z1900,Z5978,Z1900,Z1900⟩,⟨(R u57 Z2941 57),Z7031,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4694⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4797,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z5461,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u104 Z1953 104),Z6030,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u121 Z2964 121),Z7220,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z290,Z4987,Z290,Z290⟩,⟨Z1223,Z5575,Z1223,Z1223⟩,⟨Z2257,Z6380,Z2257,Z2257⟩,⟨Z3378,Z7605,Z3378,Z3378⟩⟩,⟨⟨Z485,Z5269,Z485,Z485⟩,⟨(R u84 Z1435 84),Z5713,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u57 Z2524 57),Z6715,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3975⟩,⟨⟨(R u80 Z680 80),Z5368,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1723,(R (R Z5809 u43 43) u107 107),Z1723,Z1723⟩,⟨(R u126 Z2813 126),Z6884,(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R Z4506 u100 100)⟩⟩,⟨⟨⟨Z35,Z4832,Z35,Z35⟩,⟨(R u85 Z1054 85),Z5481,(R u85 Z1054 85),(R u85 Z1054 85)⟩,⟨(R u7 Z1997 7),Z6092,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3071,Z7274,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z5024 u43 43) u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1279 121),(R (R Z5619 u43 43) u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2292 u100 100) u107 107),Z6448,(R (R Z2292 u100 100) u107 107),(R (R Z2292 u100 100) u107 107)⟩,⟨Z3441,Z7702,Z3441,Z3441⟩⟩,⟨⟨(R Z543 u107 107),Z5287,(R Z543 u107 107),(R Z543 u107 107)⟩,⟨Z1553,Z5743,Z1553,Z1553⟩,⟨(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),Z6748,(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178)⟩,(R (R Z4086 u43 43) u107 107)⟩,⟨⟨(R u80 (R Z807 u79 79) 80),(R (R Z5386 u43 43) u107 107),(R u80 (R Z807 u79 79) 80),(R u80 (R Z807 u79 79) 80)⟩,⟨(R Z1761 u100 100),Z5832,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2854,(R Z6922 u28 28),Z2854,Z2854⟩,(R (R Z4590 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4871 u43 43) u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u85 Z1105 85),(R (R Z5512 u43 43) u107 107),(R u85 Z1105 85),(R u85 Z1105 85)⟩,⟨(R u104 (R (R Z2079 u72 72) u100 100) 104),Z6166,(R u104 (R (R Z2079 u72 72) u100 100) 104),(R u104 (R (R Z2079 u72 72) u100 100) 104)⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),(R Z7359 u28 28),(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨(R u65 Z427 65),Z5054,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1341,Z5650,Z1341,Z1341⟩,⟨(R Z2346 u110 110),(R Z6546 u28 28),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3546,(R Z7747 u28 28),Z3546,Z3546⟩⟩,⟨⟨Z582,(R (R Z5318 u43 43) u107 107),Z582,Z582⟩,⟨(R (R Z1605 u79 79) u127 127),Z5768,(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨(R u116 Z2649 116),Z6805,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z4274⟩,⟨⟨(R Z887 u20 20),Z5406,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1822,Z5860,Z1822,Z1822⟩,⟨(R u116 Z2909 116),(R Z6998 u28 28),(R u116 Z2909 116),(R u116 Z2909 116)⟩,Z4641⟩⟩,⟨⟨⟨Z163,Z4944,Z163,Z163⟩,⟨(R u85 (R u71 Z1167 71) 85),Z5548,(R u85 (R u71 Z1167 71) 85),(R u85 (R u71 Z1167 71) 85)⟩,⟨Z2151,Z6240,Z2151,Z2151⟩,⟨Z3321,Z7536,Z3321,Z3321⟩⟩,⟨⟨Z462,(R (R Z5238 u43 43) u107 107),Z462,Z462⟩,⟨Z1392,(R (R (R Z5678 u43 43) u100 100) u107 107),Z1392,Z1392⟩,⟨(R (R (R (R (R Z2478 u16 16) u40 40) u46 46) u64 64) u176 176),Z6618,(R (R (R (R (R Z2478 u16 16) u40 40) u46 46) u64 64) u176 176),(R (R (R (R (R Z2478 u16 16) u40 40) u46 46) u64 64) u176 176)⟩,⟨Z3666,Z7791,Z3666,Z3666⟩⟩,⟨⟨Z631,Z5344,Z631,Z631⟩,⟨(R u1 Z1666 1),(R (R Z5790 u43 43) u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R (R Z2741 u21 21) u54 54) u61 61) u181 181),(R Z6845 u28 28),(R (R (R (R Z2741 u21 21) u54 54) u61 61) u181 181),(R (R (R (R Z2741 u21 21) u54 54) u61 61) u181 181)⟩,(R (R Z4387 u43 43) u107 107)⟩,⟨⟨Z917,Z5433,Z917,Z917⟩,⟨Z1908,(R Z5990 u28 28),Z1908,Z1908⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z7097 u28 28),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,Z4723⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4805,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z5466,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1960,Z6040,Z1960,Z1960⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7248 u28 28),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z5006,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u57 Z1239 57),Z5584,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2261,Z6408,Z2261,Z2261⟩,⟨Z3386,Z7615,Z3386,Z3386⟩⟩,⟨⟨Z489,Z5273,Z489,Z489⟩,⟨Z1439,(R (R Z5719 u43 43) u107 107),Z1439,Z1439⟩,⟨(R u121 Z2541 121),Z6727,(R u121 Z2541 121),(R u121 Z2541 121)⟩,(R (R Z4014 u43 43) u107 107)⟩,⟨⟨(R u7 Z716 7),(R (R Z5373 u43 43) u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1732,Z5817,Z1732,Z1732⟩,⟨Z2821,Z6890,Z2821,Z2821⟩,Z4527⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4843 u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u85 Z1067 85),Z5485,(R u85 Z1067 85),(R u85 Z1067 85)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z6120,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),Z7289,(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u7 Z335 7),Z5029,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R Z5623 u43 43) u107 107),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2310,Z6506,Z2310,Z2310⟩,⟨Z3447,Z7719,Z3447,Z3447⟩⟩,⟨⟨Z548,Z5294,Z548,Z548⟩,⟨(R u63 Z1562 63),(R (R Z5753 u43 43) u107 107),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨Z2611,Z6756,Z2611,Z2611⟩,Z4107⟩,⟨⟨(R u1 Z814 1),Z5391,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1768,Z5840,Z1768,Z1768⟩,⟨(R Z2872 u127 127),Z6928,(R Z2872 u127 127),(R Z2872 u127 127)⟩,(R (R Z4598 u43 43) u107 107)⟩⟩,⟨⟨⟨Z87,Z4877,Z87,Z87⟩,⟨Z1121,Z5517,Z1121,Z1121⟩,⟨Z2083,Z6184,Z2083,Z2083⟩,⟨(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),Z7394,(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z436,Z5202,Z436,Z436⟩,⟨Z1372,(R Z5658 u100 100),Z1372,Z1372⟩,⟨(R u63 Z2409 63),(R Z6560 u28 28),(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3613,(R Z7753 u28 28),Z3613,Z3613⟩⟩,⟨⟨Z587,Z5323,Z587,Z587⟩,⟨(R (R (R (R Z1630 u16 16) u30 30) u64 64) u160 160),Z5772,(R (R (R (R Z1630 u16 16) u30 30) u64 64) u160 160),(R (R (R (R Z1630 u16 16) u30 30) u64 64) u160 160)⟩,⟨(R u116 (R u84 Z2696 84) 116),Z6812,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,Z4291⟩,⟨⟨Z899,Z5415,Z899,Z899⟩,⟨Z1876,Z5954,Z1876,Z1876⟩,⟨(R u116 (R u104 Z2916 104) 116),Z7006,(R u116 (R u104 Z2916 104) 116),(R u116 (R u104 Z2916 104) 116)⟩,Z4665⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4949,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u71 Z1175 71),(R (R Z5554 u43 43) u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z6260,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨Z3325,Z7561,Z3325,Z3325⟩⟩,⟨⟨Z470,(R Z5248 u100 100),Z470,Z470⟩,⟨Z1423,(R Z5688 u100 100),Z1423,Z1423⟩,⟨(R u104 Z2488 104),Z6632,(R u104 Z2488 104),(R u104 Z2488 104)⟩,⟨Z3729,Z7812,Z3729,Z3729⟩⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R Z5353 u100 100),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨(R u65 Z1694 65),(R (R Z5794 u43 43) u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u85 Z2749 85),Z6850,(R u85 Z2749 85),(R u85 Z2749 85)⟩,Z4415⟩,⟨⟨(R Z942 u20 20),Z5438,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1919 u69 69),Z5998,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u121 Z2952 121),(R Z7130 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4811,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1013 84),Z5471,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1969,Z6060,Z1969,Z1969⟩,⟨(R u57 Z3022 57),(R Z7254 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z298 u69 69),Z5015,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u57 Z1253 57),Z5606,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2266 u43 43),Z6418,(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨Z3413,(R Z7690 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z514,(R (R Z5278 u43 43) u107 107),Z514,Z514⟩,⟨(R (R (R (R Z1469 u21 21) u30 30) u61 61) u157 157),Z5728,(R (R (R (R Z1469 u21 21) u30 30) u61 61) u157 157),(R (R (R (R Z1469 u21 21) u30 30) u61 61) u157 157)⟩,⟨(R u121 Z2548 121),Z6735,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z4058⟩,⟨⟨(R u7 Z723 7),Z5377,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1744,Z5821,Z1744,Z1744⟩,⟨(R u63 Z2830 63),Z6894,(R u63 Z2830 63),(R u63 Z2830 63)⟩,Z4547⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4860,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u85 (R Z1074 u69 69) 85),Z5494,(R u85 (R Z1074 u69 69) 85),(R u85 (R Z1074 u69 69) 85)⟩,⟨(R u71 Z2021 71),Z6134,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3120,Z7328,Z3120,Z3120⟩⟩,⟨⟨(R u1 Z389 1),Z5036,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1317,Z5628,Z1317,Z1317⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z6520,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,⟨Z3491,(R Z7734 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R u80 Z573 80),Z5301,(R u80 Z573 80),(R u80 Z573 80)⟩,⟨Z1580,(R (R Z5757 u43 43) u107 107),Z1580,Z1580⟩,⟨Z2632,Z6761,Z2632,Z2632⟩,Z4211⟩,⟨⟨(R u85 (R u65 Z849 65) 85),Z5395,(R u85 (R u65 Z849 65) 85),(R u85 (R u65 Z849 65) 85)⟩,⟨(R Z1789 u43 43),Z5845,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R Z2876 u127 127),Z6964,(R Z2876 u127 127),(R Z2876 u127 127)⟩,(R (R Z4606 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4885,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1137 7),(R Z5528 u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2115 121),Z6200,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3303 126),(R Z7523 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z450,(R (R Z5213 u43 43) u107 107),Z450,Z450⟩,⟨Z1379,(R Z5668 u100 100),Z1379,Z1379⟩,⟨(R (R Z2449 u79 79) u107 107),Z6576,(R (R Z2449 u79 79) u107 107),(R (R Z2449 u79 79) u107 107)⟩,⟨Z3642,(R Z7767 u28 28),Z3642,Z3642⟩⟩,⟨⟨(R u80 Z591 80),Z5332,(R u80 Z591 80),(R u80 Z591 80)⟩,⟨(R u80 Z1640 80),Z5777,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u116 Z2703 116),Z6833,(R u116 Z2703 116),(R u116 Z2703 116)⟩,Z4307⟩,⟨⟨(R u84 Z904 84),(R (R Z5422 u43 43) u107 107),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1894,Z5962,Z1894,Z1894⟩,⟨(R u116 (R u104 Z2923 104) 116),Z7019,(R u116 (R u104 Z2923 104) 116),(R u116 (R u104 Z2923 104) 116)⟩,Z4682⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4960,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1203 u20 20),Z5560,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2185 u110 110),Z6272,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3353,(R Z7589 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z477,(R Z5254 u100 100),Z477,Z477⟩,⟨Z1427,(R Z5696 u100 100),Z1427,Z1427⟩,⟨(R u104 (R u80 Z2498 80) 104),Z6652,(R u104 (R u80 Z2498 80) 104),(R u104 (R u80 Z2498 80) 104)⟩,Z3757⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R Z5357 u100 100),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨(R u65 Z1701 65),(R (R Z5799 u43 43) u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u85 Z2764 85),Z6856,(R u85 Z2764 85),(R u85 Z2764 85)⟩,Z4439⟩,⟨⟨(R u84 Z950 84),(R Z5446 u100 100),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1923 u69 69),Z6006,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R u121 Z2956 121),Z7141,(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4777⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4794,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u84 Z998 84),Z5456,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6020,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2961 121),Z7208,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z269,Z4975,Z269,Z269⟩,⟨(R u84 Z1213 84),Z5568,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2254,(R Z6362 u28 28),Z2254,Z2254⟩,⟨Z3373,(R Z7596 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z482,Z5263,Z482,Z482⟩,⟨Z1432,(R Z5705 u100 100),Z1432,Z1432⟩,⟨(R u57 Z2512 57),Z6698,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3868⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5363,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1715,(R (R Z5805 u43 43) u107 107),Z1715,Z1715⟩,⟨(R u126 Z2807 126),Z6866,(R u126 Z2807 126),(R u126 Z2807 126)⟩,(R Z4490 u100 100)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4824,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u85 Z1050 85),(R (R Z5477 u43 43) u107 107),(R u85 Z1050 85),(R u85 Z1050 85)⟩,⟨(R u7 Z1993 7),Z6074,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3048 121),Z7265,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z5021 u43 43) u107 107),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u121 Z1274 121),Z5613,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2289 u100 100) u107 107),Z6434,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3427,Z7698,Z3427,Z3427⟩⟩,⟨⟨Z522,(R (R Z5283 u43 43) u107 107),Z522,Z522⟩,⟨(R u85 Z1487 85),Z5739,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),Z6741,(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178)⟩,Z4079⟩,⟨⟨(R u80 Z803 80),(R (R Z5383 u43 43) u107 107),(R u80 Z803 80),(R u80 Z803 80)⟩,⟨Z1758,Z5828,Z1758,Z1758⟩,⟨(R u63 Z2840 63),(R Z6907 u28 28),(R u63 Z2840 63),(R u63 Z2840 63)⟩,Z4574⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4868 u43 43) u107 107),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R (R (R Z1100 u21 21) u30 30) u54 54) u150 150),Z5504,(R (R (R (R Z1100 u21 21) u30 30) u54 54) u150 150),(R (R (R (R Z1100 u21 21) u30 30) u54 54) u150 150)⟩,⟨(R u104 Z2064 104),Z6148,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u126 Z3197 126),(R Z7355 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u65 Z421 65),Z5045,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1338,Z5641,Z1338,Z1338⟩,⟨(R Z2342 u110 110),(R Z6536 u28 28),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3505,(R Z7742 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u80 Z579 80),(R Z5315 u100 100),(R u80 Z579 80),(R u80 Z579 80)⟩,⟨(R (R Z1602 u79 79) u127 127),Z5764,(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,⟨(R u116 Z2645 116),Z6775,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z4263⟩,⟨⟨Z873,Z5403,Z873,Z873⟩,⟨(R (R Z1816 u100 100) u107 107),Z5855,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R Z6994 u28 28),(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184)⟩,Z4627⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4931,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u85 (R u71 Z1158 71) 85),Z5544,(R u85 (R u71 Z1158 71) 85),(R u85 (R u71 Z1158 71) 85)⟩,⟨(R Z2131 u107 107),Z6218,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3318,Z7531,Z3318,Z3318⟩⟩,⟨⟨Z457,Z5220,Z457,Z457⟩,⟨Z1389,(R (R (R Z5675 u43 43) u100 100) u107 107),Z1389,Z1389⟩,⟨Z2454,Z6600,Z2454,Z2454⟩,⟨Z3651,Z7779,Z3651,Z3651⟩⟩,⟨⟨Z620,(R Z5340 u100 100),Z620,Z620⟩,⟨(R Z1654 u94 94),Z5784,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2719,(R Z6841 u28 28),Z2719,Z2719⟩,Z4359⟩,⟨⟨Z909,Z5429,Z909,Z909⟩,⟨Z1902,Z5980,Z1902,Z1902⟩,⟨(R u57 Z2945 57),(R Z7043 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4799,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z1004 84),Z5462,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u104 Z1954 104),Z6032,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7223,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z291,Z4989,Z291,Z291⟩,⟨(R u84 Z1226 84),Z5577,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2258,Z6386,Z2258,Z2258⟩,⟨Z3382,Z7608,Z3382,Z3382⟩⟩,⟨⟨Z486,Z5270,Z486,Z486⟩,⟨Z1436,Z5715,Z1436,Z1436⟩,⟨(R u57 Z2525 57),(R Z6721 u28 28),(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3986⟩,⟨⟨Z683,Z5369,Z683,Z683⟩,⟨Z1724,(R (R Z5811 u43 43) u107 107),Z1724,Z1724⟩,⟨(R u126 Z2815 126),Z6885,(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R (R Z4518 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4835,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u85 Z1058 85),Z5482,(R u85 Z1058 85),(R u85 Z1058 85)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6100,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),Z7275,(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z5025 u43 43) u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1280 121),(R (R Z5620 u43 43) u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2293 u100 100) u107 107),(R Z6494 u28 28),(R (R Z2293 u100 100) u107 107),(R (R Z2293 u100 100) u107 107)⟩,⟨Z3443,Z7705,Z3443,Z3443⟩⟩,⟨⟨(R (R Z544 u79 79) u107 107),Z5288,(R (R Z544 u79 79) u107 107),(R (R Z544 u79 79) u107 107)⟩,⟨Z1554,Z5745,Z1554,Z1554⟩,⟨(R u116 Z2589 116),Z6753,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z4098⟩,⟨⟨(R u80 (R (R Z808 u72 72) u79 79) 80),(R (R Z5387 u43 43) u107 107),(R u80 (R (R Z808 u72 72) u79 79) 80),(R u80 (R (R Z808 u72 72) u79 79) 80)⟩,⟨(R Z1762 u100 100),Z5833,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2855,Z6923,Z2855,Z2855⟩,(R (R Z4591 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4872 u43 43) u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u85 Z1108 85),Z5513,(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨(R u104 (R Z2080 u72 72) 104),Z6168,(R u104 (R Z2080 u72 72) 104),(R u104 (R Z2080 u72 72) 104)⟩,⟨(R u63 Z3231 63),Z7366,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u65 Z428 65),Z5193,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1352,(R Z5653 u100 100),Z1352,Z1352⟩,⟨Z2347,(R Z6548 u28 28),Z2347,Z2347⟩,⟨Z3547,(R Z7748 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R u80 Z583 80),Z5319,(R u80 Z583 80),(R u80 Z583 80)⟩,⟨Z1606,Z5769,Z1606,Z1606⟩,⟨Z2665,Z6807,Z2665,Z2665⟩,Z4275⟩,⟨⟨(R u84 Z892 84),Z5409,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1827,Z5864,Z1827,Z1827⟩,⟨(R u116 (R u104 Z2910 104) 116),(R Z7000 u28 28),(R u116 (R u104 Z2910 104) 116),(R u116 (R u104 Z2910 104) 116)⟩,Z4643⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4946,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u85 (R u71 Z1169 71) 85),Z5549,(R u85 (R u71 Z1169 71) 85),(R u85 (R u71 Z1169 71) 85)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6244,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3322,Z7542,Z3322,Z3322⟩⟩,⟨⟨Z464,Z5243,Z464,Z464⟩,⟨Z1393,(R Z5680 u100 100),Z1393,Z1393⟩,⟨(R (R (R (R (R Z2480 u16 16) u40 40) u46 46) u64 64) u176 176),Z6620,(R (R (R (R (R Z2480 u16 16) u40 40) u46 46) u64 64) u176 176),(R (R (R (R (R Z2480 u16 16) u40 40) u46 46) u64 64) u176 176)⟩,⟨Z3668,Z7793,Z3668,Z3668⟩⟩,⟨⟨Z632,Z5348,Z632,Z632⟩,⟨(R u1 Z1672 1),(R (R Z5791 u43 43) u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R (R Z2743 u21 21) u54 54) u61 61) u181 181),(R Z6847 u28 28),(R (R (R (R Z2743 u21 21) u54 54) u61 61) u181 181),(R (R (R (R Z2743 u21 21) u54 54) u61 61) u181 181)⟩,Z4391⟩,⟨⟨Z935,(R (R Z5434 u43 43) u107 107),Z935,Z935⟩,⟨Z1909,(R Z5992 u28 28),Z1909,Z1909⟩,⟨(R u121 Z2949 121),Z7099,(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4807,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1010 84),Z5468,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u104 Z1962 104),Z6050,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z3018,(R Z7249 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),Z5007,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R u57 Z1242 57),(R (R (R Z5589 u43 43) u100 100) u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2262,(R Z6410 u28 28),Z2262,Z2262⟩,⟨Z3388,Z7619,Z3388,Z3388⟩⟩,⟨⟨Z490,Z5274,Z490,Z490⟩,⟨(R u84 Z1440 84),(R (R Z5721 u43 43) u107 107),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u121 Z2542 121),Z6728,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z4019⟩,⟨⟨(R u7 Z719 7),Z5374,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1734,Z5818,Z1734,Z1734⟩,⟨Z2825,(R Z6891 u28 28),Z2825,Z2825⟩,Z4531⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4844 u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u85 (R Z1070 u69 69) 85),Z5486,(R u85 (R Z1070 u69 69) 85),(R u85 (R Z1070 u69 69) 85)⟩,⟨(R u71 Z2016 71),Z6126,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u116 Z3114 116),Z7313,(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨(R u7 Z337 7),Z5030,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5625,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2313,Z6508,Z2313,Z2313⟩,⟨Z3449,Z7727,Z3449,Z3449⟩⟩,⟨⟨Z550,Z5296,Z550,Z550⟩,⟨(R u63 Z1563 63),(R (R Z5754 u43 43) u107 107),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2613,Z6757,Z2613,Z2613⟩,Z4111⟩,⟨⟨(R u85 (R u65 Z843 65) 85),Z5392,(R u85 (R u65 Z843 65) 85),(R u85 (R u65 Z843 65) 85)⟩,⟨Z1771,Z5841,Z1771,Z1771⟩,⟨(R Z2873 u127 127),Z6929,(R Z2873 u127 127),(R Z2873 u127 127)⟩,(R (R Z4599 u43 43) u107 107)⟩⟩,⟨⟨⟨Z88,Z4878,Z88,Z88⟩,⟨(R Z1128 u94 94),Z5519,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u57 Z2089 57),Z6192,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R Z7491 u28 28),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z440,Z5204,Z440,Z440⟩,⟨Z1373,(R Z5661 u100 100),Z1373,Z1373⟩,⟨(R u63 Z2411 63),(R Z6566 u28 28),(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3632,(R Z7755 u28 28),Z3632,Z3632⟩⟩,⟨⟨Z588,Z5324,Z588,Z588⟩,⟨(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160),Z5774,(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u116 Z2697 116),Z6815,(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z4298⟩,⟨⟨(R u84 Z901 84),(R Z5419 u100 100),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1879,Z5956,Z1879,Z1879⟩,⟨(R u104 Z2920 104),Z7008,(R u104 Z2920 104),(R u104 Z2920 104)⟩,Z4666⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u100 100),Z4950,(R (R Z189 u72 72) u100 100),(R (R Z189 u72 72) u100 100)⟩,⟨Z1182,(R (R Z5555 u43 43) u107 107),Z1182,Z1182⟩,⟨Z2171,Z6264,Z2171,Z2171⟩,⟨Z3326,(R Z7578 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z472,(R (R (R Z5249 u43 43) u100 100) u107 107),Z472,Z472⟩,⟨Z1424,(R Z5689 u100 100),Z1424,Z1424⟩,⟨(R u104 (R u80 Z2489 80) 104),Z6638,(R u104 (R u80 Z2489 80) 104),(R u104 (R u80 Z2489 80) 104)⟩,⟨Z3732,Z7819,Z3732,Z3732⟩⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R (R (R Z5354 u43 43) u100 100) u107 107),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R u65 Z1695 65),(R (R Z5796 u43 43) u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u85 Z2755 85),Z6852,(R u85 Z2755 85),(R u85 Z2755 85)⟩,Z4427⟩,⟨⟨Z943,Z5439,Z943,Z943⟩,⟨(R Z1920 u69 69),Z6000,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R u121 Z2953 121),(R Z7133 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4748⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4813,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R (R Z5473 u43 43) u107 107),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R Z1975 u110 110),(R Z6062 u28 28),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7256 u28 28),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u7 Z304 7),Z5016,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u121 Z1265 121),(R (R Z5608 u43 43) u107 107),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2280,Z6420,Z2280,Z2280⟩,⟨Z3418,(R Z7693 u28 28),Z3418,Z3418⟩⟩,⟨⟨(R Z515 u43 43),(R (R Z5279 u43 43) u107 107),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z5730,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u121 Z2550 121),Z6737,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z4059⟩,⟨⟨(R u7 Z725 7),Z5378,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1746,Z5823,Z1746,Z1746⟩,⟨(R u63 Z2833 63),Z6895,(R u63 Z2833 63),(R u63 Z2833 63)⟩,(R (R Z4554 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4863,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z5495,(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,⟨(R u71 Z2022 71),Z6136,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7344,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u1 Z392 1),Z5038,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1322,Z5629,Z1322,Z1322⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z6524,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3498,(R Z7737 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z575,Z5305,Z575,Z575⟩,⟨Z1581,(R (R Z5758 u43 43) u107 107),Z1581,Z1581⟩,⟨(R (R Z2635 u52 52) u179 179),Z6766,(R (R Z2635 u52 52) u179 179),(R (R Z2635 u52 52) u179 179)⟩,(R (R Z4218 u43 43) u107 107)⟩,⟨⟨(R u85 (R u65 Z854 65) 85),Z5397,(R u85 (R u65 Z854 65) 85),(R u85 (R u65 Z854 65) 85)⟩,⟨(R Z1791 u43 43),Z5848,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R Z2877 u127 127),(R Z6982 u28 28),(R Z2877 u127 127),(R Z2877 u127 127)⟩,(R (R Z4610 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4886,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1139 7),(R Z5530 u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2117 121),Z6202,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3304 126),(R Z7524 u28 28),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z452,Z5214,Z452,Z452⟩,⟨Z1384,(R Z5670 u100 100),Z1384,Z1384⟩,⟨(R (R (R Z2450 u79 79) u107 107) u127 127),Z6580,(R (R (R Z2450 u79 79) u107 107) u127 127),(R (R (R Z2450 u79 79) u107 107) u127 127)⟩,⟨Z3644,Z7769,Z3644,Z3644⟩⟩,⟨⟨Z596,Z5334,Z596,Z596⟩,⟨(R u80 Z1642 80),Z5779,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u116 (R u84 Z2705 84) 116),Z6836,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,(R Z4322 u100 100)⟩,⟨⟨(R u84 Z905 84),Z5423,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1897,Z5964,Z1897,Z1897⟩,⟨(R u104 Z2924 104),Z7023,(R u104 Z2924 104),(R u104 Z2924 104)⟩,Z4683⟩⟩,⟨⟨⟨Z247,Z4962,Z247,Z247⟩,⟨(R Z1205 u20 20),Z5561,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2187 u110 110),Z6280,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3355,(R Z7590 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z478,(R Z5255 u100 100),Z478,Z478⟩,⟨(R u84 Z1428 84),(R Z5698 u100 100),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u80 Z2499 80),Z6658,(R u80 Z2499 80),(R u80 Z2499 80)⟩,Z3818⟩,⟨⟨Z652,(R Z5358 u100 100),Z652,Z652⟩,⟨(R u65 Z1703 65),(R (R Z5800 u43 43) u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2766,Z6859,Z2766,Z2766⟩,Z4443⟩,⟨⟨(R u84 Z952 84),(R Z5447 u100 100),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1924,Z6008,Z1924,Z1924⟩,⟨(R u121 Z2957 121),(R Z7178 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4782⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29352 ok29352)
