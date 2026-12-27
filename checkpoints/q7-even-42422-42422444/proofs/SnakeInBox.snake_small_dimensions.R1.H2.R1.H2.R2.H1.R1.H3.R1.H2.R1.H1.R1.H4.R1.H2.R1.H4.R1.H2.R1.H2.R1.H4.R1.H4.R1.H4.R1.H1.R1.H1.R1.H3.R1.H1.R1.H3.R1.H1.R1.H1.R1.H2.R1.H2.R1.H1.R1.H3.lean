import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s17020 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 5534689829625983565832) (lf 90117) (lf 90117)) (lf 10994466657705893576714) (lf 15101321375) (lf 136348502573176)) (node (node (lf 647199) (lf 101165002129428) (lf 647199) (lf 647199)) (lf 101167217803412) (lf 69826572574823) (lf 864776898818342940)) (node (node (lf 117110136348821) (lf 104465953521726) (lf 117110136348821) (lf 117110136348821)) (lf 55531042086981) (lf 3162383) (lf 98962758008884)) (node (lf 4228112411) (lf 15101206735) (lf 83571944030232) (lf 1035933474928508992))) (node (node (node (lf 1335443) (lf 909828288926007304) (lf 1335443) (lf 1335443)) (lf 3154468903) (lf 1859683) (lf 810731504266543128)) (node (node (lf 2214731785) (lf 855766398478565398) (lf 2214731785) (lf 2214731785)) (lf 1116998273120764056) (lf 974947) (lf 1116978477548732444)) (node (node (lf 48929945346069) (lf 130849266532440) (lf 48929945346069) (lf 48929945346069)) (lf 14027382981) (lf 3178789) (lf 1008905280094470196)) (node (lf 53330676293661) (lf 48384216547396) (lf 136348502523948) (lf 136347898544204))) (node (node (node (lf 13221798021) (lf 828743704692031500) (lf 13221798021) (lf 13221798021)) (lf 1450033) (lf 61029942616135) (lf 954846691403137048)) (node (node (lf 5570207763) (lf 108863999754272) (lf 5570207763) (lf 5570207763)) (lf 69823350956063) (lf 8121147495) (lf 105561572507692)) (node (lf 50031738724379) (lf 44535388921925) (lf 3350935) (lf 9150449853951027707962)) (node (lf 8338730055520019054755) (lf 16577519767) (lf 1035933474257109003) (lf 1117009264277127252))) (node (node (node (lf 1187977) (lf 936825693675978764) (lf 1187977) (lf 1187977)) (lf 12148170899) (lf 1108016365720617126) (lf 83571340345368)) (node (node (lf 46732801155093) (lf 101166076461092) (lf 46732801155093) (lf 46732801155093)) (lf 12953567416) (lf 69826438225983) (lf 136347495727148)) (node (lf 18143888236557) (lf 7449731143) (lf 3277151) (lf 1116994970625966138)) (node (lf 11208532105) (lf 122610245066907) (lf 1117015861950873696) (lf 9150621011627589025888)))) (node (node (node (node (lf 155659) (lf 666607518621007880) (lf 155659) (lf 155659)) (lf 12550758563) (lf 53332690018385) (lf 9150287705672744402968)) (node (node (lf 1302673) (lf 7674755343157132083220) (lf 1302673) (lf 1302673)) (lf 64875347197990) (lf 13503521126143398363182) (lf 954848890426392604)) (node (node (lf 7822230220957885309074) (lf 936859785516154954) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 1630279) (lf 3293455) (lf 8265096207105371308084)) (node (lf 6375858207) (lf 6107603027) (lf 83571944325144) (lf 1116998269160849472))) (node (node (node (lf 1089541) (lf 1071957875511640072) (lf 1089541) (lf 1089541)) (lf 7449468967) (lf 15504007331) (lf 8486340027006813945880)) (node (node (lf 5436088337) (lf 82470352125974) (lf 5436088337) (lf 5436088337)) (lf 34088820293658) (lf 811059) (lf 1116978477548830748)) (node (lf 18143619751945) (lf 13960265924) (lf 3260711) (lf 98963563511860)) (node (lf 87046201075363972919787536) (lf 117112149942421) (lf 981883680853491723) (lf 1008922872280514644))) (node (node (node (lf 581639) (lf 7453151215494289850380) (lf 581639) (lf 581639)) (lf 11216124826914795126800) (lf 61029808136231) (lf 1008889886126374936)) (node (node (lf 12013707411) (lf 122058139484192) (lf 12013707411) (lf 12013707411)) (lf 864796144299262110) (lf 16712130791) (lf 116555749425196)) (node (lf 120407194837147) (lf 43985633099844) (lf 3260743) (lf 954865384040333370)) (node (lf 12148056227) (lf 135254024700054) (lf 6711509003) (lf 119854284439642))) (node (node (node (lf 352267) (lf 101164465717260) (lf 352267) (lf 352267)) (lf 1482805) (lf 66528037642343) (lf 85770363043868)) (node (node (lf 117108257235091) (lf 101166210678822) (lf 117108257235091) (lf 117108257235091)) (lf 5033730115) (lf 69826371108926) (lf 136347495825452)) (node (lf 17594132365324) (lf 14966989007) (lf 3342697) (lf 954868681635692608)) (node (lf 12416589989) (lf 120410617757850) (lf 9060614244) (lf 1117015861346893920)))) (node (node (node (node (lf 548899) (lf 675614716802023432) (lf 548899) (lf 548899)) (lf 26391299309580) (lf 53332622901280) (lf 83569594957848)) (node (node (lf 1433735) (lf 82470351667222) (lf 1433735) (lf 1433735)) (lf 12953526453) (lf 131407076245678) (lf 9150566931048665137180)) (node (node (lf 1237015) (lf 130854232637544) (lf 1237015) (lf 1237015)) (lf 1468229558850871302) (lf 3277079) (lf 9150539922645040398388)) (node (lf 12819095703) (lf 14295916691) (lf 954848891969896476) (lf 123153758814284))) (node (node (node (lf 4630585349) (lf 999873891047030792) (lf 4630585349) (lf 4630585349)) (lf 12819243183) (lf 57731139018789) (lf 864774698050256920)) (node (node (lf 14026940557) (lf 999900282681540634) (lf 14026940557) (lf 14026940557)) (lf 104466155454618) (lf 2023635) (lf 98962757812268)) (node (lf 101715094462601) (lf 13960249480) (lf 3195179) (lf 9150620987438333214772)) (node (lf 2885984291) (lf 117112082825364) (lf 1035926877187244043) (lf 116555749556308))) (node (node (node (lf 1630343) (lf 666609717644263436) (lf 1630343) (lf 1630343)) (lf 105564995960976) (lf 135805726941383) (lf 1035911484024848408)) (node (node (lf 14161207443) (lf 104460584468512) (lf 14161207443) (lf 14161207443)) (lf 105565935485086) (lf 66528373178456) (lf 1117012562409111596)) (node (lf 102815008776339) (lf 5436465227) (lf 3342667) (lf 102262098395194)) (node (lf 6912598055) (lf 53332287332377) (lf 116557293060180) (lf 9150621008329054142554))) (node (node (node (lf 85771571798148) (lf 891789697939456012) (lf 85771571798148) (lf 85771571798148)) (lf 3557064724) (lf 1958115) (lf 810733703289798684)) (node (node (lf 86321931657349) (lf 101166881767472) (lf 86321931657349) (lf 86321931657349)) (lf 13624713411) (lf 3350935) (lf 8264979113515059462196)) (node (lf 10537353356) (lf 16040714443) (lf 3342703) (lf 981890279399964736)) (node (lf 828759099600830600) (lf 69825498701855) (lf 126452897808486) (lf 136347495825508)))) (node (node (node (node (lf 1597573) (lf 74773770272776) (lf 1597573) (lf 1597573)) (lf 3288719403) (lf 1843422) (lf 83571339788312)) (node (node (lf 1695919) (lf 909828289865531414) (lf 1695919) (lf 1695919)) (lf 16711622837) (lf 62129454063665) (lf 9150593952646429409308)) (node (node (lf 711652314142883974) (lf 104460584681534) (lf 711652314142883974) (lf 711652314142883974)) (lf 1695943) (lf 3277083) (lf 9150566944242804670516)) (node (lf 35736342732825) (lf 14698569923) (lf 123151745122315) (lf 8456536140))) (node (node (node (lf 11074117765) (lf 6051198665889813790732) (lf 11074117765) (lf 11074117765)) (lf 16040452267) (lf 57181383196708) (lf 864774699795087384)) (node (node (lf 936845489248239752) (lf 91266444738592) (lf 936845489248239752) (lf 936845489248239752)) (lf 4362592315) (lf 1728691) (lf 1116994970222805036)) (node (lf 828746454143238280) (lf 13893198019) (lf 3244337) (lf 7822284280641524072506)) (node (lf 12013838499) (lf 14161600663) (lf 1116991672695062580) (lf 9150621005030519259220))) (node (node (node (lf 1188959098322862084) (lf 8781325796003048243212) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 3557187603) (lf 1108016365720846534) (lf 1035911484695953432)) (node (node (lf 1220629) (lf 122052099637280) (lf 1220629) (lf 1220629)) (lf 4362584112) (lf 2040054) (lf 1117015860944044076)) (node (lf 981886983818403986) (lf 5302214727) (lf 3293521) (lf 9150620990736868098106)) (node (lf 15503581351) (lf 1794139) (lf 1117009264881107028) (lf 123152819322976))) (node (node (node (lf 385041) (lf 828744804740546580) (lf 385041) (lf 385041)) (lf 101167217918116) (lf 16040681643) (lf 864776897073512476)) (node (node (lf 117108257235077) (lf 909831590682116158) (lf 117108257235077) (lf 117108257235077)) (lf 14161633475) (lf 3260681) (lf 8265006135112823734324)) (node (lf 2214846491) (lf 1712209) (lf 702645113813434392) (lf 1035933474257403968)) (node (lf 101166882275464) (lf 15101321435) (lf 126452897923174) (lf 126452293828710))))) (node (node (node (node (node (lf 155653) (lf 666607513789169672) (lf 155653) (lf 155653)) (lf 10994520702000933650442) (lf 14967070879) (lf 702645111464624152)) (node (node (lf 647215) (lf 81369766297620) (lf 647215) (lf 647215)) (lf 4228276263) (lf 69826438291535) (lf 85769423781916)) (node (node (lf 117110136283269) (lf 1071961177267748926) (lf 117110136283269) (lf 117110136283269)) (lf 14295802051) (lf 3211535) (lf 98963563315252)) (node (lf 6375596059) (lf 15101206673) (lf 954846692946640920) (lf 9150620994035402981440))) (node (node (node (lf 1597587) (lf 936849886690279432) (lf 1597587) (lf 1597587)) (lf 4228243499) (lf 6913040483) (lf 7084387477402337886232)) (node (node (lf 3288473609) (lf 891795195497594902) (lf 3288473609) (lf 3288473609)) (lf 1531963) (lf 974931) (lf 85770363502620)) (node (lf 18143619768329) (lf 13356277897) (lf 3162407) (lf 9150593965840568942644)) (node (lf 53330676293657) (lf 48384216547348) (lf 864790093561856052) (lf 981901273710936148))) (node (node (node (lf 73735) (lf 7010429357724455305228) (lf 73735) (lf 73735)) (lf 62126769446957) (lf 61029942616103) (lf 9150539907251877609496)) (node (node (lf 1812127763) (lf 111063023042592) (lf 1812127763) (lf 1812127763)) (lf 8523341883) (lf 991351) (lf 136347495530540)) (node (lf 85232590831888008332066826) (lf 44535388921869) (lf 3162439) (lf 1008908577555447866)) (node (lf 1351717) (lf 135254830104774) (lf 105562176880704) (lf 1008926170010091610))) (node (node (node (lf 1253513) (lf 76972793528332) (lf 1253513) (lf 1253513)) (lf 12550824099) (lf 9076870067985174806694) (lf 1116976278928293912)) (node (node (lf 46732801187861) (lf 891813892429758502) (lf 46732801187861) (lf 46732801187861)) (lf 12953567408) (lf 69826908110942) (lf 8456536108)) (node (lf 15944730714125) (lf 7449862223) (lf 3318163) (lf 1116998268757835840)) (node (lf 12416589991) (lf 122610245001371) (lf 123154363039840) (lf 1035951068054077536)))) (node (node (node (node (lf 286731) (lf 675614713043927048) (lf 286731) (lf 286731)) (lf 102266259726498) (lf 53332690018337) (lf 702645113209454616)) (node (node (lf 1433745) (lf 828747003898052630) (lf 1433745) (lf 1433745)) (lf 64875347197974) (lf 110621361578709332299202606) (lf 9150539909450900865052)) (node (node (lf 7822230218758660702340) (lf 111063023157322) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 1468216364241534982) (lf 3326223) (lf 954862083760619572)) (node (lf 10671579287) (lf 1745107) (lf 1116976279532273688) (lf 116555749425228))) (node (node (node (lf 872488965) (lf 855758701897170952) (lf 872488965) (lf 872488965)) (lf 7449600047) (lf 1859779) (lf 837753101091291160)) (node (node (lf 5436219409) (lf 101165404782618) (lf 5436219409) (lf 5436219409)) (lf 105015911276699) (lf 679987) (lf 85770363600924)) (node (lf 48930482233365) (lf 114362498449544) (lf 3309863) (lf 1116991671688265780)) (node (lf 87046201075363972785569808) (lf 14295908548) (lf 1008905279020367883) (lf 9150593983432754987092))) (node (node (node (lf 1122439) (lf 7674512144379207122956) (lf 1122439) (lf 1122439)) (lf 11216124835161333678096) (lf 131407143526599) (lf 8486511163792654336024)) (node (node (lf 14161191059) (lf 12348882976) (lf 14161191059) (lf 14161191059)) (lf 105565935583406) (lf 2040055) (lf 1117009263874179116)) (node (lf 102814874558611) (lf 43985633099788) (lf 3293511) (lf 1008908577824047162)) (node (lf 12148056197) (lf 135254830006422) (lf 136348502523980) (lf 1117012562409193562))) (node (node (node (lf 614411) (lf 999900281742016524) (lf 614411) (lf 614411)) (lf 3557179428) (lf 66528037642341) (lf 810733701544968220)) (node (node (lf 99516339626131) (lf 1071957877524906022) (lf 99516339626131) (lf 99516339626131)) (lf 5033746499) (lf 3187075) (lf 8456634412)) (node (lf 86322065875085) (lf 16040730831) (lf 3162479) (lf 9150539929242110165056)) (node (lf 11879620745) (lf 999919527894007962) (lf 7517011979) (lf 126451354222692)))) (node (node (node (node (lf 1106053) (lf 675614717875765256) (lf 1106053) (lf 1106053)) (lf 24741830492172) (lf 53332622835744) (lf 1035911484024389656)) (node (node (lf 1695879) (lf 7305658333195195957270) (lf 1695879) (lf 1695879)) (lf 106115288703129) (lf 62129856913489) (lf 1008892085149630492)) (node (node (lf 10256524826167014998022) (lf 891817185730150462) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 12027736546106338197510) (lf 3326231) (lf 954862085505450036)) (node (lf 14966579351) (lf 1794259) (lf 1116978478555529244) (lf 126450683117644))) (node (node (node (lf 4630814725) (lf 5534689831825006821388) (lf 4630814725) (lf 4630814725)) (lf 16040468655) (lf 57181383442500) (lf 8486367048604578218008)) (node (node (lf 11879456905) (lf 891797394520850458) (lf 11879456905) (lf 11879456905)) (lf 102816283967642) (lf 2023603) (lf 98963563118636)) (node (lf 828746454143238280) (lf 1663051) (lf 3244331) (lf 1116991671688364084)) (node (lf 2886000675) (lf 14295793812) (lf 98963563118599) (lf 1117009263874310228))) (node (node (node (lf 1122313) (lf 8781316788803793485836) (lf 1122313) (lf 1122313)) (lf 1466419) (lf 135805726941351) (lf 83570400722968)) (node (node (lf 12013756563) (lf 108858631045152) (lf 12013756563) (lf 12013756563)) (lf 105015844126878) (lf 8121139304) (lf 119855223881772)) (node (lf 120409073868947) (lf 5436465223) (lf 3178833) (lf 1116994970223149114)) (node (lf 10847144907794593103878) (lf 66526426865689) (lf 1035944471588290644) (lf 1117012562409291866))) (node (node (node (lf 9664831620) (lf 999876089399148556) (lf 9664831620) (lf 9664831620)) (lf 101716973740181) (lf 1958059) (lf 7084387479601361141788)) (node (node (lf 99516339658901) (lf 936845485422542896) (lf 99516339658901) (lf 99516339658901)) (lf 14161584323) (lf 3178761) (lf 837768493448773684)) (node (lf 86321998758028) (lf 14966972615) (lf 3252619) (lf 9150566950839874437184)) (node (lf 101166882275492) (lf 12913153249393756454942) (lf 126451354222603) (lf 8456634468)))) (node (node (node (node (lf 1204359) (lf 747672310840082440) (lf 1204359) (lf 1204359)) (lf 3288719399) (lf 15101313232) (lf 810731502521712664)) (node (node (lf 927837191354318982) (lf 936849887629803542) (lf 927837191354318982) (lf 927837191354318982)) (lf 12953526425) (lf 62129789796432) (lf 1008892086894460956)) (node (node (lf 1253401) (lf 1071961172301643838) (lf 1253401) (lf 1253401)) (lf 1892551) (lf 3326235) (lf 981883683269722164)) (node (lf 53328528777241) (lf 14698569875) (lf 126452897726508) (lf 126451354222668))) (node (node (node (lf 13221601413) (lf 6124985642184786214924) (lf 13221601413) (lf 13221601413)) (lf 12819226791) (lf 1892455) (lf 83569595219992)) (node (node (lf 1204243) (lf 936845484885409824) (lf 1204243) (lf 1204243)) (lf 69823350956091) (lf 135255098540210) (lf 102263037575212)) (node (lf 101165338640520) (lf 14698537163) (lf 3260721) (lf 8265006138411358617658)) (node (lf 11476983971) (lf 16577716423) (lf 98965107228724) (lf 1035944470984310868))) (node (node (node (lf 1188963496369373188) (lf 828747003226963980) (lf 1188963496369373188) (lf 1188963496369373188)) (lf 483379) (lf 1108016365720846502) (lf 9150620972045170425880)) (node (node (lf 29139004465171) (lf 122052770775072) (lf 29139004465171) (lf 29139004465171)) (lf 4362584096) (lf 16712122552) (lf 123153758814252)) (node (lf 981886983952621714) (lf 6375989323) (lf 3342673) (lf 1035930177333149754)) (node (lf 1035923583015338118) (lf 52232909840411) (lf 123152013983755) (lf 1117015860944076896))) (node (node (node (lf 647185) (lf 675621313871790100) (lf 647185) (lf 647185)) (lf 101167217918100) (lf 15235375275) (lf 8486367050803601473564)) (node (node (lf 117110136316053) (lf 936853188446388286) (lf 117110136316053) (lf 117110136316053)) (lf 15235375299) (lf 3293449) (lf 864790091213045812)) (node (lf 2214846487) (lf 62128917192781) (lf 83571943768088) (lf 105560633278528)) (node (lf 101166882259080) (lf 123710025195727) (lf 126452293746699) (lf 1117019159881777254))))) (node (node (node (node (node (lf 286725) (lf 828743704423596040) (lf 286725) (lf 286725)) (lf 11745452195) (lf 1008928926708908190) (lf 8486204919017992585240)) (node (node (lf 81605370723245044590002182) (lf 81370840039444) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 4228177943) (lf 69826438291503) (lf 1116978477548535836)) (node (node (lf 6641530511650192507012) (lf 936857586492899398) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 14295801989) (lf 3244303) (lf 1116991671688069172)) (node (lf 4228112407) (lf 123159329751184) (lf 83571944226840) (lf 1035933475868033088))) (node (node (node (lf 1597603) (lf 101164197281800) (lf 1597603) (lf 1597603)) (lf 7449468971) (lf 1892579) (lf 8264979098121896673304)) (node (node (lf 5435957257) (lf 891795196571336726) (lf 5435957257) (lf 5435957257)) (lf 34638576050203) (lf 974899) (lf 1035913683719208988)) (node (lf 48930482233367) (lf 14027382921) (lf 3211559) (lf 1008905281033994292)) (node (lf 87045020344130017658339344) (lf 46734747664404) (lf 98961147199499) (lf 1008922871475208276))) (node (node (node (lf 188423) (lf 7231790286609372577804) (lf 188423) (lf 188423)) (lf 62126769446929) (lf 65427989127207) (lf 954846692342661144)) (node (node (lf 10134659219) (lf 114361557975072) (lf 10134659219) (lf 10134659219)) (lf 106115691405487) (lf 8523800679) (lf 1008922871206674476)) (node (lf 85232590957989897410068490) (lf 42336231399437) (lf 3211591) (lf 954865382295502906)) (node (lf 55528894341157) (lf 122059885166742) (lf 1116998269764829248) (lf 8486511200076538052698))) (node (node (node (lf 106507) (lf 1071933684510359564) (lf 106507) (lf 106507)) (lf 12550824083) (lf 62129454243941) (lf 85769423519772)) (node (node (lf 86321931657363) (lf 936849888703545382) (lf 86321931657363) (lf 86321931657363)) (lf 12953518256) (lf 69826908110910) (lf 126451354222636)) (node (lf 18143888187405) (lf 14027448523) (lf 3342687) (lf 8265096213702441074752)) (node (lf 11879637129) (lf 122060489244874) (lf 126452897726564) (lf 1117015860944175200)))) (node (node (node (node (lf 548875) (lf 6124994647185017716744) (lf 548875) (lf 548875)) (lf 26941055131685) (lf 53332689952801) (lf 954846689523761176)) (node (node (lf 1695889) (lf 101165136347158) (lf 1695889) (lf 1695889)) (lf 64874541793302) (lf 16040911055) (lf 954848891365916700)) (node (node (lf 7822230220957683957892) (lf 1071971072872398928) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12027736546106338197510) (lf 3162391) (lf 8486457135990288580660)) (node (lf 12819095707) (lf 14698586323) (lf 83571944439832) (lf 1117009263874179148))) (node (node (node (lf 1409359877) (lf 891787498916200456) (lf 1409359877) (lf 1409359877)) (lf 11879702699) (lf 1859747) (lf 9150422813661565763608)) (node (node (lf 9731940489) (lf 855785094605422618) (lf 9731940489) (lf 9731940489)) (lf 105015911211163) (lf 64877763379250) (lf 1116978477951549468)) (node (lf 48929945329673) (lf 13289160840) (lf 3326247) (lf 98964503035956)) (node (lf 1335331) (lf 14295908500) (lf 98965107015732) (lf 1008922873220038740))) (node (node (node (lf 1237127) (lf 666609716570521612) (lf 1237127) (lf 1237127)) (lf 12953460911) (lf 131407143526567) (lf 1008889886931681304)) (node (node (lf 10403111059) (lf 130854232637472) (lf 10403111059) (lf 10403111059)) (lf 105565935583390) (lf 2023655) (lf 116556688949292)) (node (lf 120407060603027) (lf 43985633050636) (lf 3342663) (lf 1008908578629353530)) (node (lf 98967120789636) (lf 1108007568218308758) (lf 1008922871206674439) (lf 119855223963738))) (node (node (node (lf 42334217805837) (lf 101164465848332) (lf 42334217805837) (lf 42334217805837)) (lf 3557179412) (lf 1621357445551800420) (lf 810733702350274588)) (node (node (lf 117108525670547) (lf 101166479114282) (lf 117108525670547) (lf 117108525670547)) (lf 5570650179) (lf 3252619) (lf 136347898544172)) (node (lf 86321998758028) (lf 13893198023) (lf 3285391) (lf 954868682575216704)) (node (lf 12416491657) (lf 1826911) (lf 136348502524004) (lf 1117019159478976612)))) (node (node (node (node (lf 1204357) (lf 101164196823048) (lf 1204357) (lf 1204357)) (lf 26391299260428) (lf 53332220182560) (lf 83570400264216)) (node (node (lf 1433759) (lf 747680007421476886) (lf 1433759) (lf 1433759)) (lf 136902151184565) (lf 62129856913457) (lf 8486511165991677591580)) (node (node (lf 10268893331) (lf 909831584239665214) (lf 10268893331) (lf 10268893331)) (lf 1630403) (lf 3195163) (lf 981883681524891700)) (node (lf 14966841503) (lf 1728707) (lf 5100634123) (lf 7517012044))) (node (node (node (lf 9463472261) (lf 5682263784414951669772) (lf 9463472261) (lf 9463472261)) (lf 11745452199) (lf 57181383442468) (lf 864774698855563288)) (node (node (lf 14026940553) (lf 999883785980543002) (lf 14026940553) (lf 14026940553)) (lf 855786745484361882) (lf 1859795) (lf 1116991671687872556)) (node (lf 84122707067016) (lf 12175202411205714526218) (lf 3178801) (lf 98964503134260)) (node (lf 11208532131) (lf 14967005383) (lf 98965107114036) (lf 116556689080404))) (node (node (node (lf 9739988966106397196292) (lf 7305586270103599759372) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 434227) (lf 131407143297191) (lf 1116976278525476888)) (node (node (lf 14161240211) (lf 1071967769371164704) (lf 14161240211) (lf 14161240211)) (lf 1581121) (lf 8121139288) (lf 1035951066443415596)) (node (lf 837756402579759250) (lf 6376005711) (lf 3211601) (lf 102263037919290)) (node (lf 11745419427) (lf 66526963769369) (lf 116557293158484) (lf 119855224062042))) (node (node (node (lf 10470137988) (lf 999876090070286348) (lf 10470137988) (lf 10470137988)) (lf 99517816152213) (lf 16040878283) (lf 9150422815860589019164)) (node (node (lf 117108525703317) (lf 96764003287088) (lf 117108525703317) (lf 117108525703317)) (lf 15235326147) (lf 3211529) (lf 9150422829054728552500)) (node (lf 10537304204) (lf 16040714439) (lf 3187075) (lf 1008911876358930496)) (node (lf 96768164659336) (lf 12913288357932668928030) (lf 1117019160485757030) (lf 136347898544228)))) (node (node (node (node (lf 1335431) (lf 855785093397463048) (lf 1335431) (lf 1335431)) (lf 4228259887) (lf 15101313232) (lf 810731503327019032)) (node (node (lf 1187857) (lf 101165136805910) (lf 1187857) (lf 1187857)) (lf 16711688377) (lf 62129789796400) (lf 1035913683048103964)) (node (node (lf 18143619768341) (lf 114356189331536) (lf 18143619768341) (lf 18143619768341)) (lf 15503777987) (lf 3244321) (lf 1008905279289163828)) (node (lf 35736342732817) (lf 1744981) (lf 126450682658827) (lf 1117019159478976588))) (node (node (node (lf 11074183301) (lf 6272559594774731063308) (lf 11074183301) (lf 11074183301)) (lf 16040452263) (lf 61029942616163) (lf 954846690597830680)) (node (node (lf 1543675923) (lf 1071953475719790624) (lf 1543675923) (lf 1543675923)) (lf 4362592303) (lf 2023543) (lf 105560632983596)) (node (lf 101165338624136) (lf 14698504387) (lf 3309873) (lf 864793389747929146)) (node (lf 12013854883) (lf 14966907031) (lf 954868683179196480) (lf 1117009263874408532))) (node (node (node (lf 1188963496839159814) (lf 101164465258508) (lf 1188963496839159814) (lf 1188963496839159814)) (lf 12550840499) (lf 1071983720075411622) (lf 1035911485635477528)) (node (node (lf 29139004497941) (lf 130849266532384) (lf 29139004497941) (lf 29139004497941)) (lf 4362469408) (lf 16712122552) (lf 126450683117612)) (node (lf 1286173) (lf 7449731147) (lf 3342681) (lf 1116994970223247418)) (node (lf 11879637157) (lf 51683154083866) (lf 1035951068658057312) (lf 123153758847072))) (node (node (node (lf 647179) (lf 675621314945531924) (lf 647179) (lf 647179)) (lf 828761849185206420) (lf 130857051963562) (lf 864776897878818844)) (node (node (lf 99516339626117) (lf 104465953390654) (lf 99516339626117) (lf 99516339626117)) (lf 8338874188302428700867) (lf 3326217) (lf 864790092018352180)) (node (lf 4228128799) (lf 12396644407632502292496) (lf 810731504870522904) (lf 1116998268758032448)) (node (lf 1400875) (lf 123710025195679) (lf 136348502524016) (lf 136347898544240))))) (node (node (node (node (node (lf 548869) (lf 666607517547266056) (lf 548869) (lf 548869)) (lf 12550791339) (lf 1843297) (lf 702645112269930520)) (node (node (lf 1187975) (lf 855785094202769428) (lf 1187975) (lf 1187975)) (lf 34088216215574) (lf 13503584177088541540398) (lf 954848889621086236)) (node (node (lf 7822122132367603810436) (lf 1071965575314260038) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 116561454579844) (lf 3260687) (lf 98964502839348)) (node (lf 6375596055) (lf 1728595) (lf 1035911486239457304) (lf 1116998268758130752))) (node (node (node (lf 873787397950718084) (lf 101164197412872) (lf 873787397950718084) (lf 873787397950718084)) (lf 4228243495) (lf 15504007363) (lf 837753100285984792)) (node (node (lf 3288604689) (lf 8781541974282720559126) (lf 3288604689) (lf 3288604689)) (lf 34088820293674) (lf 811091) (lf 9150620974244193681436)) (node (lf 48929945346057) (lf 14027366537) (lf 3227943) (lf 1035926877187637300)) (node (lf 87046201075363972919820312) (lf 48384216432660) (lf 954862086109429812) (lf 8486511196778003169364))) (node (node (node (lf 319495) (lf 7305577262904345001996) (lf 319495) (lf 319495)) (lf 11215908654132681342992) (lf 57731273252903) (lf 981868288362102808)) (node (node (lf 10403094675) (lf 12348751904) (lf 10403094675) (lf 10403094675)) (lf 106115691405471) (lf 1040503) (lf 116554944118828)) (node (lf 102815008792731) (lf 44535388872717) (lf 3227975) (lf 9150539925943575281722)) (node (lf 10773348927598900822020) (lf 135254830104726) (lf 105562176995392) (lf 1035947767908565082))) (node (node (node (lf 221195) (lf 855785093665898508) (lf 221195) (lf 221195)) (lf 837768498751226002) (lf 66527500755045) (lf 1116978477548273692)) (node (node (lf 99516071190675) (lf 101166210547750) (lf 99516071190675) (lf 99516071190675)) (lf 4765294659) (lf 69826907979838) (lf 1117019159478976556)) (node (lf 15944663597068) (lf 14027448519) (lf 3309929) (lf 954868680830386240)) (node (lf 12416508041) (lf 122060489244826) (lf 126450683117579) (lf 123153758945376)))) (node (node (node (node (lf 548883) (lf 828744803935240200) (lf 548883) (lf 548883)) (lf 26941055131661) (lf 53332287299617) (lf 1008889885857513496)) (node (node (lf 1302663) (lf 82469277925398) (lf 1302663) (lf 1302663)) (lf 64875347099670) (lf 16040911023) (lf 8486484144393913319452)) (node (node (lf 7822230220957885309060) (lf 12348883032) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 1468229558381068294) (lf 3227927) (lf 954862084565925940)) (node (lf 14966579355) (lf 14295916739) (lf 810733703893778460) (lf 123152819290188))) (node (node (node (lf 2483101701) (lf 1071931485487562760) (lf 2483101701) (lf 2483101701)) (lf 11879702695) (lf 57731139264549) (lf 837753102030815256)) (node (node (lf 11879456909) (lf 101165405241370) (lf 11879456909) (lf 11879456909)) (lf 104466155454634) (lf 2023651) (lf 1008905279020367916)) (node (lf 48930482233353) (lf 13960265864) (lf 3162411) (lf 1035926877858742324)) (node (lf 2617548835) (lf 117112082825364) (lf 1035926879402246196) (lf 1035944469373681748))) (node (node (node (lf 1368199) (lf 8191020978444014092300) (lf 1368199) (lf 1368199)) (lf 12953460881) (lf 127008828350631) (lf 1008889887871205400)) (node (node (lf 12013723795) (lf 104459510726688) (lf 12013723795) (lf 12013723795)) (lf 864796144299262110) (lf 2039929) (lf 119854284357676)) (node (lf 120409073885339) (lf 1695823) (lf 3195211) (lf 9150593969139103825978)) (node (lf 1368103) (lf 66526963769429) (lf 1008922871206674443) (lf 1035947768579670106))) (node (node (node (lf 81000833945388945089052676) (lf 855760900920426508) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 29140413874196) (lf 1621361844068098150) (lf 9150395794262824747036)) (node (node (lf 117110136283283) (lf 855785096081817648) (lf 117110136283283) (lf 117110136283283)) (lf 13356277955) (lf 3318163) (lf 7084387492795500675124)) (node (lf 10537353364) (lf 14966972619) (lf 3309935) (lf 981890278594658368)) (node (lf 12416589961) (lf 69825498701915) (lf 9060728932) (lf 126452293746788)))) (node (node (node (node (lf 1335429) (lf 74772696530952) (lf 1335429) (lf 1335429)) (lf 1433647) (lf 15101313232) (lf 1116976278525018136)) (node (node (lf 1695903) (lf 855785094336987158) (lf 1695903) (lf 1695903)) (lf 12416622745) (lf 62129856716849) (lf 1008892085954936860)) (node (node (lf 10671562903) (lf 936853182003937342) (lf 10671562903) (lf 10671562903)) (lf 15503777987) (lf 3244315) (lf 981883682330198068)) (node (lf 35736342749213) (lf 1728659) (lf 116557292929068) (lf 136347495727180))) (node (node (node (lf 10000375941) (lf 666609712812425228) (lf 10000375941) (lf 10000375941)) (lf 12819226795) (lf 55531914428452) (lf 9150449835259330035736)) (node (node (lf 14027202705) (lf 999883786651680794) (lf 14027202705) (lf 14027202705)) (lf 1564735) (lf 1859763) (lf 864793387331960876)) (node (lf 101165338640532) (lf 12175256455500754599946) (lf 3211569) (lf 1116991672091082804)) (node (lf 11476967587) (lf 14967005335) (lf 98963563118603) (lf 1035944470044786772))) (node (node (node (lf 9739988966106397196292) (lf 675616916899020812) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 3959857203) (lf 135805189808295) (lf 83571340247064)) (node (node (lf 7748434236364146507923) (lf 1071971067906097184) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 35738356162593) (lf 8121024600) (lf 123152819290156)) (node (lf 981871590655615122) (lf 7449747535) (lf 3244369) (lf 1035930176393625658)) (node (lf 15503515811) (lf 1549304248956297240) (lf 116555749425163) (lf 1035951066443448416))) (node (node (node (lf 253969) (lf 675621310113693716) (lf 253969) (lf 253969)) (lf 101716973625493) (lf 16040878251) (lf 837755301054070812)) (node (node (lf 99516071190661) (lf 1071953475720118320) (lf 99516071190661) (lf 99516071190661)) (lf 13624729795) (lf 3227913) (lf 8043645206227906461748)) (node (lf 1302559) (lf 16040845519) (lf 3219847) (lf 1008911878103760960)) (node (lf 101166211170440) (lf 12913288357382577569822) (lf 1117019159478976523) (lf 1117019159479058534)))) (node (node (node (node (lf 1597575) (lf 891813890416492552) (lf 1597575) (lf 1597575)) (lf 7449485359) (lf 1843408) (lf 9150395792063801491480)) (node (node (lf 1140957193) (lf 101165136936982) (lf 1140957193) (lf 1140957193)) (lf 16711622809) (lf 62129386946608) (lf 85769423978524)) (node (node (lf 13745439023113) (lf 1071971067906162768) (lf 13745439023113) (lf 13745439023113)) (lf 15503843527) (lf 3277089) (lf 8486511179185817124916)) (node (lf 53328528777233) (lf 48933972369429) (lf 7516553227) (lf 136347495825484))) (node (node (node (lf 13221666949) (lf 6493920523659648335884) (lf 13221666949) (lf 13221666949)) (lf 16040583343) (lf 57731273482279) (lf 8486457120597125791768)) (node (node (lf 1812111379) (lf 104465953177632) (lf 1812111379) (lf 1812111379)) (lf 8523358271) (lf 8523817079) (lf 1116998268757737516)) (node (lf 1269787) (lf 119860593516738) (lf 3326257) (lf 8486367067296275890234)) (node (lf 15235080355) (lf 16577716375) (lf 1035933476472012864) (lf 116556689178708))) (node (node (node (lf 1122437) (lf 891789696731185164) (lf 1122437) (lf 1122437)) (lf 12148170915) (lf 1108012517094375590) (lf 1116976278525575192)) (node (node (lf 46731190542357) (lf 936849888569327652) (lf 46731190542357) (lf 46731190542357)) (lf 106115691389105) (lf 2039992) (lf 7517012012)) (node (lf 18143888236565) (lf 6375989319) (lf 3162463) (lf 102263038017594)) (node (lf 12416508069) (lf 51683154018330) (lf 123154362925152) (lf 1035951067114553440))) (node (node (node (lf 385055) (lf 828747003763834900) (lf 385055) (lf 385055)) (lf 99517749035156) (lf 1957999) (lf 9150449837458353291292)) (node (node (lf 117108525670533) (lf 999903583229689918) (lf 117108525670533) (lf 117108525670533)) (lf 1613893) (lf 3195149) (lf 9150449850652492824628)) (node (lf 6375612447) (lf 12396716473473078771728) (lf 837753097467133963) (lf 105561572802624)) (node (lf 90067113590792198824411146) (lf 15101321423) (lf 9060728944) (lf 5460866824533992112136))))))
set_option maxRecDepth 524288 in
private def p17020 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xeba524c3cf09a9291e1e984d4948b018c09e428b84aa0afc1454a4387160eb22fdc5f30bf612fc2f38a4188d6134a51fc3cf147528f60318330947712fc26a42cf846e0b3a51cc3a30946135251bc4a1086528d60a78a3387260f9a518c10104fd28be14d82e4945b01ac032837b069528ae08083ac935708dc15689aa9453011c2a5899312ee265400581d2944f0bac512c3131447274402c4a218062287e0518058943b274402b492b87c224aa50dc08d084a27e250cc4930882122250bc39307f20f92501c13d023125be10681b112dd27a6501849088a310b44f4444b8896114425d498184620942111c06904460a944c0497992f2074a50ac38b0755284e0c882d09423064c08c4a0f884610da506c2c70135282e118819513b125160ca89448193041c08780c904f126ce0c8804d13650156015816100a928260e980110625281e1bb89f8940b086c22184950911251611f89449407109422f49c99392016a153c257054d280612d82a8929f086c2218495129e074a4ffc021039927f607581c9004d27ee14d82d093f308fc24849cb832a272a4fbc4f3138127d60d9899d04060a8c16449f3814627024f8c0c5023127be11f89d492df08644b7820093db0084067827b039927ae15182d50591277627989890add14be034820d036214ba4e7c4f700b10bd617a82f30975272e11f82d0939313cc4c4811293232644189405d80860172297c2190a5d25d60238974937701ac4e5430d80920c324c3c17b130d26e61aa89b88d8308744dd457580d6273a1fbc36307ed15c602889dc8adf05ec4e440598086016202dc04300b5015e0218056840301a4100414380ce050a0a2c06702890c3e024830e866b01ac19a430b80920c2a189c04906250c46024831082270114089406f80ca01ba101c06904050cde03583368adb15d4360456b8aea15aa2a0c5410ae115a62a085688acb15042b2455d8a8215722adc5410ab5158e2b1856e8acf158c2b345618ada158228fc56d0a3d0156050804300a924be027892e83b7013c0ed4119809a0462491c04f124526ce11f89a28a5f14bc10040559366015202ec40f00b927a621580268a6f087405382d7048d14c629b85308aa315042a849e780460c1a4f2c025060d278e08b83c893c30c6c1e449819302080a283c49906fd074e02381d2810b141c04249df86861e4a4eec0b713b70d9c04d49d9816e275e1b4809a8ce70afc33949d586ea026a4e9c24d013502ce059809a93a3150c27949cf85d60cda2bbc0b7139915162a2854f8aee153a4e6c22d0135140602180850a0215d42798059000a25d22b9c0b71331151e11882d28a0b021428085050aea15cc279854700ae001c1854999809e08bc04d405d80ba26640d44039807201d24e5c0a306b213b24c6c35100862632285c50b0109271602189c487ef13841fb49c98086048c08949c7881a24f2276c04309d913ae27583108d83140404246b78d6e0b0c36049c5810a14042ba84f300b125d64ba81d28a1b010c286805c937f010c4df49c389ee14e2286c4f30aea143408949c1808601724dfc02f00a926f6021803100ad26ee16b824a937310341bf49b78636117a28bc50f0a2d26d6062899e8a9b15042a645038a06021249ec08506fe24f428049b3933206920ffc06903fd26c615d82d8935f0e241e983a28a131424042494b84ae09b2297c52f1296091a4d6c2bf05b126ae0c682d29353119c26949a784b60b0c15449a584ae0aa24d1c36b013526861bb840492d702244b5499f809a064408c4981810a2604298499d8aea14ba4cdc2d50495149e2b985269333147427bc57309ed265e09181a4931f095c135496f8a6214dc12444ff8aee13fa295c96f0491148e2bb853089e3011c4c744ef816200ec03944eb8a9a0214278850a861b148c29584eb09de13cc2a5830c932b141404244ed810a140428284eb09da13cc2a3830d861a01624c9c5730a8d264629585630a95263e0d981d2931b0bac18945378aee14da4c5c3650135143e2b9850e8a7b13bc29e430d800e0c324c4c5750a19261e022802f0142048c4b6c055010a25b427945198ada14624bcc9790a4526162ba85228a2b15dc28a45438aea150a4c1c0850a2a26062bb850292ff0b4c11882e492fb021428284ed0a1e044a4bdc50d12f315d4279497789de14aa4bac52b010a13bc2844973819a056a4b8c24712df021429a896d8aea14024b5c03700e125a6044808b05a5259e25f84e492cb131427242cd897e134a165c2cd012a0b2a0dfc1bd037e12ea4b1c24f05c9258603181f892bf12fc273495d87120f724adc4c709cd25661c580f50759255e031832e92ab049414544db853a136a4a9c2370415254626382bf05111e6e1de83b501ad0f2e17b83ca8f2f0a4413c47938f261e5c232846b0f391e5e3cf84670f351e4e3cb879508d21e4a4a7c249129b148c4a5c5750a692526044808d080914462b68510928f097413c44d9899613624a2c3770135250e25784b5078d25061f784128abf15d42af493f818a041a49ec5750aa524ee119849087970db419f43c5879612c41e2493785e224da49cc369080924de1b2833e926b130c499c3d509a924c60dd820a925f1154491492d87020e0c04d492b81aa055a494c4c309a9249e1c78391004d249612d82b9054d248e0dd823503b5) (q (ReplayFast.packedGroup 6 0x3841384b6f89960a7c26e4b6d85fe10da252c4a509cd2dae12881f493ab01444ea4b69838a09aa5b3c0e115192d961e9892896c70a4c2d84173827e257201dc03b02e510f621e8ae88b3b0acc2ce82b096c3120424e4b5f845a0aba4dbc4cd136d2d7618d832e96b7075c22f4b5988be07841964b5786362baa5aac29b02792d4e12a84c305112d465a582ae969f130c2684b4d85622d2e1318265004d284e15882b3046e284a5a4c3ef15792d1e1f784e68da32cac3684b4587162cf25a1c4cd09752d0625e84d4967f029c5644b3d951a03641d64b3b871a010401e83b094a7294c1354b3986020e9259bc0df0c412cd625984b708b12cce2b3854a96630f3c38f4b2f899a0c6c1e14b2d87260f0a507c1c5141d2cae0e28a50965328e43ee4b2780da084a591c25516452c960d088f09553119c5544a3981c628e2591c1c304d526a625f89a8895712ac1d24b2185a20aba58fc1a10332192252aca550cf12c7604b82d09637031c0824b19872a009a58bc0d904d92c562638b13857e1392588c46b15252c3e071894a961b0e5c0134b0b88d20b32535c4c114d52c2653f86aa960f11ac24e4b05894a134a219c42308ca10ca581c38907492c0626584ba95ff038c070860a95fb009c1328afb872e12ea572c0df135d2ace15d875294ff038c5464a7b8d52038c3de4a718902259252fc0e304e1295e15d82da94ab066c3184a2d80c604d250cc1a10f0d280e1d184ab895609b24fec3cf07a2187a4e7c0a5139d27b60c98a029373072c4fe42238302088a02ec0a500b924c606289ec9257119c53846c1814a2aca2fdc0ab0bf51a1e0238a7a87eb0d541fa428f814a0a3a2f5c3611431176e0c186868b930d8453f45ab815226e22d4c0a70d8116961ae833687ef06241fb459f831e2b922ccc4650bcd165611e8a5e87c3063c1f043df831e24aa1a5c235126101961a585eb07be167c0e2806500d2084c2cf44db88920c321a5c3df09b601940358a2d0b2a0d2c1bc841e8b2b0194034859914aa176a26dc5c914ae16521efc5a500d601941a585b70b4a0dec2d5837907be0fe420b43df8b52136c2d5806700d60f7c1f6841889b716dc51685a48993132426d45058a0a00040068a66944b09741584537841a14da186ca2506192be61bb8af7832a101257ac7b906021e721f0c0d507c12bce1c683e695e310a40134aef879e1342576c2b305a52bae26684588a2f06d40ed41458a2e051249ec49912792ba612a84ac951711245454ae781b2290a572c3e302ad2b8e0bd80a712f90b7612182dc95c3014402784b5899a117a257c56507e50f36028804d096a12bc1e64adf89022b7615f896495b70fb44524ad98146086c56bc56d12fa13cc001805695ab06cc4ba4ad3838a09c2278c22109e12b46092817b03511296252826c93bb27744df4acf896a12bc1e44461899a2afa22ec461095e1172566c00d06252b2e25f84e2959306bc5564ac78576257a562c38907412b0e2d085b9038a17b2560c1c5087128960088005144920be2658abe905b0144025882f089220b255cc8a50996024c0478051009a2ae42024abf80a201341c583c8957b131455dc48109c52ae61c983c8901f2094092880e9103047440748799102048c09488789103220408f888c956f0afc4ad4ab5848207d22c7c28511a115f62c7857c956713e42a48ab18616001c02b4aaf88f211ec22c4aad843625d2186c30d03a52aae0d78a8b8452074a4e7c37d139e155a1f0c3e102b51a1e1ed814485f70e5417d84ba89132a2c24445a783320b6a2c8c5910b4e180c07086868b4f0374071863c8b23186c33580df0e1515f62bc858301c615f22c7c5a70b1e03842c845a781be03742d34aa989821342553c46b05992a9625183a2954710d4550c4a109a52a7e25f84d093cf05c40b7803700e525e600a89e691e30afc16d426f81b209ba476c97900b121b603181fa841f23b4436820f11e101560bc8054953b0c042194a9b88fe139254cc063152f0c6c196487f910221fc0b08840952b03841364a938986134a548c255151f03741364a8d84aa09b24f0c4cd13c12a2e2b1850894730f3c51c4a2786b2289a154c25b02820aa2544c3cf12512a1e1ac82eb0a8b0c4c2a28336950b02dc1c24a8386ba2a061758449062529fe224831094fb01ac1ad856c94f7089c0c4899494f30a4c53bc0f7050129d601b80ae87eb10241fa4a73845a06dc1054a718982134a537c7fd0dda29a43c44a6d88d610e2535c46909a5229602688a494570e2c5154a6984860b62533ca1d0615299642681271065229e19f847c914b01441e24893914a229c2218892851f0d4c5118310850f0a1c252828e94c700ac530c34300dd297e22a81da94bb08dc04d40c389f2015a05ec0bd018620d24bec04512f914c610c82470a6207fa100c219036208341004a5b86c2110418945fb892e092a167c18d055a0b3a2fbc2ad12a517ce036834c815f02bc03945e7884610d22e0c29d09bd16c6079827a821f03ec149827a8213043c00a81088b3b08dc16842118422179a14ac38d075508462ce85f30bf617dc0328069042608440e28241048616c42e0829505c9296620f841905ca282c1704a5780ca01a452ac1c50425294e2548436816302c40394a5184aa09aa208c3ef0821293e1c683ac949b0e341d84a4b8716) (ReplayFast.packedGroup 6 0x152c2b185ea801b125c10f80ab08820d4c024800d0622152c4c985670ac6155c4ca846f09160dfc16083f112bd26ae22083530a72264c18845298a5214ce0ef88408a5321442208ba110710ede41b817702f205fc0be8835109e210c5b1811b02620ef43ff88470592264c27b8ab0859326ac41e8b630a660edc41d823b03be078c14d8839107e0b240d8820d054607fa1dbc3bd135620f44238b6302621ffc08d83b7077e01342948853047e251416982ab143612ea294c5290b92001c50e4bc99516211a5e3c44905ce0d841894b99807a041a5c9c3d307aa1e9243fc775079e1d9a0afc15f10fd2ace559877c91032e4c3aa873f1256220239fc73f05721d6a3aac77f05721d525c9cb990d7624ac4cbc2bf05861cf235dc2bf0e7d1ade35b82bf05721aea39dc73b0e9218e41e883d30fd118e65c98638911b145c0fd4127918e2054093888c91132e64440473b97320afc39c83cf05861cea274c96709d121de331865d1256195a096c127025a04bc43b467f8142265a2e2c76b0cfe038c37f45bd8b7a1712322c6710c890d1e1e084ba868b045c09c4341868222241a2884a86830d1c1a08848978b0a941014bc386a6103c1bf45558aaa153c19a4b37807e043257fc2290a011db6159818d055d19c657f8b370ce1163e448858f11711d263a482b90ed909f65c0827c97830e2c5a14bbf885e12b244bc3d5147510c645f8123112d096641c84311089045607481150271036e12c80db04d92ee65dc8710977b119c32c4bbb97161c9c234872897730c0438249d193a2016a0f8c1db03e11a6634c80e30f552ede26382c309cd1e9e32884690ca518fe3d383d50c7d2ed630f81c50ca92ece1e783d30c952ec634580e10cdd2eae1e783d30c992d063d987bd08ca1ee2565c4650ca92ae6088813894cf070c4c74a4988d211ac3d74a238f62119c3db49e5898e0b0c27249c391d2227c142890092e307145514939838a263a150c1f303ea018c15048ab831e2eaa17cc39305f1091e12389be8d3b11ac34e40ad87de2b2a01ac0350159058e521803f0755057e455816302bd24ce06380cb07cd22ae0b2815e90bb29c43314785888e193a39fc78505861cfa26dc36109b5216e04f805882bf21740af885a8a5306cc1b0852882c7058c455480f901e04bc091889c848f270c12348fd85d60d6418948e78a7a16a2298c1b1041a14c2297c83f107214bc41e4695823a210233dc069043208344b846058d2a18140d1867a9033064c49c47778fae1ebc1e787ec8d37110c555852d0ad211b2327ca2906260034305c01112e9066e30587770c72066c340460b8c161a6c0cc864e8c17068c0d0860a8d8b03ec1404041808227940e644dd80820732265c4cb09b9183e5cd802701ce09ea306c06316b9128623584a08c0303ec1d745e1897212cc1e345bd8b7a183c1e7860c8b8b1b2c36c83d10c2d16f61ea83d30d89145649383aa82870cf41f240bf872e0f22016c02d017e057c05081430a2a015a2d1c0b5009606544eb430b86b20bac185441386f6104a1e6c8e7050a23f2085c4cb0bc2042c1e685c5079e18042d18b450b7918062e284cd114a0fb455b85f9125617ba2e2c10b0b8a180445285e387da2ada2f0c10b1682171456d8ab9156e18022e2c4cb0b89177e1b081af0a51160e49585848217132c0858583168a16e22c1c10b099a160c2588b3c8b0716bc49585ac82170f3408585df097a013402585e1027629242c145e1897a292414d85828bbf0f3408584bd1265042e26583cd009a012c2ec810b0bbe162c1e888068bbf0134025813482170134025801b0026042c2eec29b02750f3655c85e10bbe0f3453585dc879b2ae42f08ae1079a0fb42f1411f823e047440c49f584b60ae414445e380a2013c22e847f1596178a2fdc21f0bf5264611089f48d83288c185452988922644545400f8a5213e402b800503a5000e09186c10a2215bc007800314cd0e8e1c480df07452e8e25884b301ad02b605680728a2b145427a4b4d88a612ea440cba30f1121e6013814b1699201643c8815110220125d7c20d05b12bee2668afa975b056c0b84bab832a0ac2519c3ed14652ea6116820a974f097413d4b638316033408c4883831a056a43dc25d16c520461788026900f20444418807024621ea447c113001215b2408c817102204a44474817823a047c40b42f985f20cfa5d2c16b02790a2e263828a97470ae43b0414982920f9a5d0c02f051d2e6615f8b98973f0bbc5cd4b9d81d6009a5cdc25f04c2009a56cc04715b12e661618740972f04641e24965924e009c07683ac89d313a44b287d107de1f825cac0f305012e4e15c862e8a0b0124282473985861ce2506c0c702e1088e0d98222858b0b145064b918026007c0258051171f0c1c196445b899a116a5c6c315065d28461e48a1107852e2e233846b0e5d2e26045808905a12e1e5c08278946b0fe451a4b858dd207143994b83857e29a218ec31d08b12c5e58b8a4296b7133425d8af1884e2bc2214c42916b52db60a78b83146912a60e2827104d603642548b6d07612e0e201859c970307240e5802696ff109c18b845e96fb0c6c1944b7b872a109c5a14b79898e2d1a5bbc0630659128626a84a108692dd60e28598894704fc0b743dd89460f7238dcb2b0e35280e1e880e114052dce15b8a6896e3))) (q (q (ReplayFast.packedGroup 6 0x2ec20683db0bb612bc28d43d79076089c4218221107a00844a9437f8452214c001836b0aed0df603f83b686a3110c11481d30a5a156c2a083f086830d5c1b0884b0ae2211a115c357045626520e8c40f0092213c1aa817f03a20f2a024c40f10a2141c1ab804910a50bb6054837910920d041a8837c80930de4028824105da17ec02442ed90a20144176884300c22512176c499081e02a416b85a90a76147c568856680930de412087ff017204bc4a2804900b902ce1ba8003046602ca0e8c3d907e5071e11989a282ef0284097805680670d5c0bd80450152103c249855306fd000e0e3883b05da212c00183550a05000e176884b0152071c41d8177106e07440018843032206340ca8833017a213c206843f109a25f408982290a2615742b283d712ce0fd2001c2ed109602a400187ff03a220dc0e3883b008e05dc11380850a3e27cc4198193109e103422280330351111616b8a8a806700cc426443f824a21320e8c1c7087e20ea001c1c7107610fc41b82ed109602a400181c7107605dc2228501109e089c10d840d108627bc4e084f90a3e0b640d440a9815220da001c003108e0bb442581c7107607443ff883706462144422884d0886103c42984eb0006211c0e3883b008e05dc2aa85c9010a15841e583d908060fcc42745c9838e25d441d455585da212c424834105d215541be41d18b92071c0e8883a8b931b044c480010cf513ae034806b107a11e4424400385da212c1a980031066062c41a806702ee071c41d8047106e02a40c88843044e26544c98097012a0c442e4843b0922214a019c033130e214a001c2ed109620dc0548353038e20ec023817713e6210c0c6883500ce281427581c71076086c41f82ed109620dc1a980a900062742502c1c7156220ea4f9c1c70a2f0a1441d42ed8a2e20fc17689d1943a1ffa28bc85105da1ffc41b81c7107605dc10d80a7064a211c22385170c9d0bb642882ed066b028441b42ed866a071c41d817713a2211c223864f044e210c4f782ed12f627024f7c19114c926260e3883b088a262442749d193a2212403581c71076111442783350d8226264e084f309ee262434382ed108527460e3883b066a05dc190884500621484429867b12eb08844b6c479107919ee36081c71076011c0bb896d087f019c41a818b031a10fa290c22900150cd6290885300f60cd427985358d822702222c1c7088a20ea290c1c710760d8c2814517838e20ec1af8503909e11160c98195087f20cc1a6c28510850cd64c4899d038e20ec1a68843066a213c0c98562869b06440c68837106602f42b743358106071c41d835b1092158c0c5883508f220f40d98bc4838f145c36081c68507029c41b41c79082079c14181c710a10a0e141898905db05dc0c8818d106602f4089428389e60a0c28b424b843e092a141c9f308dd091e289854d0621071e12388368067213436087ff02ee20dc09288331082062c0f381ef03da20d441d8851107e20e40338047044e06bc16b80a715aa25d433d85030a4214d4222843f050620f42a785a9093211941368479095a071c42482ed00660d3419a4987906e210409787ff031620d40338193109e05dc1b1885103ce07bc0f6883b107e20e42218b3e929b15842a446c1979a213228bc46d0ffd11be147883e848f0a3c2378853107e08763ff884305ae08740508533107200bc123820d107a24bc4918847087611e4513884888df1ffc0508843051e20fc24a85a90a7214cc27b89bf10710a3e0f188408497125412540a380a2026c52e823b046220f441d883f00d206cc14780a308de2ab21f8c229069e0dcc1b3836d0916213c4258849014a17ac1f8837e85cf11044e8831080f3020c03c821705d60b9c21d8517107200bc36042e780f2289c0178b32857b0dec0d482bd05b1096642282e704b1121e0f28a05107d11b60f38840851f111c221884713de214a055c4970156085c11d8237107620f4243883909e22534236422593d606a2100c455108e214404e808d0112022c10087ff016a02cc4258837107e126410c820d049214fc2ad8bc31099080604e802f00b213cc4ce8225040220fa112c0b7109608941a98357108e11544294225816e212c017843b044a0a3c4234225906e0274021806908aa214c11289870ada20cc0bf88ec97a30b7c4e549eb8236048c08c883283ff0864106824713d607fa5e7c0a309e627045e6c12f106d271e1aa89c69797027442580b5174320dc3ff884d025e2702599c84103be20e257fc44310a1223e50d88388aa7155c2a9850f111d02ce02580b295ab05f410e856c8aef086c110883f0aee20f2558c44710a12a2e41f8a1d83de2102283c0ab0a0d2816006885088db083412442598882096452d8b3308d9266e0348ad4859f20f41678834890f121c50e45a388920d844c98527062615a60088a8a890f02ac11484da88df01dc22184f10a5a1504002c2b7092a110c10d8a05090e0d5c1b1884b109e06542378005036620f411b85a30ffe016427d853d13360b42237c4950886086c0e9852d0ad2257c237400b8886002c57f4a1d8ffe286e0f68840935720cc476c3bd109d17ee41b80b902fa2514421400b8002002c47645eb80d60d442804567877a20ca2b1c28510650b061db8840801b26ac00685fa80930b5c421400d8882087c1a9800d0626) (ReplayFast.packedGroup 6 0x1ffc41c802f00b213f412389c50a9a10ec566416d906e05b441f8001108e088c4298449010a20cc1108841056a028410e42b5830e193a111c4eb106e05b441f823307ee02144198187044202ec4be81230d2a08760f787fe83a31124327416d8506021441981870002211c11081139562193a05fc085027e2e8c00080be818708bc0ed40b38ffe048c10e403388da20ea000c085106602ec019884b064a1ffc5328001010201ec089897b02d90006019884b064a1ffc190884500620214532883301760004427818713910006019884b04460214419801b0006000441f8a0b016e210c4cc8516800300cc42583250ffe0214419828301a20002019c0851066034404280330ffe2994054883301761432019c84d010a20cc11080bb0646030c41b8851108a05ec20780330226214c28980b30ab6159441f81d105d900060428833044202ec15a8113000225f215ac08514c9091e1108923107a01a44e24223810a20cc11080bb069e0dcc1b68367109e2124425818700d602a44be80c31065060614189c082db0c8453289bd108903460bd8836818710fc41b40018a22000406140cd851e20ea042c2210176033406780d1106a019c042816d0302214c119823f047208f441f8843107a20ec14182a5008e088c42383bd109e115c42485db06b6260a111c0850302214c11e883b047220f40d9822104462ac40e94223810a0604429823d1076033441a823f108608e441e82a5036608841114181810a091c41f822d045e20f441d81810a4a0ad421d84f0856b06042928085048e20fc117883b045a20f40d98bc9010a091c41f822f1076033441a8231108608b441e82a5019e0ad43cd884f10a21384221875a8303033441a8085048e20fc1188843045a20f4152822f107606cc1108180848f091c3ff8043019a20d4141816d00ce08841eb8995062713dc29a4247819a20d40428247107608ec4218235107a0a94421883705ae0a0c29881e11071091e141816d019a20d40338247109e0d8c18987ff15fe0a0c564888e862705b4160c52110a1091e1eb828302da011c066883500ce08844ca83bd0b46211a0b6c0cd058220d2042c837066e214c1eb80cd106a05e4123883b066e214c57f82471076088400d800302da026c04e8313108e021442480d1019e266c41e847b068d0c4e19b88530036000c0b6809b013a091c41d80cd106a019c110844906c220dc0bc8a2907e5021619b885306ba006c001816d013602740428843048e20ec02380cd106a019c067822101760c4c423879b05a6213c15181831306176a189c33710a6091c41d844906250cde0b684910006033406780d1010a210c19b88490876112c1898846866f11e457643138036000c0b6809b013a091c41d80cd106a08841ac864f058305e441b416d8582091c06680d101520fdc425836906ca0fac0b6419f866a1ffa0b6c8350152212c1b2884906d2213c1ed836710a605b422e8837107602a44258367108e1124347819f07021f12160c34f04420b041a782471076011c066883500ce088428489950a1625dc4c985510796214c19b836d108e11242b4834f06250cde066883500ce08841a782471076011c285855107962124429834f00ce0884023850b0aa2265427b8993066e0f6c42783731502211a19bc34f066e0bac1748847108a0c8c5d043cb869e0dd41bb8371108e213c42483db0ae9088e29281818a46080a042c3cb010a0fdc0668835048e20ec06780d1089a011c1df84bb08ee088a042c3cb07ee033441a806704420604123883b008e033c068844d0a16154404285190176213c23a884907b6176c152883d08ee12ec19b82eb0782211a23ac835008e11e4111c22310791136226884f06be0d6c423884908af11d41a3444d877a211c22683591091113623a83bf097502161e583f7019a20d40c082471076011c03382210036000c27c8085069e026c226884f08ae0d4c1de884688af0f2c27c80cd106a06040338221048e20ec02383f7010a006c001834f1796026a227c491087613c44b6444d86aa2f2a1fbc01b00060274054809b06d6212a1e5c0cd106a091c41d801b0006214c1e5809d0152026c425836706d20d94423884f10920f6c541894d07ed0f2e42980cd106a0604123883b008e019c11083d7010a26542b089930796211c22483f38c160c4a1e5c0cd106a0ef442783f707b20f6c1e5884887af033c066836306c2213c3cd8846848f0344067802103b6091c423844f08ae12ea123c0d1019e00840ed83d710a610ec066883504420fcc12383610152212c1b283691092213c17583db0a89091e23682470ffd0fce06880cf0042076c1eb88530036000c04d83f30ffe121c05a884a87e7006c001809b013a0344067802103b6033441a8221048f0f5c42983610876019c16084ec8443008410b822107e6214c0ed82471066033c06883d6848f085c00d800307e6214c010822103b6123404d807f0176091c03087ff022611160918836848f085c010822103b610ec22288470106091a222c221088a0fcc4294445804216521f9c221043e11ba1f8c1db07af11345a642219076088441e822710860f5c1568023003600545a5822910a6008423b83f1109e0e5c57e83bf01ad0fc641d8221107a08a442984791092089c42183d7055a20d4151801b106e0dfc425808300fe)) (q (ReplayFast.packedGroup 6 0x86c01987ff0506214422389bb109211e441e84f1130a13cc53289c08153011c006883b043600cc3ff828306a601f6558830c801b003411a883d047a214c023828310a21254299896f107100360278003001a212c4c58849015201f442340a9801a212c027800313b501f6006884b009e000c03e89d7109d01f6006884b009e21441ac8047050600cc3ff800301360dac4298441043e26ec02cc0591081003602780470482000c428809b01762144006831f108d0036023800d091a214a02cc37d030e20ca023c83f10a2033402380030886111c429884704662752023c0330ffe011c0278051066a20ec423884103d220e40d7802f00b213cc2a1898503a6020c1884047808e0332024c5430621011e02488530066000c03e89cd107a067c278898509e6011a03ec22900661ffc0018099069e01f418688470ae20dcc1b6884b109e212424985eb06a2060c0c481b3106a210c41e82ad14e606bc41c407d8066067a024c0330ffe000c02282331096026c054837506e2211c424898d0a9a13f4023cba100672a2c50d807d10a6012c023884b016a000c0248367013620e40198851092a085c1418837088606bc0e9894f0a4e083429c883d0b5208dc421407d8096011c42580b5000601241b3809b0506090441b8239047e210c16b8a1b0a5d0126023884b016a20dc0258003108e012403e885306d6026c11e8239047e20ec41e884309e2149c29c8537111d01f642380471096214424a8a1b064e0962024c0b510a2012c0018447088220ec429823d1345011e0198851093220dc0238833017e0124423807d0a7e156c2d588ec80fb20dc00085a910862104098899e8093086c1a984470a0e155c4c985271411011e10d828310a220dc0bd8047108e0d4c3c24047817e213403e883702f6086c023885109320a0c02589c7109e0184069835710a62514024884311ce1562069c21b008e24f203ec83702f6086c023828310a201f442681250aa6141a05fc837081e213205dc83f09320a0c0ed81b5037620e44b7883c80f70a3c1b9804f0086000c41f83bd106629940c084f7017601ec04d40bb815208ec11a823d108620f4429818500d208aa03dc0bb0002000c41f884100f602f6279899d017a210c0ef883909f614f4491883d0a6e20da05ec08b03be20e404e800303b6248c0d681ff107902ee599802f0157027402c408585060c4a03dc11b0232299202dc50710a1001619088450ffe010c028800310760dfc002884900b6214c022883f144213cc0428843106e0a0c021807b11da158a042c00300a2011441f8283106e01ec427831b140d01ee0bf8a7c80b70014424805110760dfc3ff8321108a00c41b3800306ba016c04d8571013a07e402c82c1106e13dc0be817f02f605e4421884f10660b2441a405b90a220ec221835d05d21ffc01880030116028c421805b107a08b441f81f905060b040c283b71065016e00181b309e214944c285230a9e13cc10185a500b60a8c15283d914ca25cc41a400580a220ec1bf87ff06422114018884d10a201ec4298443000a021441f822d107a13c44c284f302ee20da042c8511076110c3ff82410506288424a81f509e613ec0e189850a7a13c41098248800b0c84422803110a20d9c0288003013615c404e883f00b220dc24a84f309f615ac29e80050b52210a03dc051064221143ff83670006011441f8a2109e6261422787ff064221140018051008a20fc51084f7050608fc11c8843107a01a41428833077a213c34387ff00f60c84422803100b213e428f8081109a0144000800306c6214c022883f010a14cc41d80ab047e210c2b18119106e046c059c40b05ae06a2055c00300a20d8c4298045107e0d6c424807b06422114018805909f2147c2798081109a20dc097840b08f206a441e82d505ae2644421408580a201141b381f5047a11542484045816e071a007c8370ffe0114001800f04662762022c045024601ec04080010006013c028883b108e0a141ac8843109227044e584f905aa0214169851f017a20d41518225080e02ea007c8370ffe20fc007883b016620dc3ff800f107604441a78a0708aa114c423835910920be41e4400f808a048c03d80810106000400182851086272c16982d5054602ac05e88350176101c1128a070a3e10ec00740bb81022be41ec81450add02ae00082ab010a21241ac8847076a0eec23884ba810b05d42cf4045847a08fc1a6883a8003008c0008847017e20d4022834f06be0d64427884907c60cfa022c0ab02da213c10e80451076000442380851066088441b817b022502ae022883b0002211c04288330176034c4298449050a210c1188237107e20f405584f1109614b42a68a83178e212449b884481a7011441d808501a620ca05dc0451076021441980bb10a6034e11f834c817702fc41a816d109e0f8c42483d9008a20ec000884708922a1a022c0d3046a20f40348221045e20fc14180851066011411d8843030a265428780bb106e25f42b7869503ce1ffa069c0bf106a0354069802104460fc442942238446091c3ff80010a52211a123c001090e211a111c16d109e087404288330036000c4258369106e026c0bd80b50ffe048c00088470442141210ec01b00060274054809b06d2212a0b6c16d1076021441981870002211c110828f107e210414181e703be) (ReplayFast.packedGroup 6 0x1062098c2bb1349017602e83e881f303a407c8026805b05e4016412782f619fa017c4cd005d000e05b8002822700ac42d4109899a2dfa070c38b02c503560c5897281a7005449840d18242205a067c88d03f103360828109007e0a5205fc0f9017b0c141d740bb86060eaa05cc0d9094502d61e984d08167120424d40ab847a07e203fc07f12460aba054c4311039028e2018148813b01b410a4085819e099a005c4810015020e1e480c51421020610481c080ff08ec0ed407d88462a7203dc37b093d01e6079813c80d7102c16d4069899a27a2016c1290059019e0288b9e80bb05540ac818f07c9016e00b8021020d00de0b8803702dd01660658b1880af0ffc20e83670789011e14b80fb075a12e41c7839104f9010e5cd84ba80671e7456f87a080630ff40a4402f884e0c72014c02901be038433640298d12037438740118dd21b641bd86c2801f2ecc31f400b88ca126a004c80f024d001e0818b3b0019001631c82bf0586188a001c23304a10006002883b051e001441d80330ffe000441f821f0432000c429883d108e248c03c8453155e2122002c8410002089c421822910a6001c043837f1096086c41f800b106600cc3ff88370246020c03f809d000a20e401789bf09f213f428f855b17a2213c20685ab057a273a002c001043607a441f40038002086441e821f10a6086c497883a800300040198029000e02e441b800f108e0014599800b106600cc3ff8123005220fc003809d0116000c4df84f309f6267429e8011107a14dc0048842802313ec29e8029107e00040078847000e0274497885310a2125412585a905aa0042014c001001620cc003808b000602dc1a0884b10a60d54014884f107621045e8834c8053003c42380330ffe0d541ab884f10a6115403d400f801620cc019835306c20d7c4258853001e213a000c00b106600cc3ff84450001003612e827e801306c40ff40018002003441d800900d2019c41e8835037617da006c00b00661ffc532800b1066001c04e80330ffe010c00682d5006213cc27c851f106e05ec33f856d00ce059a006c001001620cc00680d1005100c6003809d006627043ff4029805220fc005883300662b643ff40298002210416f8009001b01a403382ce8013002c4198007106e05ec04e80330ffe010c56b4001801620cc421851708de002c41988430a2e002c4198843030a00cc3ff8043000e0274004856d09e600c4422800d005200bc41c81b5000e022c04380330ffe00040ed843b004e204417788491376211a006c00b1066210c0c280330ffe010c003809d001215b4279800c806300cc3ff803100190026421800b1066002441c82850a6620ea004c83700661ffc004800b1066001c04e812313b9003601987ff0156001a005c0330ffe0004001883713d6002c066800300020464006855f000e002c41b80b71096022c01987ff008e211c1de884d027a213c0bf83f505360b4402e82bf1085011e0068543000e002c05b884b06a62ac4188400d89e60032005c0330ffe20fc042851d0016211c1de884f109a20fc01987ff000e027441b812f02fe102c0d482d505ae00465c48842801720fc005883b043600342798543130a2ac40e98011061d003601987ff000e027400080030232046c4e0400b8002000c08c883f000e022c01987ff0006002c42383b907820ef442681bf109e076c2ca843b10a621441b1821f179e12542b5848b09c2210c4fd813c8017046c003809d00661ffc4fb811b107e001c04e80330ffe150c42081df061620e442489bf017a10ec188836110a608044b64007808e0a0c003884700ae0034005837300b2213a005c06b1086003402b8007108e014401987ff0006002c4198187109e251403e88528017002c4258057000e211c02380330ffe0ef4426884f081202142ab805a80d700340038081108d0036054883d00ae001c4238051008e003441d821b00661ffc14180430006028c4ca806b10920db404d823910a60c6c006883b15fe0842054c057008e003441d821b00661ffc141804300d22654051c0330ffe0214023400b80ae001c4238051008e003441d821b00661ffc141804300060d9c005809b047220f403480a3132a13dc51083211089028e0058007108e01441b38003013608fc4218081830a06244d5400b90a6015c0038847008e003441d821b00661ffc1418081108621442b1800b077a06244274081800e211c1b3805700661ffc001807d8146214202bc007108e0144023800d107600cc3ff828300060d3c03e856314ca210c52e883d0102212c054885306422114018805709e621444c2844309e10206040884f001a20ec03e85631086001c423805106ae251442940a98102213c006883b00fa158c4218007108e01444a24081801a20ec03e85631086001c423805100060d541b1835b1096214c424823f131501f6000800302320204003884700661ffc023828302360ef4426884f06aa0d8c425885313660214421851d016620da003c07d0102001a03ec0330ffe011c141800d1076086c03e4007816a01340548359000e2122054c047001a20ec10d82830225001e054884b0006262c023800d1076086c01987ff0506136c42988510472111c41e84f10a5a26142a684f3061e001c50f40b5808e003441d821b050602d4429836103a102d6023800d1076)))) (q (q (q (ReplayFast.packedGroup 6 0xafc318435392520c3c23582ec81f30c1401e83b28003037407c8105004e0c0c00040f9875a02ec07c435188ce0d221a7c71d079e1c2a016c8ad11f2207447f88bf110e0f6c016434d865e0cc418b830686931aec39f42478636091c25c8347822e22ac1e243418f760f3c3f1426596621c3206bc26501ad0bb65c982ec867f2564191421d8202087413d833b860a0c0c1104323899a0c6c1c5808314850b4e19181cb03920b4a03cc063052e01e219bc05901050cd625c826114210c8e13c828101fa0882169c013044209ea123c4cd0636278a08ac25f048d02fe03184cd07160c6c08a80bf16ee10a4169432186f21832035cab7057e01aa18fc40108310c7614b825d128e2e9c0e481cb01ce092c15d4313801e11a418743118c6611a431a430f97561ea41ea8640861b0b8420c812f083d0be604580990709068643988b502c223620ccc6050332068432542ed8c920f3c31e42e98606089216fc01500e5028e1c980a285af1a8c371806d0f310b4608182d085a70c0c01342d181de009a167c3fb06760f9207ac06301ea2d52164c0ed004d0b1639688970c350b0612189b0857b0a445d3825d0f2e07240e58425057701645a14249872a092215ac0c7020d0a9617f837b0be50a7e14d81aa852b06644784293884a2f02147c25d16d90a161618b78850711fc22d41378586256c1f68a01027e2bca06ac16f01aa04da13ec48d091e026a066c9330199099e1f0841a84b302c420f423382022e9a055c2330155091e02d827e8407093c12340018002080a0c3c001030d07fe00081fe835f00040d740f9800203e2023c001008d0166000805884970004578424980022d6a021c001008501160008044848f00044e9423d8002145211dc00116a108d6000860e845b000443c422b80022042113c001058908960008964844300045cd421980022e0210bc001169506ae0008a58834f00044dc414380022512097c0011415048600089d88137000404d410b800224b2013c001004d0376000892681230c0451b8aee811f0f4c26b408786660d22028c4930691013e5508a9c809b0c04219404b8002061c0a18026803f0004228401d81ce006e0008b868027000407e8b9c80030144000829d09be000611a8001003e004c1834001942a014400d82910002042c20c83ed0026021c039817507521184048801d009624ac254859a809717a411d85e4803b2b0c115401b809e012c009801d025e004c0438073000204040ba40018242000400d858a8003048402880010522006c26181ab114a0fb42c6821909cd006e028800105220882000c2170026006c0908105010e01c4026858b0b2616e406e800100da172a026c04d0242089c02681210af2085c009801b020a021c038857d000201b42c0404d8026006c09081051486004c00d8121020a0134025857d011e069a10bc0130036048408285a10af6069c1e98a430b2d06ae090858908d616120d3c04d0096201a097c1cd03ed0486028804d00961772049c29305c102462da85bb157a16ba03bc1ab00ee069a047c12d03160482034c10107610146047804f00a21174049809100d1023e09785f100a2012c196832f06f208b42fc8091044a161c10b808f009a0b4415f88a11056048c467422d844a161c11685d307a613642fa422d85fe1794116882f0be908b6027804b14da11ac0e18ab5093d04be10b812f0bde2b7c2f4412f825e024421d8093092208b4028804f02a508b610b846511e217fa097c0910876024c2488051009e01340258247045a08f4449812f1026111c40642478122023c168843b0126124411282170b1216342328481057e246a116c125024608b2090c04d009604b44058121100508f6028804f009a22544518447115108ee2f78adb157908e615c8baf124908d6028804b065908b6027804b105a206a115c5fd0bda16642fa42258456089414f822d0baa17442ec846b046908b61128297053e0134025813501b208e4549822c84730364028804b065a0ea411c8b3d0b6908e654685b908d616b211aca930bb108b654685b884570e745c8422983860032113c4610b06161a112c221044a085c45285e30b190896026804b0275088e1e6889c844301340258008843b040410dc3b1097209ea10cc2b7009e01344e142178b8e170c028804d114a2b3c1f68ae1157a16fa100c209056500ee01f803a82730a6c4b1410f81f60a4c087804b009a04e2087c10f09720a4c10b80bf0c1e0c0c100421784be043a109c493093223da108c7cb07de1f6a106c8c910d605844584203924e0ec2100c9270c01061e1cd818683ff27841ca8b0c830f0e64013415391ba234c22488b881af054c1cd80d6830b061c0c2867683d312c41f341d38dd21bb453886e683a300a430380e30c39071e48f849511e506fe3fd87fd08ca1fd20d9c7c107a21fa20d8c6e70dd2119437041af89720e3c1c88b81146106b62628b4683530f441d141418282269a0cfc49505b1062e0928800831319c4322868d01ba1c4a0c3c673030b0ae416186808307060c5d880df01ba1c420c1c6430c12038c30f418184ae2a520bec885023e22420bdc17b1176125446b417b8932124c45e417791f623bc24b890282db1f941e887bc8217042c55f41678c9a18d40d0860682b31f9450c86a882ab1ed459486a28293265c3aa414587f2) (ReplayFast.packedGroup 6 0x2ec00481cb0086003c01e839711020e5c16580a900e20fb44ad890100fb0e440df4071878a0c9420b40098086002400280bb04f2032402f828102ce0e5c2f083ed12b621da004c0bb0192017c14081670011003e265800e805b0c4c269400f822a072c05d8043005a09745d381a10126041c04a809702a222ac4b5815305620adc03e81910922003c03881a703e2037c1898aca81bf29c41064071878a0c940e389290cbd003e1e2832500e2037c1e9800f07aa0c3c53887ac80e3243c0e380710f0e056447887fc80fb00b412e83d1022901c6038846b078101c64638869115e05840d1402d808600b40ed807100fa031c32d84650cbd031e2358380805b045402182cb0176072c01681e100e200f4063890104460c4c06fc3bb036629c40b640c791120ecc1e981851112040c1d980df07ad01c608a81cb017600f41cb402d80860b2c08a802d0322034c0638103015100f60d7803c805b045402182cb0396072418d819504f620141308b3516c627b408c8221091a0224038838502be0cac178802c841b2a4c0f441f1801e196a0edc00503e1057e0af8184822b02ec13c81150772076c06441f1859607c20edc05f096e010c0fd81f7045e076c18d8aeb00060caa02ac20d080a252404c8054841b0254044805483e30d8445f410382920d4444440bb8206072c0e481f104f60b4406e80ba83e309d419d821a820709e41408103035d074e1178250834309745d382b50b39034e0698118832302540a980ce82cf010c01e89f104ea054c0fd408d811a09440674153812a0224128412182ae1672049cb63136a0ac203ec2cb000a23440cd816714e20664319405584a207c2021c043052201541728093049a018c09d819106fe042c0334059879e1ed202ac30d00860484186804304ba007418a834708560dfc1488ba7004a016425d82bd00fe06844a381c3004621ec087815705660ac40fe8237056e170403a81d30046055c18a85c100c60b540678b8d16ee0904022837905fe046c09d83bf041a0d041c8815300aa102c03e420d866e1e4c1b3836504190cde24f843906b501f63ee87ad00fa1e420eec78f079e1e2a0d0c30d00860684090c25d003a0c541a38025057a01fc1bf80250046018c14881f90242012a0d0c30d04ba010c43d801d00460c541a3815705620adc15981fd057a17041488947038606840e9c1d3035a077419b41a180860c3443d837f00ea097400e8023062a0d1c0ab8291004a0af403f85c100c62d3c3c9836703f22e345bb812106f20bfc0d0836507230e6c234846b0fdd0d962f9836508d211ac36e436586da0fbc36743378f422c9c356412186fe09340908066861b0c34021829105ca0dfc00d8a7300ce2a141b2836b07b10c363cb804306fe006c031829107ca12cc25c831507860e4417042a992be1d7c35582a90fa9048e091838080870a44172804305220c32021c291008609ec19b81cb035d015643a883111b6015445b43d9885611f21e8c1c903960f8a1e3c31705ea2d621ddc65b0f720f443f041e98366198a0b6c16d0cbd06b63fb87d30ffa06b43f241dd94e21e7459386a683530c043de404380860a4417241a7861e197a0cac27507c5048e23584690ca21ebc4d787c680870cdc02181a701d6093c0f58315065e0e1404b8369172d032e03e879e818f209c4658123113d010e1fa833707e6086406380cb0522034c0e481cb07b20774127824d03d6070c265831b0632026c1fd81e9077606542018009008610841e38223062606a41fb8654878f243c21a82ed0ca907a619b83f30432031c126824f07ea0c6404d83fb14e60c6c49d82910196034c1e3894303d2229a1fdc2c714490fde232846b0d4e1fec3e881410eb10fc61f887f487eb0cdc1f982910392072c1ec81eb171d06a635487bd0fa6197c0d487e487e70cdc0f581cb0046041c181831506590cde148833700be0fca19bc291066e07ea1f5c36b15090cde148824d066e0faa1f9c1af04f10fc635087cb02821d4a1f5c27903ee097c0ed43e5852207ea125c4cd0496118a0becb6302e104a60be8129024621f21f1c42507c32bec1248026823f047c40943d984420f621edc3db0886111c48343db91c6110447540c981920a020e3c1c7124223d424b891c87b30b4413d403d84f209ec01e893e872f0c6c2668335079209e413d839717310ee61dc828087af2a9426843cd83862a8a1d2c4a707490746166862e805307440148640879712cc19a41af89660cd418a822080d306bc03443c186c2231a0d1c67d03461a5a1b0c3c1163e29543ba401d84ba0072173c36105cd0f0633c860303461a4a1dcc03f01910ede3b68b20876b072c53b43b38e920afc39c43af85a20864140433786361334214833680370a5c110801a875703741d64213863613341c580831495071e10981c6875328340ba43a38832107c20083ff0706042c113824d05c50e7614b8a44866f0cd4148879704f6072c19b4067852e018c51e8957171a019c00dc2350042006a1cdc7f308ce1fe21c8c1950a8d0e3e3bd84670f010e065de8652803b0a5c00e8ba686ff072c53c437d948e18721b3c36708d21a721bac70b15121c721b6c7d908ce1f7a1b3c6a508ce1a7a1aec29b017d0d6e3ca869f0be61b7a1acc6650d7a1bac59286d686af03641d940c5827a031409d43558cae)) (q (ReplayFast.packedGroup 6 0x2dcc3c44023800a010c12e8297004607bc019c07901120ac415a803f0661008e021800505320a5c00180d9005a01ac045825d00b601fc13b81f500be018415a859d0562025c011838500621e4c180803302da0232019c46502f606643c1402d898600b426a40318062032c3fb4031806200cc18083a5153900c63c1804d0ec5006e0cd858e802700c404d4003800610940028297099a0c6c19a845f03be09fa004c42516ad000e004800504e609dc21280490006079c00983250969004e07580fd0202006c5be400381d603f4080834d0006075c009832d060e015c17a4013862e004a001c04303ea000c05b83170156004a024c00901fa00141398277084a01d415d4009800a09cc2128bc1000a012402f8008809300140248094815710940eb81c1040a2daa04cc30305a101d62128074812b2a5c01f8005001309cc2128297001102361d3808b8d161dac14a864281132e244c04079816e26045af825080d71b84035877d057e1fd203ac1d7010101ae3f88a690ef9000e00181f480af10940eb834b08a608ac23e40038006117202ac129023e2022024c2730525006e1248306801f005c024400980b60aea002c005128e0024119800f0086015412e81c900fe2e9c2d8809301b20b4c5b68315078a015c455859d02d6006a02ec1070cc60afc31b401b91560fb426f801b00c207ac04d8207055e0adc02e81070192048c107405d80ba256c03e405d921e232c092889e8037006c10382af046207e200dc10b065d001626f800905a6010c004805d04f6040413c81cb0b620b2c02a8395085612ec25e8315000a006c0be83c507da240400284e700f900164448103076602d4002404b87f2012a00dc0af00e600d400d405d80120b4c00c84b30972003c035805d172a01d202ec27504c205d40b780730112056a02ac00900aa01741e8827880bb13340078009097201ac02e807580120b4c00c81ae80d7285c1fc82d305ee0f0a02ec0f301a900be0a78399067a0fa2007c00f174e097400485b101260b4c021828f005e019c57b8039862a0f12017c00f04ba0024169842b072a12ec25e805d0466251c01c81c9005e01fc5d385b10126088c18a802d078a0eec0b681e907da2aea033c099163901761ca8b0080730024007825d008600e4011805584ba0b4c2158947039607241f0403988e60aba011c9f9047e2c72007c00905a60c54007401b8116033a007c4df0032006c011842b001e0f641a58025041602540218009011601cc5d6824b07320bf417f82f917520b2c10e81f300ce070c508805d097a1cec016817702d9003e1788339001e0ca200dc00905a60c54265800900f2006a00ec32f07d607ea00dc043001228ac00d847f003a017c01a803905fe0c9c02a81c303c225e418382f300ba1cec508810900d5017602182cb0212017448a89171232277c437405d8206017202ac009050209e407584b90966284201cc039065100760218009065a0cbc00e84ef000601540fd845305a60bd413a817480d712f401684e503d1017621c814880730dac007401d81560234248401b8012006c16982f116ed006e00482d307960bec13c84cd06e2124404a833d01a626841e2400f870a01841964009801e002400e83150012006c00783b50071015622e800303f100e6031801d0046009412e80430072048450b822b0659006e0078009003a009412e801b00fe010c02a82f900c607e405b825080ab003c004801d00c62e3201cc315068d006e004831d001f137c00483b5001e006c012805c801f010c1658009076a01d4007814900720fc4549879300fa0d9c433806d0dbe29c436e400f807200241da800f09be01ac0e181c900aa017602e801a80ab01541fb879300fa02a4180843708461a943ab81410f9d02a651187bc80ab10e42f3805480d70024031803904f2097c024405595262bd201cc00900720ed40078063069a010c1c1805500d6109426683c7060e2a62035c27507390156031886d03a607da01cc4cb007101260fd80c303ed00e602a80a90012072c0e481c3008600e411a888900c6017407383f1035a0fdc21c859915e900e600480550396072411a80a900aa07240e5800900860b2c01c80bb00ba0124031811b062a0e5406f806b0eee2a4c3c9836708d2219c036835880d721bc4158b4f12260b5c01582e709d1012605480550392072c004806300860b2c01c80bb0386012403580e7862e0cb417980de80d72a4c235838f00fa01ac1b640df80c60d340ff8819165d0126437882b09422aa40898315055213cc489835f009102ee054800900c601540e581c90386010c0c282350d6e052405d83490206179a05dc317069a0cb41bc82ff0be610e421b846b094e07741d0878a80bb008c19e818700b90156054800904f212e414080f701ce02ec021806304f2097c25984b9050203dc06f830705de0f0c1e488190c1a015206fc06304f2097c25984b9050203dc0218a9900aa006c18a83c28177017419e801a81530024007c0fb0d8a09ec0e48261075e0c0c10d4009808602ec007800904ba251c0e581a11156054c4a38ba70396072412e809307c601fc03881f8807b1f243d88ae50d3d002626f8043017600240e580a9000a00f41cb80c901be041e32f885d0cb5037e26180df09a629a418840df8cc20e0416640c98c26185453886188153) (ReplayFast.packedGroup 6 0x1e636580e30ccd011603c8044807703fc01d83b080f303fc05e40718e66119439840498f420c043e0404585d208f2021c14d00f1010613e8008803b000c003c029000e106420f83690706279c0c7807107f2010a003ca9308ce11ac00e8929008a001c1c0401d952600a44ac829b00c6031409e80f1003e012418d8b571532010400e407f829601e6072816e80eb25fc170407184060b8a035c94b01722692034c383007d01861c58a1502c60c0c02bc0570459004e4f38013007e063c20c401393ce028c009810b04cd00fe4f3803f02b5015e104823a8093119c23580488053000c0078b230052015c235892b00e219b2014c02900672c8c007402980ae11ac37e8057005211ac0198b8b0e4228ec02283cf053602fc38740298986015c14f802900d5016e4ff810480af0f34007404b84c6015a007c00300c2003c5a2804b0e5a016c16640618096003c549806900b629fc3d884690f5e002403087b480b7130c5dd805b0e5901a626183670d46016e15f8a9b0011003e001800f00961bec5a28003001e012c33c876714fe1bea025c00300962a4c235870308d61a0c53f80790f15012e02d80031526130c0078069009601d203cc4c3009501d6235800f087619b437e80718b6e16cc39a88f1057e0b640cb819d12ce257c10f8363091101a623584c300d201c458487be80e311ac51d80710ed21a242eb89ad156e2a441458b1501b623c410f836315c501c618084ab073e2ba42178a5080d31bf4004873500c311fc02ec2bf12cd016e00184cf152611ac5dd8367098629fc054804b84aa2cf41c38bbf14a10116191830e8063108c022400f8006133c018804b1526003c39686a304aa2a3c32b829b017e01f2007ca93147612fc007804b0062000c02d829b00ba018c0fb81cf04aa2a3414680d91571017614d8003017e2eea02dc05d00b601841ea87a70c76184430182a5042501863248a910d25017630d83d50e39012e549803100960d74191404b88ce11ac001804997762cac3724045838a10d2019c0030e6900c6001800f099e017414d8031152600cc1a7804b00c611a40fd8a8d0eee03645ae8009068a0112019c03314760552019c00300662eea018c04900c211ac595803080c30184024c05d000601245dd846b0e1e1c0c180832100d10126001800f00ba0a6c0388a9f000601244368241160e127c24083790c1a0992038c72500bf1c4c048870680bb003c1a9805f001e000c02e807108d60dd2038c30f1251003e001800f0536107c20c836900c607dc0fd831f0ae5003e549800f0053290c19180d9151a2eea007c00f00522a4c2c88a8d0c361c2c5dd866b099a2b9438a831b07f22cb2014c029001f0a6c007803380c629140198a9880532a4c23584c300522a34035c46b06fa1c3a034c66d0e0617cc359406192e20b3458286cd01c619a202fc003059a0624582405d80060b34310808f0e25016e329869f15221ca2007c00300c62d54062800f0219015e216808080ab000c150404d819a293a024c0490e05012e02587d880270b3c009404b8d3e28e43d840498e42024438740238012123c20c84010045010e4f38227110600fe16f803d87522eb201cc209044900ce0628b3680631b2453f8664805b045c2ee40238216107a00dcab30fe900360d4879e800f0f543ef400588fe2792001c0030086001414c8007001a000c261801b000e010c0028299052e00b401f802300620afc4d486531456169c34f4031871e0b32016c043000a0a6414b8003000e29ac011c349098600b401186590eae1e0416d8a3b04b62552016c4c3007d008e553802c8037001414c80070006010c00d800d911229bc444806b007a13142728a710dd21e1c3ae89f50472110c2f3400784ba001c006806914620c0c18281c90449003600180050532006c006807d0ff61f043fa8423086a00c4114400d8086006c0028299052e0974011800300d600e401e8465098a197c3c388f1057e13940198443001a0a1c0f68125100d00ce02180050532001c147801b006601ac01c8003007a11943e9838901b22ce43c9403d8f061fdc5c186e68073010c002829900360a5c12e8023000600cc018800d03da0122018c043000a0a6400d806b0006036401840338d961ef45c1876a8037000c2618005053200fc02180050532000c14b82cd0036031c2358b650151006e00d802d08d22d941c0402d8dba1fac5c18778803702a43d78adf0ecd001e00d802d0086001414b825d0046001c0068a4d01ae0c0c10c4007800e0974002804304ee03bc00f8a150132020410481d5076d00b600d800500860a5c12e8023005a00340e581c9075500b612e80ef024222ac3b6820900720b4200dc043000a0a5c12e802300060a6400d800d038607b4016803d0066012c03e87fb0bce1fd2025c05d00d6012402584650d520a543c3404b8f060a54353404980aa017201fc07d09a500f600681cb0392010c002829704ba008c06b804a8067130c26980331256031c2358a470f6d00ce019803d070100ce2348651148e1eba016c02d00ba015403e806b006611943f08783164a1a9a019c78702b223c2011cb631425006e12e8003000a0a5c02182770126006c011805f056a167445580708047016c03f803303e9006e001825d000a0a5c02d807f01260a64021802300fa2a4c00d86ed0ffa))) (q (q (ReplayFast.packedGroup 6 0xbc054805f0086031e01b802680bf1f6c01080c7071a032c3a9814f007605bc017805e819702ec3ed404f8e5609540108b6704da013c3d940bb8fea131c16184070546269c05d84e7027e28ca064c003098e0afc3ed8b47057e0b540148ab707260fb41f387db0efa1cac09f80c90052053c098875281930fbc1ee8b46818f1ecc0018a030e5503163fa8211098e138c23f87f10902002403b40c380721fc2057c6a101b2038c52787b280cf000c39540338cae2d9c3da402989b200cc05787c9125602bc01480670ee2000c04a8716815f00cc549803308d6000c38a802901861dba014c029006600743e380af08d21f22014c03300ce28ec00e802900461f0c1e783d50f4603d432340af952600ce0018032812f07145294005800a0022014c02909b2025c3e980c3015d025e001809700522dbc38c40af815e025c0148b6f0ee5025e04b802909b2008204bc02909b2000c04b406d80da0252061c03900cd02be00185c1005200ce38c86d10f9500a6014800300661c5202ec029001e070c02e800314a21bea02ec05d0052003c0e1800314a21cb2045c0030e59017626184d3135a0afc05780290006030c15f84cf0fd6028c21282550116073c141805c8187000c58584c3099e028c26982bf15ba110c5a940c1839e26da02ac4cf02921dec0518751099e0b641208b53039e299c02a40bf92ce11fc23480af05b200243bc401f8fae007c36a40af892a259a055c465015501b6262842315d22c5454682bf05160b6c4d680c1090a120c08e806c80732b7c01c40a984c60802012c4cf004a1ddc23487d8804b133c1e78024814f1d4c0e286f4805700ac5174095962a2adc1b182bf04aa0b6416d8a5112a2029c0bf809480b30164052c7dd003e1b6a050c4cd15320c6c21484dc807300e4050409580722b22036c03915c5019e36987cd00061c6a029c14700a605bc53a81708043000c04a802114a10196382866f00da1ad202fc0ed042e0804013404f81b2293a01cc00300c900960548a92803f00a400f805f1256009401c8959126a197201cc33f00bd009600f87e708d625c4057401f803a009400f80390006009425f805f165604dc161809f168e1bda01ccb2b00061bba012c029003e017c16680031476009402783d512b20292012ca3b14ae2b1c2058939013d007e014805f003e0094022401f80be02fc07f80ed042e00e402b801f076e019c5b6823f114d02fe521805f817e11ac4b88003013e0b3402f40bf80062cac00340bd89a629445dd40bb8fb61f2c3fa82850ea502e652182ec816f0f7c0b18b1b075902d600180a2815f000c04f40a9815229245a040ab88d601da052c62b0c4e119431780a50c52000c2648623012a15fc05040a58c4e18b405281d10c590296235862a81430afc4d682db048a0282051c0070e65028612a8b15156e29444a8836302fe2b2204fc721013e1c7c04d86f915be1c9204dc09b0e460a7404d84df0e45027e04f86f90e4a1abc5c18720813f026c264872281371c742618a410e4101161c5804481330714121821504e2059416e404f8e96026c04780030de2013c3a78b6f0131026e0018b450de1013e3a6808f08d6013c3a1409996ce189204bc71915221a4204ac61b012a136430f40958c422a9c30e4053858e0b8a003c0530e522eec00484c3000e11fc37e8b130e69024e394809312b200a2049c323099e1cbc260806f09a502462c8826c8033009400c81cc80df2eec037408f89b2023c2e685cf0f56130c3d687a5003a1d9415f82d9059a139427382db043e0d8c053817f08d614aa047c0030e122cac3d2408d80061c2a03bc6e700061cc459587ec80e7067c4b3407183aa06f41db406f80e21caa029c2cd0e6900ae14d802b025e0b82015c05300560a6c031881480a700ac14d805300c601bc40f405380a600ac14d824f05d601cc03b8309011a07940f583db11c223a42ef8910811b20a4220882680ef093c14d805300e600ac08d815d05aa23f42a4854b0a3e25dc03b808d081e018c412408d904624340f281eb11ca2aac46f407382860b82037c29b06e6023a029c02b01220a6c03188208057024414d811b02ba0b5404989c109f2147c037807700562424207890a8057046c14d8093138213e428f82d502ba01bc03b81a502f213d427f84f30a8600ac185829b077a2414029815d14c6103c4388ba5116501be14d809111860234037807306ee080a039c29b119901be14d808d012601bc4608373040501be08d89c109e6150c14d82eb14b6232a015c0530536093c09980f10056028404f80a500e62182015c29b00a604cc04680910236057412789c109e613d42a184ff012a00ac037816b0406050c04b83731186026453188c48133217c1758a5b10c501be0b8829b00a604cc078824f00e500ae08d89c109f2147c14d815d05aa069409381791116046c4e084f90a3e057416a8127012a13d427f84f30a860a6c0298133011a0244127816b0406050c1b988990056216442a82eb14b6215a015c02b00de0d0c44d409791aa21940158a6111ad025614d82e0811b014c14d808c8127028405288c48123018c14d836f011f080c046c1930275022e2638288810b06e40424089836e000c0e64083863613340414081900e04b404080d10256202a040c12d0316200a010cbb50c2d005601080150399) (ReplayFast.packedGroup 6 0xd4008801b0062037404580430092166401d80b6809312a405140318006006c03b84230062028400684368063002c03b803500360044055803100ce01f412180ba808301dc04580410486166405581c5018d0106051800d141d00ee12180ab00f500de05e80a2801700dc00582ff1429002e0208035006e00ec001801b013e01f4051837b0046002c1918076806f000c01d80350092013401b809f00ba0e9c06c816f027e03144ae83ef0045013600180410093004400d8b2b0135010600d8097002100ee01d80f1015d00ee01d839508560a6c00d82e500a604e417082410406279c15b82ad05560ce41ec8b7b097611fc03b84bd008100ee4ac829b00ae0b1c18382e504060c645bb4037813e27f402e403580c2000c01a80110036009e5958027014500d60018023003600440e28a5304e20bfc1ab8048804f2e0c03340138006019a008c04d0036000c00c804f00c2004402a801307de0132009c0130022021400d805b06022b142de817300fe02a40b88037006a02c45c680268023006c009805b010a0c0400880c50182021c06540138026016419f80a500ed004e0628013007601b2052c05516920132036c0c5014a02a4164816e809f01b40274041808210ec055849d0083139402040a581860324065408b809e022c5ba80668087010c02a8b75013d018620c80030b820fb403082b7014a018415b85c100360fb401584a515a60132030c06105c502964ad802280cb0054032816880c306ac0f180610b820904001801b00ee00ac06980a515a601ba069c0c70036034c0268b750081034e00d803116c20162063c02316c2028a04ac02301c60072015c00300562b9c06c85c1015e0252040c0c7083100ae20c802b01b205bc0ba8b630b82008401a808081a3263c01240cf8136006a066c019014629a415f802280530f9c01440cb87d200a2064c33d0051031e1fc8028818b053c01440c3873200a2060c393005101c60dd8070817f183403b40bd86f601f205dc0ab00f6027a05cc03d0586009205bc07d038a0212056c26b0045001e00386988037001c00d40a7800e029a052c0070361019600380648043001c0104077800e01da024c007009102860038b8480f3001c03c409d800e29ea04dc00717710036003800c812b001c0c14011800e0042049c0071111024600385c4811b001c3a0408b800e1e1a044c0070f19021600386c280fb001c3824073800e1a12034c0070ccd019e00386fe80bf001c37a405d800e1c4202dc0070d95016600386e880ab001c36c404f800e1afa026c0070dd9010e00387e48083001c3fe403f800e1d8201ec0070f8100ce00386b8805f001c3ae4025800e1d1a011c0070e6d007e0038674803b001c3564019800e1ad200ac0070cdd003e3458007800e003c02e4013871a00a2003c013000e00740018015003e1bcc049808b003a000c16086b0802b003c003801d0e7a2b9c00e8003001e252c37d4013800e003c00e800300262d1437d4013800e0074001801501261ac41218012802b007400a80190046090c3714023803a1fca00cc01d059a294458a825500721a6c4a84015800e004e02782d8801f008c00781c314a2001c00e80230026000c00781c3002a2a4c014809b01261ac404587010cd602b424a809c802b001c0078b3b0006293c021805a8027000c0118007001e005400c801301f202240e6823b01520a7c16380b7009a055a011c0130746001c07a801d0006008c162801d151a036405c892880470074001809f014a095451d826d01b202e2009c0070026000c521814501c2106418f825907fe080c01e800f039a06d402d829b12c1004e00e8003000e004c00f86f301160a1409b8028803f2d140034013800e0e2c00e8003014a1f64585801f067e278400780850525001e00e80130d8e1ed40038767057e29a43d84007803a004c01180250e8a0a7c003841f083205140344007800e095c00e8003012100961d18023803a004c3da84bf0006008c1768063004a00b40508041049e0a6c0fd4023803a004c51d87b48027016400983a300b2004c003801d099e008c01984c309a601f4033860d048e076408540238046004c00e8003000e12fc12a803f00fe00bc0148389151a2a4c256805501b210843bd8a2d08d2044402f80c10519015615f84bf012a139421e8a92807f001c00e8b6706aa18c40398652802700fc166803f003a004c0a4800300aa007405f403f803a004c0a486e30efe29a43f940138046016400982e312d2279c0c68145007d004e0118059049e09340094059811a24a406c801d000e0bb402c806316aa04d443f8111051502be0318b548047008c031808d01b22d5402e408d951a001a011c007003a000c2c88a8c800f00740468007003a02ba003c003003a022c0038b0b00461c9a039c073059902be0458003147e027a02cc01d00b101a62008068803b00745888003099e028c59586eb00da2cac35e402f829e00bc05480c680cf133c03e8061884a26da02fc7270ef202543f74043801e070c261805d021e028405e402589aa0094269401b8036000c395804300422d9c12a8b170f65013e15b806080870314021829f0ef9010e03380c30fe9006e001872b151a02bc02180030e561fd40278753003601aa027c0430efa28d406440438006010c14f804e80871f6c05d8753029e)) (q (ReplayFast.packedGroup 4 0x24134801f161e029c019401f803a007c1608068801f004c00c800f00b6026400d40138026000c06640198016006201ac4e508fe1204153807703fa109423e801b06660c040288ac08033024c01a806b003100d600c802f011a00e401f40198032002c001805e8033000c03380a3057229a400c4031807a0a140474025803e29fc0124009801600240008255006201e45b4801a80632a34004402781222a3200bc271038a006a00ac08901c601ca006c09500790026001800d0146000400a80190046005c04f84c7004e2af4271807708fe0022013c40d019e17cc03e40178002005c040802b00ba033c581400d802e00340158064801b008c013809f006200d40068414806b0fb4060802301461024597807700de02ca018c0a3082601f2013c09f0002028c02e841107de25044fe8abd06f202fa00bc0cd00cd000626c8a1505fe006c000807700060042000c38b1486020c074833f008e038418d84cd08520002008c423086e10cc050400d806e027a005c0030022006c005800d002e011402084cd063600d41298026801b0034212803107c2075c4db4035884a117c22c81d908e60eda018c00b04a6000c008801b004f009c01181c50159003601881c3003601dc2118599086e0bfc50a800c8063002c0188071009500c6005800300ee) (ReplayFast.packedGroup 3 0x4d90002000c003801b0012017c011809b0022001403b40078012001c0058024800f095c006826d0016003c0158006801b002c1348013001a252a009c4070546004c05c8031134a03045db813f07da00a2009c01300162c3c03484c70586005c01a80148017002c00c801d00422dc4068401d801e095413780ae8033002c00d81c50066016c007818100420a6c031802d00e9004e00180a3001200bc12b801b014209aa007c019001e02d404e894b001200ba007c01304d20064013801f001e004c00c803714be007201bc0390025007e00780190026)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17020 : (runProg 6 (evenMask 217) (s17020,get4 s17020 0) p17020).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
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
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h27 h28 h30 h46 h54 h58 h61 h64 h69 h80 h84 h91 h94 h100 h107 h108 h116 h117 h118 h127
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u43 := (R u107 Z2189 107)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u126 (R u118 Z3197 118) 126)
  have u128 := (R u126 (R u118 Z3201 118) 126)
  have u122 := (R u126 (R u118 Z3204 118) 126)
  have u110 := (R u126 (R u118 Z3207 118) 126)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u120 := (R u126 (R u118 (R u117 Z2800 117) 118) 126)
  have u114 := (R u126 (R u118 (R u117 Z2803 117) 118) 126)
  have u102 := (R u126 (R u118 (R u117 Z2806 117) 118) 126)
  have u86 := (R u126 (R u118 (R u117 Z2807 117) 118) 126)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s17020 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z6731,(R u1 Z4 1),(R u1 Z4 1)⟩,(R Z1046 u53 53),(R u107 Z2434 107),(R Z4730 u127 127)⟩,⟨⟨(R u7 Z315 7),(R (R Z7072 u28 28) u80 80),(R u7 Z315 7),(R u7 Z315 7)⟩,(R (R Z1340 u94 94) u122 122),Z2830,(R Z4990 u127 127)⟩,⟨⟨Z485,(R (R Z7739 u28 28) u116 116),Z485,Z485⟩,Z1729,Z3382,(R (R Z5367 u102 102) u114 114)⟩,⟨(R u7 Z719 7),(R u100 Z2061 100),(R Z4006 u102 102),(R Z5644 u120 120)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z6842 u28 28),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1141 7),Z2507,(R Z4798 u127 127)⟩,⟨⟨(R u7 Z339 7),(R Z7261 u108 108),(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1443 u91 91),(R u57 Z2939 57),(R Z5045 u114 114)⟩,⟨⟨Z550,(R (R Z7851 u108 108) u116 116),Z550,Z550⟩,(R u100 Z1845 100),Z3488,(R Z5400 u120 120)⟩,⟨Z774,(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z4246 u86 86),(R (R Z5752 u102 102) u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z6891 u28 28),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1182,Z2619,(R Z4865 u120 120)⟩,⟨⟨(R u1 Z396 1),(R (R Z7446 u28 28) u80 80),(R u1 Z396 1),(R u1 Z396 1)⟩,Z1563,(R u57 Z3020 57),(R (R Z5246 u86 86) u127 127)⟩,⟨Z609,Z1925,Z3613,Z5519⟩,⟨Z859,(R u107 Z2235 107),Z4451,(R Z5788 u127 127)⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),(R Z6941 u80 80),(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,(R u121 Z1271 121),(R Z2664 u116 116),(R (R Z4902 u120 120) u127 127)⟩,⟨⟨Z456,(R (R Z7529 u28 28) u116 116),Z456,Z456⟩,(R (R (R Z1655 u80 80) u94 94) u128 128),Z3231,(R (R Z5301 u86 86) u114 114)⟩,⟨Z654,(R u7 Z1996 7),Z3754,(R Z5586 u127 127)⟩,⟨(R u84 Z999 84),Z2334,Z4666,Z5845⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z6746 u116 116),(R u1 Z12 1),(R u1 Z12 1)⟩,(R u117 Z1067 117),Z2459,Z4749⟩,⟨⟨(R u71 Z320 71),Z7158,(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R (R u27 Z1363 27) u28 28) u155 155),(R Z2848 u53 53),(R Z5018 u120 120)⟩,⟨⟨Z489,(R Z7754 u28 28),Z489,Z489⟩,Z1765,Z3388,Z5375⟩,⟨(R u7 Z725 7),(R u57 Z2089 57),(R Z4038 u120 120),(R Z5652 u127 127)⟩⟩,⟨⟨⟨Z35,(R Z6847 u28 28),Z35,Z35⟩,(R u7 Z1148 7),(R u121 Z2548 121),Z4821⟩,⟨⟨(R u7 Z343 7),(R (R Z7288 u108 108) u116 116),(R u7 Z343 7),(R u7 Z343 7)⟩,(R (R (R Z1470 u30 30) u61 61) u157 157),(R u57 Z2946 57),(R Z5054 u120 120)⟩,⟨Z557,(R (R (R u100 Z1865 100) u108 108) u116 116),Z3503,(R (R Z5405 u114 114) u120 120)⟩,⟨Z783,Z2171,Z4283,(R Z5771 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z6895,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1205 u20 20),Z2632,(R Z4883 u114 114)⟩,⟨⟨(R u65 Z421 65),(R (R Z7450 u28 28) u80 80),(R u65 Z421 65),(R u65 Z421 65)⟩,(R Z1600 u91 91),(R u121 Z3046 121),(R (R Z5274 u86 86) u120 120)⟩,⟨Z629,(R (R (R Z1945 u46 46) u54 54) u166 166),Z3647,(R Z5550 u127 127)⟩,⟨(R u84 Z892 84),(R (R u107 Z2239 107) u108 108),(R (R Z4531 u102 102) u114 114),(R (R Z5825 u114 114) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z6997 u28 28) u108 108),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1288,Z2671,(R (R Z4936 u86 86) u127 127)⟩,⟨⟨Z470,(R (R Z7595 u28 28) u116 116),Z470,Z470⟩,(R u1 Z1666 1),(R (R (R Z3235 u61 61) u64 64) u191 191),(R (R Z5310 u86 86) u120 120)⟩,⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R u71 Z2012 71),Z3800,(R Z5614 u120 120)⟩,⟨(R u84 Z1007 84),(R (R Z2346 u110 110) u125 125),(R (R Z4682 u114 114) u120 120),(R Z5852 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z6760 u108 108),(R u1 Z17 1),(R u1 Z17 1)⟩,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R Z4778 u86 86) u114 114)⟩,⟨⟨(R u71 Z328 71),(R (R Z7200 u80 80) u116 116),(R u71 Z328 71),(R u71 Z328 71)⟩,(R u84 Z1431 84),(R (R Z2876 u120 120) u127 127),Z5034⟩,⟨⟨Z493,(R (R Z7768 u28 28) u116 116),Z493,Z493⟩,(R (R Z1790 u36 36) u43 43),Z3427,Z5380⟩,⟨(R u71 Z748 71),(R u121 Z2119 121),Z4082,(R (R Z5737 u102 102) u127 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z6881 u116 116),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u71 Z1163 71),Z2576,(R Z4832 u114 114)⟩,⟨⟨(R u71 Z364 71),(R Z7359 u28 28),(R u71 Z364 71),(R u71 Z364 71)⟩,(R (R Z1496 u94 94) u125 125),(R u121 Z2956 121),(R (R Z5202 u86 86) u114 114)⟩,⟨Z580,(R (R (R u100 Z1870 100) u108 108) u116 116),Z3519,Z5410⟩,⟨(R u1 Z817 1),(R (R Z2187 u110 110) u122 122),Z4295,(R (R Z5776 u114 114) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z6899 u116 116),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R Z1232 u86 86) u120 120),Z2656,(R Z4889 u114 114)⟩,⟨⟨(R u65 Z428 65),(R (R Z7459 u80 80) u116 116),(R u65 Z428 65),(R u65 Z428 65)⟩,(R (R Z1604 u91 91) u127 127),(R (R (R Z3092 u58 58) u64 64) u188 188),(R Z5290 u86 86)⟩,⟨Z637,(R u7 Z1981 7),Z3670,(R (R Z5574 u114 114) u120 120)⟩,⟨(R u27 Z935 27),Z2255,(R Z4566 u114 114),Z5830⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u86 86),(R Z7018 u108 108),(R (R Z294 u69 69) u86 86),(R (R Z294 u69 69) u86 86)⟩,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R u118 (R u117 Z2746 117) 118),(R Z4951 u127 127)⟩,⟨⟨Z477,(R (R Z7695 u28 28) u116 116),Z477,Z477⟩,(R u65 Z1692 65),Z3328,Z5333⟩,⟨(R (R (R Z702 u80 80) u94 94) u110 110),(R u71 Z2019 71),Z3825,(R Z5629 u120 120)⟩,⟨(R u84 Z1017 84),Z2411,(R Z4698 u120 120),(R (R Z5860 u114 114) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z6791 u80 80) u116 116),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u7 Z1132 7),(R (R (R (R Z2503 u80 80) u108 108) u110 110) u128 128),(R (R Z4783 u86 86) u127 127)⟩,⟨⟨(R u71 Z332 71),(R Z7251 u28 28),(R u71 Z332 71),(R u71 Z332 71)⟩,(R u84 Z1435 84),Z2897,Z5040⟩,⟨⟨(R Z540 u91 91),(R (R Z7792 u108 108) u116 116),(R Z540 u91 91),(R Z540 u91 91)⟩,(R u107 (R u100 Z1796 100) 107),Z3446,Z5395⟩,⟨Z770,(R u121 Z2126 121),(R Z4227 u86 86),(R (R (R Z5742 u102 102) u114 114) u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6887,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u71 Z1171 71),(R (R (R Z2586 u54 54) u58 58) u178 178),(R Z4837 u127 127)⟩,⟨⟨(R Z386 u80 80),(R (R Z7421 u80 80) u116 116),(R Z386 u80 80),(R Z386 u80 80)⟩,(R u27 Z1554 27),(R u121 Z2963 121),(R Z5233 u86 86)⟩,⟨(R Z596 u108 108),(R u117 Z1909 117),Z3547,Z5511⟩,⟨(R u65 Z845 65),(R u107 Z2230 107),Z4306,Z5781⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z6916,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,(R u57 Z1245 57),(R Z2660 u116 116),(R Z4895 u120 120)⟩,⟨⟨Z440,(R (R Z7483 u80 80) u108 108),Z440,Z440⟩,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z3118 u108 108) u116 116) u122 122) u128 128),(R Z5296 u86 86)⟩,⟨(R Z650 u69 69),(R u7 Z1990 7),Z3694,Z5579⟩,⟨(R u84 Z950 84),Z2295,Z4582,(R (R Z5840 u114 114) u120 120)⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z7043 u28 28),(R u7 Z305 7),(R u7 Z305 7)⟩,(R (R Z1336 u94 94) u122 122),(R u117 Z2761 117),(R Z4985 u114 114)⟩,⟨⟨Z481,(R Z7735 u28 28),Z481,Z481⟩,(R u65 Z1703 65),Z3355,Z5345⟩,⟨(R u7 Z707 7),Z2030,Z3974,(R Z5638 u114 114)⟩,⟨(R (R u84 Z1021 84) u116 116),(R u107 Z2428 107),(R Z4706 u127 127),(R (R Z5867 u120 120) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z6733 u80 80),(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1049 u53 53),(R u107 Z2440 107),(R Z4745 u114 114)⟩,⟨⟨(R u7 Z316 7),(R (R Z7078 u80 80) u108 108),(R u7 Z316 7),(R u7 Z316 7)⟩,(R u27 Z1352 27),Z2842,(R (R Z5009 u102 102) u120 120)⟩,⟨⟨Z486,(R Z7740 u28 28),Z486,Z486⟩,(R u100 Z1740 100),Z3384,(R (R Z5370 u102 102) u120 120)⟩,⟨(R u7 Z720 7),(R u100 Z2074 100),Z4010,Z5645⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z6843 u28 28),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1143 7),(R u57 Z2509 57),Z4813⟩,⟨⟨(R u7 Z340 7),(R Z7274 u108 108),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1447,(R u57 Z2940 57),(R (R Z5046 u114 114) u127 127)⟩,⟨Z551,(R u100 Z1848 100),Z3498,Z5401⟩,⟨Z777,(R (R (R Z2159 u46 46) u58 58) u170 170),Z4262,(R Z5762 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z6892,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1197,Z2620,Z4866⟩,⟨⟨(R u1 Z398 1),(R (R Z7447 u28 28) u80 80),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u27 Z1566 27),(R u57 (R u27 Z3022 27) 57),(R (R Z5266 u86 86) u102 102)⟩,⟨Z621,Z1928,Z3642,(R Z5535 u102 102)⟩,⟨Z864,(R (R u107 Z2236 107) u108 108),(R Z4458 u120 120),(R Z5817 u114 114)⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),(R (R Z6944 u80 80) u116 116),(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,(R u121 Z1279 121),Z2665,(R Z4903 u127 127)⟩,⟨⟨Z459,(R Z7590 u28 28),Z459,Z459⟩,(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z3232 u61 61) u64 64) u191 191),(R (R (R Z5302 u86 86) u114 114) u127 127)⟩,⟨Z657,(R u7 Z1997 7),Z3756,(R Z5606 u102 102)⟩,⟨(R u84 Z1001 84),Z2336,(R Z4670 u127 127),(R Z5846 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z6749 u80 80),(R u1 Z13 1),(R u1 Z13 1)⟩,(R (R Z1070 u69 69) u86 86),Z2461,(R Z4750 u127 127)⟩,⟨⟨(R u71 Z321 71),(R Z7178 u28 28),(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R (R u27 Z1364 27) u28 28) u155 155),Z2850,Z5019⟩,⟨⟨Z490,(R (R Z7755 u28 28) u108 108),Z490,Z490⟩,(R (R Z1787 u36 36) u43 43),Z3390,(R Z5376 u114 114)⟩,⟨(R u71 Z742 71),(R u121 (R u107 Z2112 107) 121),Z4042,(R (R Z5714 u102 102) u120 120)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z6852 u108 108),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u7 Z1149 7),(R u121 (R u117 Z2550 117) 121),(R Z4823 u120 120)⟩,⟨⟨(R u7 Z344 7),(R (R Z7297 u28 28) u80 80),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1485,(R u57 Z2947 57),(R (R Z5055 u120 120) u127 127)⟩,⟨Z559,(R (R u100 Z1867 100) u116 116),Z3505,(R Z5406 u114 114)⟩,⟨Z784,(R (R (R Z2183 u108 108) u110 110) u122 122),Z4287,Z5772⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z6896,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1207 u20 20),Z2651,Z4884⟩,⟨⟨(R u65 Z422 65),(R (R (R Z7451 u28 28) u80 80) u116 116),(R u65 Z422 65),(R u65 Z422 65)⟩,(R (R Z1601 u91 91) u127 127),(R u121 (R u107 Z3047 107) 121),(R Z5275 u86 86)⟩,⟨Z631,(R (R (R Z1948 u46 46) u54 54) u166 166),Z3649,(R Z5566 u114 114)⟩,⟨(R u84 Z904 84),(R (R u107 Z2240 107) u108 108),(R Z4546 u102 102),(R Z5826 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z6998 u28 28),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2677,(R Z4946 u114 114)⟩,⟨⟨Z472,(R Z7596 u28 28),Z472,Z472⟩,(R u1 Z1672 1),Z3318,(R (R (R Z5311 u86 86) u120 120) u127 127)⟩,⟨Z683,(R u71 Z2013 71),Z3818,Z5615⟩,⟨(R u84 Z1008 84),(R Z2347 u125 125),(R (R Z4683 u114 114) u120 120),(R (R Z5854 u114 114) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z6762 u116 116),(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z2478 u46 46) u64 64) u176 176),(R Z4779 u86 86)⟩,⟨⟨(R u71 Z329 71),Z7220,(R u71 Z329 71),(R u71 Z329 71)⟩,Z1432,Z2884,(R Z5036 u114 114)⟩,⟨⟨(R Z515 u43 43),(R Z7778 u108 108),(R Z515 u43 43),(R Z515 u43 43)⟩,(R Z1791 u43 43),Z3430,(R Z5381 u127 127)⟩,⟨(R u71 Z749 71),(R u121 (R u107 Z2121 107) 121),Z4114,(R (R Z5738 u102 102) u114 114)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6884,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u71 Z1165 71),(R (R (R Z2581 u54 54) u58 58) u178 178),Z4833⟩,⟨⟨(R u71 Z366 71),(R Z7379 u108 108),(R u71 Z366 71),(R u71 Z366 71)⟩,(R (R Z1498 u94 94) u125 125),(R u121 Z2957 121),(R (R Z5205 u86 86) u120 120)⟩,⟨(R Z593 u80 80),Z1871,Z3521,(R Z5415 u120 120)⟩,⟨(R u1 Z823 1),(R (R (R Z2188 u108 108) u110 110) u122 122),(R Z4301 u120 120),(R Z5777 u114 114)⟩⟩,⟨⟨⟨Z141,Z6900,Z141,Z141⟩,Z1235,Z2657,(R (R Z4891 u114 114) u120 120)⟩,⟨⟨(R u65 Z430 65),(R (R Z7472 u80 80) u116 116),(R u65 Z430 65),(R u65 Z430 65)⟩,(R (R Z1605 u91 91) u127 127),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R Z5291 u86 86) u127 127)⟩,⟨Z644,(R u7 Z1984 7),Z3689,(R Z5575 u114 114)⟩,⟨(R Z940 u20 20),Z2258,Z4570,(R Z5835 u120 120)⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u86 86) u102 102),(R Z7031 u108 108),(R (R (R Z296 u69 69) u86 86) u102 102),(R (R (R Z296 u69 69) u86 86) u102 102)⟩,Z1317,(R u118 (R u117 Z2749 117) 118),Z4966⟩,⟨⟨Z478,(R Z7723 u108 108),Z478,Z478⟩,(R u65 Z1694 65),Z3351,(R Z5334 u114 114)⟩,⟨(R (R Z703 u94 94) u110 110),(R u71 Z2021 71),Z3854,Z5630⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z2423 u43 43),(R Z4699 u120 120),(R (R (R Z5861 u114 114) u120 120) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z6814 u108 108),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u7 Z1135 7),(R (R (R Z2504 u80 80) u110 110) u128 128),(R Z4793 u114 114)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z7252 u28 28),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u84 Z1437 84),(R (R (R Z2899 u54 54) u64 64) u184 184),(R Z5041 u127 127)⟩,⟨⟨Z546,(R Z7796 u116 116),Z546,Z546⟩,(R u107 (R u100 Z1799 100) 107),Z3449,(R Z5396 u127 127)⟩,⟨Z771,(R u121 Z2128 121),(R Z4234 u86 86),(R (R Z5744 u102 102) u120 120)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6888,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u71 Z1172 71),Z2613,(R (R Z4853 u102 102) u114 114)⟩,⟨⟨Z387,(R Z7439 u80 80),Z387,Z387⟩,Z1557,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z5234 u86 86) u127 127)⟩,⟨(R (R Z597 u80 80) u108 108),(R u117 Z1911 117),Z3548,Z5514⟩,⟨(R u65 Z849 65),(R u107 Z2232 107),(R Z4310 u127 127),(R Z5782 u127 127)⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z6922 u28 28),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,(R u57 (R u27 Z1248 27) 57),(R Z2661 u116 116),Z4896⟩,⟨⟨Z446,(R (R Z7486 u80 80) u116 116),Z446,Z446⟩,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R Z3120 u108 108) u122 122) u128 128),(R (R Z5297 u86 86) u127 127)⟩,⟨(R Z651 u69 69),(R u7 Z1992 7),Z3696,(R Z5580 u127 127)⟩,⟨(R Z969 u91 91),Z2310,(R Z4651 u114 114),(R Z5841 u114 114)⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z7049 u108 108),(R u7 Z306 7),(R u7 Z306 7)⟩,(R (R Z1337 u94 94) u122 122),(R u117 Z2764 117),Z4986⟩,⟨⟨Z482,(R Z7736 u28 28),Z482,Z482⟩,(R u65 Z1704 65),Z3357,(R Z5346 u114 114)⟩,⟨(R u7 Z710 7),Z2044,(R Z3982 u86 86),(R (R Z5640 u114 114) u120 120)⟩,⟨(R (R u84 Z1022 84) u116 116),Z2429,(R Z4707 u127 127),(R Z5868 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z6738 u28 28),(R u1 Z6 1),(R u1 Z6 1)⟩,(R u117 Z1062 117),(R Z2451 u127 127),Z4746⟩,⟨⟨(R u7 Z317 7),(R (R Z7080 u80 80) u116 116),(R u7 Z317 7),(R u7 Z317 7)⟩,(R u27 Z1358 27),Z2843,(R Z5010 u102 102)⟩,⟨⟨Z487,(R Z7749 u28 28),Z487,Z487⟩,(R u100 Z1753 100),Z3385,(R Z5371 u102 102)⟩,⟨(R u7 Z722 7),(R (R Z2080 u102 102) u120 120),(R Z4026 u114 114),(R Z5646 u127 127)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z6844 u28 28) u108 108),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1145 7),(R u121 (R u117 Z2544 117) 121),Z4819⟩,⟨⟨(R u7 Z341 7),(R Z7276 u116 116),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1461,(R u57 Z2941 57),(R Z5048 u120 120)⟩,⟨Z553,(R u100 Z1851 100),Z3500,(R Z5402 u127 127)⟩,⟨Z779,(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z4271 u102 102),(R Z5768 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z6893,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1202,Z2622,(R Z4867 u127 127)⟩,⟨⟨(R u65 Z415 65),(R (R Z7448 u28 28) u80 80),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1581,(R u57 Z3029 57),(R Z5270 u86 86)⟩,⟨Z625,Z1931,Z3644,(R Z5545 u114 114)⟩,⟨Z882,(R (R u107 Z2237 107) u108 108),Z4462,Z5818⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z6945 u80 80),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u121 Z1280 121),Z2667,(R (R Z4934 u86 86) u120 120)⟩,⟨⟨Z467,(R Z7592 u28 28),Z467,Z467⟩,(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z3233 u61 61) u64 64) u191 191),(R (R Z5304 u86 86) u120 120)⟩,⟨Z663,(R u71 Z2007 71),Z3757,Z5610⟩,⟨(R u84 Z1002 84),(R (R Z2342 u110 110) u125 125),(R Z4674 u114 114),(R Z5850 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z6751,(R u1 Z14 1),(R u1 Z14 1)⟩,Z1077,Z2463,(R Z4774 u86 86)⟩,⟨⟨(R u71 Z322 71),(R (R Z7192 u28 28) u80 80),(R u71 Z322 71),(R u71 Z322 71)⟩,(R (R (R u27 Z1365 27) u28 28) u155 155),(R u117 Z2863 117),(R Z5020 u127 127)⟩,⟨⟨Z491,(R Z7762 u28 28),Z491,Z491⟩,(R Z1788 u36 36),Z3422,Z5377⟩,⟨(R u71 Z745 71),(R u121 Z2115 121),(R Z4046 u127 127),(R Z5715 u102 102)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z6865 u108 108),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u71 Z1158 71),(R u121 (R u117 Z2551 117) 121),Z4824⟩,⟨⟨(R u71 Z361 71),(R Z7353 u28 28),(R u71 Z361 71),(R u71 Z361 71)⟩,Z1487,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z5056 u127 127)⟩,⟨Z561,(R (R (R u100 Z1868 100) u108 108) u116 116),Z3506,(R (R Z5407 u114 114) u127 127)⟩,⟨Z811,(R (R (R Z2185 u108 108) u110 110) u122 122),(R Z4290 u114 114),(R Z5773 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z6897 u108 108),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u84 Z1213 84),Z2652,(R Z4886 u120 120)⟩,⟨⟨(R u65 Z424 65),(R (R Z7452 u28 28) u80 80),(R u65 Z424 65),(R u65 Z424 65)⟩,(R (R Z1602 u91 91) u127 127),(R u121 (R u107 Z3058 107) 121),(R (R Z5276 u86 86) u127 127)⟩,⟨Z632,(R (R (R Z1950 u46 46) u54 54) u166 166),Z3651,(R Z5569 u120 120)⟩,⟨(R (R Z915 u86 86) u114 114),(R u107 Z2241 107),Z4561,(R (R Z5827 u114 114) u127 127)⟩⟩,⟨⟨⟨Z267,(R (R Z6999 u28 28) u116 116),Z267,Z267⟩,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R Z2689 u20 20) u36 36),(R Z4949 u120 120)⟩,⟨⟨Z473,(R (R Z7650 u28 28) u116 116),Z473,Z473⟩,(R u1 Z1677 1),Z3322,(R (R Z5312 u86 86) u127 127)⟩,⟨(R (R Z699 u80 80) u94 94),(R u71 Z2016 71),Z3823,(R Z5616 u127 127)⟩,⟨(R u84 Z1010 84),Z2401,(R Z4686 u114 114),(R Z5855 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z6783 u28 28) u80 80),(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R Z4781 u86 86) u120 120)⟩,⟨⟨(R u71 Z330 71),(R Z7223 u108 108),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1433,Z2885,Z5037⟩,⟨⟨(R u107 Z523 107),(R Z7783 u108 108),(R u107 Z523 107),(R u107 Z523 107)⟩,(R u107 (R u100 Z1793 100) 107),Z3443,(R Z5391 u114 114)⟩,⟨(R u71 Z751 71),(R u121 (R u107 Z2123 107) 121),(R (R Z4211 u86 86) u102 102),(R (R (R Z5740 u102 102) u114 114) u120 120)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6885,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u71 Z1167 71),(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z4835 u120 120)⟩,⟨⟨(R u71 Z367 71),(R Z7392 u108 108),(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1499 u125 125),(R u121 Z2961 121),(R Z5206 u86 86)⟩,⟨(R (R Z594 u80 80) u108 108),(R Z1894 u53 53),Z3545,(R (R Z5416 u120 120) u127 127)⟩,⟨(R u65 Z840 65),(R u107 Z2226 107),(R Z4302 u120 120),(R (R Z5778 u114 114) u127 127)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z6910,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u57 (R u27 Z1239 27) 57),Z2658,(R Z4892 u114 114)⟩,⟨⟨(R u65 Z431 65),(R Z7478 u80 80),(R u65 Z431 65),(R u65 Z431 65)⟩,Z1606,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R Z5293 u86 86)⟩,⟨(R Z646 u69 69),(R u7 Z1986 7),Z3690,(R (R Z5576 u114 114) u127 127)⟩,⟨(R u84 Z944 84),Z2261,(R Z4578 u120 120),(R (R Z5836 u120 120) u127 127)⟩⟩,⟨⟨⟨(R (R (R Z298 u69 69) u86 86) u102 102),(R Z7034 u116 116),(R (R (R Z298 u69 69) u86 86) u102 102),(R (R (R Z298 u69 69) u86 86) u102 102)⟩,Z1322,(R u117 Z2757 117),Z4977⟩,⟨⟨Z479,(R (R Z7728 u108 108) u116 116),Z479,Z479⟩,(R u65 Z1695 65),Z3352,Z5338⟩,⟨(R (R (R Z704 u80 80) u94 94) u110 110),(R u71 Z2022 71),Z3866,(R Z5632 u114 114)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z2426 u43 43),Z4702,(R (R Z5862 u114 114) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z6839 u28 28),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u7 Z1137 7),(R (R (R Z2505 u80 80) u108 108) u128 128),(R Z4796 u120 120)⟩,⟨⟨Z334,(R (R Z7253 u28 28) u108 108),Z334,Z334⟩,(R u84 Z1438 84),(R (R (R Z2900 u54 54) u64 64) u184 184),(R Z5042 u114 114)⟩,⟨⟨Z547,(R (R Z7844 u108 108) u116 116),Z547,Z547⟩,(R u107 Z1805 107),Z3471,(R Z5397 u114 114)⟩,⟨Z772,Z2136,(R Z4235 u86 86),(R Z5745 u102 102)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6889,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u71 Z1174 71),Z2614,(R Z4862 u114 114)⟩,⟨⟨(R u1 Z389 1),(R Z7443 u80 80),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u27 Z1558 27),Z3018,(R (R Z5244 u86 86) u120 120)⟩,⟨(R (R Z598 u80 80) u108 108),(R u117 Z1914 117),Z3550,(R Z5515 u114 114)⟩,⟨(R u65 Z851 65),(R u107 Z2233 107),Z4430,(R Z5786 u120 120)⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R (R Z6936 u28 28) u80 80),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,(R u121 Z1268 121),(R Z2662 u116 116),(R Z4897 u127 127)⟩,⟨⟨Z452,(R (R Z7488 u80 80) u116 116),Z452,Z452⟩,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R Z3121 u108 108) u116 116) u122 122),(R (R Z5298 u86 86) u114 114)⟩,⟨Z652,(R u7 Z1993 7),Z3732,(R Z5584 u120 120)⟩,⟨(R u84 Z997 84),(R (R (R Z2318 u46 46) u61 61) u173 173),Z4654,(R (R Z5842 u114 114) u127 127)⟩⟩,⟨⟨⟨(R u7 Z310 7),(R Z7051 u116 116),(R u7 Z310 7),(R u7 Z310 7)⟩,(R Z1338 u122 122),(R (R u117 Z2771 117) u125 125),(R Z4988 u120 120)⟩,⟨⟨Z483,(R (R Z7737 u28 28) u108 108),Z483,Z483⟩,Z1706,Z3359,(R Z5349 u120 120)⟩,⟨(R u7 Z713 7),(R Z2052 u36 36),Z3986,(R Z5641 u114 114)⟩,⟨Z1023,Z2431,(R Z4722 u120 120),(R (R Z5872 u120 120) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z6744 u108 108),(R u1 Z7 1),(R u1 Z7 1)⟩,(R u117 Z1064 117),Z2454,(R Z4748 u120 120)⟩,⟨⟨(R u71 Z319 71),(R Z7128 u28 28),(R u71 Z319 71),(R u71 Z319 71)⟩,(R (R (R u27 Z1362 27) u28 28) u155 155),(R Z2847 u53 53),(R Z5015 u114 114)⟩,⟨⟨Z488,(R Z7753 u28 28),Z488,Z488⟩,(R (R Z1763 u102 102) u114 114),Z3386,(R (R Z5372 u102 102) u127 127)⟩,⟨(R u7 Z723 7),Z2083,Z4030,(R Z5650 u120 120)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z6846 u28 28) u116 116),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u7 Z1146 7),(R u121 Z2547 121),(R Z4820 u114 114)⟩,⟨⟨(R u7 Z342 7),Z7277,(R u7 Z342 7),(R u7 Z342 7)⟩,(R (R (R Z1469 u30 30) u61 61) u157 157),(R u57 Z2945 57),Z5049⟩,⟨Z555,(R u100 Z1857 100),Z3501,(R Z5403 u114 114)⟩,⟨Z781,(R (R (R Z2162 u46 46) u58 58) u170 170),Z4274,Z5769⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z6894,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1203 u20 20),Z2623,(R Z4877 u114 114)⟩,⟨⟨(R u65 Z418 65),(R (R (R Z7449 u28 28) u80 80) u108 108),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1582,(R u57 (R u27 Z3031 27) 57),(R (R Z5271 u86 86) u114 114)⟩,⟨Z628,Z1937,Z3645,Z5549⟩,⟨(R Z888 u20 20),(R (R u107 Z2238 107) u108 108),(R Z4466 u127 127),(R Z5823 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z6992 u28 28),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R Z1282 u91 91),Z2668,(R Z4935 u86 86)⟩,⟨⟨Z469,(R (R Z7593 u28 28) u108 108),Z469,Z469⟩,(R u1 Z1663 1),(R (R (R Z3234 u61 61) u64 64) u191 191),(R Z5305 u86 86)⟩,⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R u71 Z2010 71),Z3799,(R Z5611 u114 114)⟩,⟨(R u84 Z1004 84),(R (R Z2344 u110 110) u125 125),(R Z4675 u114 114),(R (R Z5851 u120 120) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z6754 u28 28),(R u1 Z16 1),(R u1 Z16 1)⟩,Z1079,Z2472,(R Z4777 u86 86)⟩,⟨⟨(R u71 Z327 71),(R (R Z7198 u80 80) u108 108),(R u71 Z327 71),(R u71 Z327 71)⟩,(R (R (R u27 Z1366 27) u28 28) u155 155),(R u117 Z2864 117),Z5031⟩,⟨⟨Z492,(R (R (R Z7764 u28 28) u108 108) u116 116),Z492,Z492⟩,(R (R Z1789 u36 36) u43 43),Z3425,(R Z5379 u120 120)⟩,⟨(R u71 Z746 71),(R u121 Z2117 121),Z4058,(R (R Z5735 u102 102) u120 120)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z6880 u108 108),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u71 Z1161 71),Z2564,(R Z4825 u127 127)⟩,⟨⟨(R u71 Z363 71),(R (R Z7358 u28 28) u108 108),(R u71 Z363 71),(R u71 Z363 71)⟩,(R (R Z1495 u94 94) u125 125),(R u121 Z2955 121),(R Z5201 u86 86)⟩,⟨Z564,(R (R (R u100 Z1869 100) u108 108) u116 116),Z3517,(R Z5409 u120 120)⟩,⟨(R u1 Z814 1),(R (R Z2186 u108 108) u122 122),Z4294,(R Z5774 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z6898,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u84 Z1225 84),Z2655,(R Z4888 u127 127)⟩,⟨⟨(R u65 Z427 65),(R (R Z7457 u80 80) u108 108),(R u65 Z427 65),(R u65 Z427 65)⟩,(R Z1603 u127 127),Z3071,(R (R Z5289 u86 86) u120 120)⟩,⟨Z635,Z1977,Z3663,Z5570⟩,⟨Z917,Z2254,Z4563,(R Z5829 u120 120)⟩⟩,⟨⟨⟨Z269,(R Z7005 u108 108),Z269,Z269⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R Z2691 u20 20) u36 36),Z4950⟩,⟨⟨Z476,(R Z7688 u28 28),Z476,Z476⟩,(R u65 Z1689 65),Z3326,Z5327⟩,⟨(R (R (R Z701 u80 80) u94 94) u110 110),(R u71 Z2018 71),Z3824,(R Z5626 u114 114)⟩,⟨(R u84 Z1013 84),Z2404,(R (R Z4690 u114 114) u127 127),(R (R Z5856 u114 114) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z6789 u80 80) u108 108),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1129,(R (R (R Z2501 u108 108) u110 110) u128 128),(R Z4782 u86 86)⟩,⟨⟨(R u71 Z331 71),(R Z7248 u28 28),(R u71 Z331 71),(R u71 Z331 71)⟩,(R u84 Z1434 84),Z2888,(R Z5039 u120 120)⟩,⟨⟨(R u107 Z526 107),(R Z7787 u108 108),(R u107 Z526 107),(R u107 Z526 107)⟩,(R u100 Z1794 100),Z3445,(R Z5394 u120 120)⟩,⟨Z761,(R u121 (R u107 Z2125 107) 121),(R Z4214 u86 86),(R (R Z5741 u102 102) u114 114)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z6886 u80 80),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u71 Z1169 71),(R (R (R Z2585 u54 54) u58 58) u178 178),Z4836⟩,⟨⟨(R u71 Z370 71),(R Z7395 u116 116),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1553,(R u121 Z2962 121),(R Z5222 u86 86)⟩,⟨(R (R Z595 u80 80) u108 108),(R Z1897 u53 53),Z3546,(R Z5417 u127 127)⟩,⟨(R u65 Z843 65),(R u107 Z2228 107),(R Z4303 u120 120),(R Z5780 u120 120)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z6915 u116 116),(R Z163 u36 36),(R Z163 u36 36)⟩,(R u57 Z1242 57),Z2659,(R (R Z4893 u114 114) u127 127)⟩,⟨⟨Z436,(R Z7482 u80 80),Z436,Z436⟩,Z1614,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R Z5295 u86 86) u120 120)⟩,⟨(R Z647 u69 69),(R u7 Z1987 7),Z3691,(R Z5578 u120 120)⟩,⟨(R u84 Z947 84),(R (R Z2267 u36 36) u43 43),(R Z4579 u120 120),(R Z5838 u114 114)⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z7038 u80 80),(R u7 Z304 7),(R u7 Z304 7)⟩,Z1328,(R u117 Z2758 117),(R Z4978 u127 127)⟩,⟨⟨Z480,(R Z7729 u108 108),Z480,Z480⟩,(R u65 Z1698 65),Z3353,Z5344⟩,⟨Z705,(R u71 Z2023 71),Z3868,(R Z5637 u127 127)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z2427 u43 43),Z4703,(R Z5866 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z6841 u28 28),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u7 Z1139 7),(R (R (R (R Z2506 u80 80) u108 108) u110 110) u128 128),Z4797⟩,⟨⟨(R u7 Z335 7),(R (R Z7255 u28 28) u116 116),(R u7 Z335 7),(R u7 Z335 7)⟩,(R u84 Z1440 84),(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R Z5044 u114 114) u120 120)⟩,⟨⟨Z548,(R Z7845 u108 108),Z548,Z548⟩,(R u107 Z1808 107),Z3472,Z5398⟩,⟨Z773,Z2140,(R (R Z4243 u86 86) u120 120),(R (R Z5750 u102 102) u120 120)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6890,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u71 Z1175 71),Z2617,Z4863⟩,⟨⟨(R u1 Z392 1),(R (R Z7444 u28 28) u80 80),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u27 Z1560 27),(R u57 Z3019 57),(R Z5245 u86 86)⟩,⟨Z599,(R (R Z1919 u69 69) u102 102),Z3551,Z5516⟩,⟨(R u65 Z853 65),(R u107 Z2234 107),Z4450,(R (R Z5787 u120 120) u127 127)⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),(R Z6939 u80 80),(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,(R u121 Z1270 121),(R Z2663 u116 116),(R Z4901 u120 120)⟩,⟨⟨Z453,(R Z7526 u28 28),Z453,Z453⟩,Z1637,(R (R (R (R Z3123 u108 108) u116 116) u122 122) u128 128),(R (R (R Z5300 u86 86) u114 114) u120 120)⟩,⟨Z653,(R u7 Z1995 7),Z3750,(R (R Z5585 u120 120) u127 127)⟩,⟨(R u84 Z998 84),(R (R (R Z2319 u46 46) u61 61) u173 173),(R Z4662 u120 120),(R Z5844 u120 120)⟩⟩,⟨⟨⟨(R u7 Z314 7),(R Z7058 u28 28),(R u7 Z314 7),(R u7 Z314 7)⟩,(R (R Z1339 u94 94) u122 122),Z2825,Z4989⟩,⟨⟨Z484,(R Z7738 u28 28),Z484,Z484⟩,Z1712,Z3373,Z5350⟩,⟨(R u7 Z714 7),(R Z2055 u36 36),Z3995,(R (R Z5642 u114 114) u127 127)⟩,⟨Z1044,(R u107 Z2432 107),(R (R Z4726 u120 120) u127 127),Z6713⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17020 ok17020)
