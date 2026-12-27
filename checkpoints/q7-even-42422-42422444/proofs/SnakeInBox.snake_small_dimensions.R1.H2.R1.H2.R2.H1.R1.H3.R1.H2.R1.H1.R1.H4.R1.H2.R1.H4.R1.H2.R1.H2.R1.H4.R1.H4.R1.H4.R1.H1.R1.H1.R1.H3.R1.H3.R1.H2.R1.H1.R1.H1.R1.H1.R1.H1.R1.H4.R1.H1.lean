import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s23605 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 7896107267041817853976) (lf 155653) (lf 155653)) (node (lf 96768164659336) (lf 1035927976967716918) (lf 96768164659336) (lf 96768164659336)) (node (lf 5839151171) (lf 1130525563669954602) (lf 5839151171) (lf 5839151171)) (lf 3326231)) (node (node (lf 81000833945388945089052676) (lf 1008906378532012060) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16174686381) (lf 1008911876761583680) (lf 16174686381) (lf 16174686381)) (node (lf 15034212566) (lf 765686709349597192) (lf 15034212566) (lf 15034212566)) (lf 3391845)) (node (node (lf 118207768879251) (lf 126450951569436) (lf 118207768879251) (lf 118207768879251)) (node (lf 12886466734) (lf 1117019159478976588) (lf 12886466734) (lf 12886466734)) (node (lf 1630363545428901930) (lf 855766399552307222) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 123151744991243)) (node (node (lf 87046201075363972919820304) (lf 98962086920244) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 48933166964805) (lf 1130525561656688652) (lf 48933166964805) (lf 48933166964805)) (node (lf 16577650871) (lf 14899019870) (lf 16577650871) (lf 16577650871)) (lf 123151745499143))) (node (node (node (lf 1597587) (lf 8265105198911463276568) (lf 1597587) (lf 1597587)) (node (lf 26941055131661) (lf 123151745384506) (lf 26941055131661) (lf 26941055131661)) (node (lf 48934106488855) (lf 1130511271360757822) (lf 48934106488855) (lf 48934106488855)) (lf 3260715)) (node (node (lf 1187857) (lf 900825483422728220) (lf 1187857) (lf 1187857)) (node (lf 12282388643) (lf 963880277460566088) (lf 12282388643) (lf 12282388643)) (node (lf 7181459523) (lf 882780299661443080) (lf 7181459523) (lf 7181459523)) (lf 3457393)) (node (node (lf 48930482233365) (lf 1080958476085575724) (lf 48930482233365) (lf 48930482233365)) (node (lf 9445602264933595480224) (lf 1035953265466703962) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 132507192058063) (lf 122056528871456) (lf 132507192058063) (lf 132507192058063)) (lf 1116991672695062580)) (node (node (lf 11208532131) (lf 8486511179185817124916) (lf 11208532131) (lf 11208532131)) (node (lf 110514207752328) (lf 1130534358420930582) (lf 110514207752328) (lf 110514207752328)) (node (lf 2105581) (lf 122052770775128) (lf 2105581) (lf 2105581)) (lf 1080989263955099748))) (node (node (node (lf 11074117765) (lf 9150593950447406153752) (lf 11074117765) (lf 11074117765)) (node (lf 3288719399) (lf 1035951066443415610) (lf 3288719399) (lf 3288719399)) (node (lf 53332287348809) (lf 1130534361910591562) (lf 53332287348809) (lf 53332287348809)) (lf 3359035)) (node (node (lf 1450129) (lf 109958276907036) (lf 1450129) (lf 1450129)) (node (lf 1499191) (lf 1026930673317609544) (lf 1499191) (lf 1499191)) (node (lf 125909249589412) (lf 9395961868) (lf 125909249589412) (lf 125909249589412)) (lf 3416479)) (node (node (lf 50031738740763) (lf 1035922479141044268) (lf 50031738740763) (lf 50031738740763)) (node (lf 15235375299) (lf 1080989262411546724) (lf 15235375299) (lf 15235375299)) (node (lf 17248952497) (lf 7305766428382346068006) (lf 17248952497) (lf 17248952497)) (lf 9060433978)) (node (node (lf 99517413499043) (lf 864791190053584950) (lf 99517413499043) (lf 99517413499043)) (node (lf 1695823) (lf 1130507970812559392) (lf 1695823) (lf 1695823)) (lf 3187075) (lf 1035911484024258584))) (node (node (node (lf 9740205138888510980100) (lf 98959939239964) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12819226791) (lf 963875879145537600) (lf 12819226791) (lf 12819226791)) (node (lf 12765570287405265141786) (lf 738665108095582216) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3260743)) (node (node (lf 29138736029701) (lf 1080981565829988380) (lf 29138736029701) (lf 29138736029701)) (node (lf 1414164371814629418) (lf 123151745499212) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1108016365720617126) (lf 10066542614) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 963853892201398296)) (node (node (lf 6375612447) (lf 864790089602433076) (lf 6375612447) (lf 6375612447)) (node (lf 98531217785703672605851654) (lf 1130514566271811592) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1126035161941164210) (lf 855780692129726512) (lf 1126035161941164210) (lf 1126035161941164210)) (lf 1035937874518523976)) (node (node (lf 10847144912193109417990) (lf 1080963973643862070) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 16040845519) (lf 1130500274633703462) (lf 16040845519) (lf 16040845519)) (lf 3293449) (lf 819738700165857304)))) (node (node (node (node (lf 286739) (lf 8486403077401597247512) (lf 286739) (lf 286739)) (node (lf 1400875) (lf 963875879145439290) (lf 1400875) (lf 1400875)) (node (lf 1728659) (lf 1130507971886301232) (lf 1728659) (lf 1728659)) (lf 3277083)) (node (node (lf 11543904397) (lf 1080963973643681820) (lf 11543904397) (lf 11543904397)) (node (lf 16174817457) (lf 9150611986836148224064) (lf 16174817457) (lf 16174817457)) (node (lf 1843297) (lf 7453277314084833198088) (lf 1843297) (lf 1843297)) (lf 3359079)) (node (node (lf 963853893275631750) (lf 810742496027377708) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 35738356162593) (lf 117654858448982) (lf 35738356162593) (lf 35738356162593)) (node (lf 15906676909) (lf 87967909806106) (lf 15906676909) (lf 15906676909)) (lf 810742494416699403)) (node (node (lf 123708011454617) (lf 98963160662068) (lf 123708011454617) (lf 123708011454617)) (node (lf 48933166964745) (lf 1130491477332590612) (lf 48933166964745) (lf 48933166964745)) (node (lf 1693419988264484952) (lf 8781541996272953114686) (lf 1693419988264484952) (lf 1693419988264484952)) (lf 126450683035659))) (node (node (node (lf 872488965) (lf 8855401009271242670104) (lf 872488965) (lf 872488965)) (node (lf 1351106279510409228) (lf 131948912148538) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 103367511405016791359471638) (lf 1130525565012131902) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3211569)) (node (node (lf 2214731785) (lf 1008911876090232860) (lf 2214731785) (lf 2214731785)) (node (lf 169328347856932) (lf 8855401035659521736776) (lf 169328347856932) (lf 169328347856932)) (node (lf 15504007363) (lf 74773770731528) (lf 15504007363) (lf 15504007363)) (lf 3391859)) (node (node (lf 10330573015638421438472) (lf 900814488574951468) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 5033730115) (lf 1080990361923141722) (lf 5033730115) (lf 5033730115)) (node (lf 1080995317645164718) (lf 87967910264864) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 864791188308672523)) (node (node (lf 11476983971) (lf 9150666023434607001652) (lf 11476983971) (lf 11476983971)) (node (lf 58829040083011) (lf 138000118136858) (lf 58829040083011) (lf 58829040083011)) (lf 7449862207) (lf 131948912394247))) (node (node (node (lf 13221798021) (lf 8855473066865280729112) (lf 13221798021) (lf 13221798021)) (node (lf 4228243499) (lf 126450951569466) (lf 4228243499) (lf 4228243499)) (node (lf 48934106505241) (lf 1130534363252768862) (lf 48934106505241) (lf 48934106505241)) (lf 3506491)) (node (node (lf 5570207763) (lf 6040420380) (lf 5570207763) (lf 5570207763)) (node (lf 11437512780695877238806) (lf 8855473093253559795784) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 61029942616135) (lf 1071933684510949388) (lf 61029942616135) (lf 61029942616135)) (lf 3441023)) (node (node (lf 85232590957989897410068490) (lf 1035922479409578028) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 13490495683) (lf 9150666050922397696102) (lf 13490495683) (lf 13490495683)) (node (lf 679987) (lf 91266445148198) (lf 679987) (lf 679987)) (lf 105562176585792)) (node (node (lf 11611185285) (lf 8855301946572114755638) (lf 11611185285) (lf 11611185285)) (node (lf 6375989319) (lf 1130525562998865952) (lf 6375989319) (lf 6375989319)) (lf 3252619) (lf 774702703892070424))) (node (node (node (lf 10268778629) (lf 98962086723612) (lf 10268778629) (lf 10268778629)) (node (lf 62126769446959) (lf 1035933474257207360) (lf 62126769446959) (lf 62126769446959)) (node (lf 794701) (lf 74772696481800) (lf 794701) (lf 794701)) (lf 3490121)) (node (node (lf 12147925139) (lf 7114276892) (lf 12147925139) (lf 12147925139)) (node (lf 12953559221) (lf 131948912263244) (lf 12953559221) (lf 12953559221)) (node (lf 57731273498697) (lf 93468555034646) (lf 57731273498697) (lf 57731273498697)) (lf 1080947482513244184)) (node (node (lf 4228112407) (lf 8412580087702768582708) (lf 4228112407) (lf 4228112407)) (node (lf 127007083520195) (lf 1130534357481406472) (lf 127007083520195) (lf 127007083520195)) (node (lf 8121147479) (lf 12751405118) (lf 8121147479) (lf 8121147479)) (lf 6040420363)) (node (node (lf 12282355879) (lf 9150548930943806783542) (lf 12282355879) (lf 12282355879)) (node (lf 16175079625) (lf 1130514568285077542) (lf 16175079625) (lf 16175079625)) (lf 3162383) (lf 8855256894083166552088)))) (node (node (node (node (lf 1106053) (lf 83568924131352) (lf 1106053) (lf 1106053)) (node (lf 90068884532267569981440010) (lf 1116998268757737530) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1720516) (lf 1130534360165761072) (lf 1720516) (lf 1720516)) (lf 3293473)) (node (node (lf 81605370723245044590002182) (lf 5100748828) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1466419) (lf 963880277192048712) (lf 1466419) (lf 1466419)) (node (lf 6510288929) (lf 111059801817096) (lf 6510288929) (lf 6510288929)) (lf 3391851)) (node (node (lf 1253401) (lf 819749695282135084) (lf 1253401) (lf 1253401)) (node (lf 175926222913568) (lf 8486511197877514797142) (lf 175926222913568) (lf 175926222913568)) (node (lf 7584211051) (lf 14898937882) (lf 7584211051) (lf 7584211051)) (lf 1116987274648551468)) (node (node (lf 123158188531864) (lf 8265105214304626065460) (lf 123158188531864) (lf 123158188531864)) (node (lf 57729259970569) (lf 1130494776001740822) (lf 57729259970569) (lf 57729259970569)) (node (lf 17181909238) (lf 1071961172301643838) (lf 17181909238) (lf 17181909238)) (lf 136347495645195))) (node (node (node (lf 2483134469) (lf 1035911484024766488) (lf 2483134469) (lf 2483134469)) (node (lf 97318390243469) (lf 1035945568885194810) (lf 97318390243469) (lf 97318390243469)) (node (lf 122609976533143) (lf 1130514570432561222) (lf 122609976533143) (lf 122609976533143)) (lf 3391797)) (node (node (lf 10805715085) (lf 1080969471201902620) (lf 10805715085) (lf 10805715085)) (node (lf 103915996995733) (lf 1035937872303833160) (lf 103915996995733) (lf 103915996995733)) (node (lf 57731139264549) (lf 76971719737356) (lf 57731139264549) (lf 57731139264549)) (lf 3408249)) (node (node (lf 88520954912905) (lf 1008900880974053420) (lf 88520954912905) (lf 88520954912905)) (node (lf 13356277955) (lf 1117024657037197402) (lf 13356277955) (lf 13356277955)) (node (lf 1974385) (lf 792723701350400036) (lf 1974385) (lf 1974385)) (lf 100064618561590)) (node (node (lf 1351717) (lf 1008906378532044854) (lf 1351717) (lf 1351717)) (node (lf 99739700883462732043010058) (lf 138002265882650) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 210014103650366) (lf 83566776254488))) (node (node (node (lf 581639) (lf 94561892663324) (lf 581639) (lf 581639)) (node (lf 7449600047) (lf 900825483691229248) (lf 7449600047) (lf 7449600047)) (node (lf 66526963769369) (lf 81372987424776) (lf 66526963769369) (lf 66526963769369)) (lf 3440961)) (node (node (lf 14161191059) (lf 7114162204) (lf 14161191059) (lf 14161191059)) (node (lf 135801968320663) (lf 9150666034429723279432) (lf 135801968320663) (lf 135801968320663)) (node (lf 61029808136231) (lf 891794094777647124) (lf 61029808136231) (lf 61029808136231)) (lf 83571943637016)) (node (node (lf 15944730714125) (lf 900818886352912436) (lf 15944730714125) (lf 15944730714125)) (node (lf 13490495621) (lf 137997836304392) (lf 13490495621) (lf 13490495621)) (node (lf 2023635) (lf 122057199960106) (lf 2023635) (lf 2023635)) (lf 1080969471201902599)) (node (node (lf 15369281669) (lf 900819988146356278) (lf 15369281669) (lf 15369281669)) (node (lf 1695943) (lf 1130500274499485732) (lf 1695943) (lf 1695943)) (lf 3350935) (lf 9150359763266782461976))) (node (node (node (lf 7379382255801213173892) (lf 1080962874132037660) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11216124826914795126800) (lf 8412679173491640680512) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1826911) (lf 6125057697579801018376) (lf 1826911) (lf 1826911)) (lf 3490135)) (node (node (lf 12147925125) (lf 1035951066443415580) (lf 12147925125) (lf 12147925125)) (node (lf 1564735) (lf 123152416637004) (lf 1564735) (lf 1564735)) (node (lf 66528037642341) (lf 104463671476246) (lf 66528037642341) (lf 66528037642341)) (lf 3892543499)) (node (node (lf 35736342749209) (lf 7896107282434980642868) (lf 35736342749209) (lf 35736342749209)) (node (lf 127008023044291) (lf 1130493675819008012) (lf 127008023044291) (lf 127008023044291)) (node (lf 974903) (lf 13154189380) (lf 974903) (lf 974903)) (lf 136348502523980)) (node (node (lf 127005875364007) (lf 100062672404534) (lf 127005875364007) (lf 127005875364007)) (node (lf 131956429406408) (lf 1130534359494672422) (lf 131956429406408) (lf 131956429406408)) (lf 3326223) (lf 1008889885857628184)))) (node (node (node (node (lf 1204359) (lf 83569997873176) (lf 1204359) (lf 1204359)) (node (lf 11544125602) (lf 1035937872303685690) (lf 11544125602) (lf 11544125602)) (node (lf 1761367) (lf 2056280) (lf 1761367) (lf 1761367)) (lf 3260711)) (node (node (lf 1433735) (lf 126450682773532) (lf 1433735) (lf 1433735)) (node (lf 3959873587) (lf 1035937872303718472) (lf 3959873587) (lf 3959873587)) (node (lf 1859683) (lf 855758701897170952) (lf 1859683) (lf 1859683)) (lf 3285391)) (node (node (lf 18143619768329) (lf 864785690750566444) (lf 18143619768329) (lf 18143619768329)) (node (lf 106115557105825) (lf 1080981565830152278) (lf 106115557105825) (lf 106115557105825)) (node (lf 7449960551) (lf 93469226123296) (lf 7449960551) (lf 7449960551)) (lf 1008905281637974068)) (node (node (lf 2617548835) (lf 98963160776756) (lf 2617548835) (lf 2617548835)) (node (lf 13490512069) (lf 1130512368188047382) (lf 13490512069) (lf 13490512069)) (node (lf 2097401) (lf 108858631192646) (lf 2097401) (lf 2097401)) (lf 1080987064931844192))) (node (node (node (lf 10000343173) (lf 8412724187497681911832) (lf 10000343173) (lf 10000343173)) (node (lf 8707709976289488486540) (lf 7114276922) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1108007568553951382) (lf 1130534361642156102) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3522869)) (node (node (lf 11879456905) (lf 109957203165212) (lf 11879456905) (lf 11879456905)) (node (lf 103366241173652) (lf 8486511190180933402696) (lf 103366241173652) (lf 103366241173652)) (node (lf 1603338648727093284) (lf 765688908372852748) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3506553)) (node (node (lf 87971199107208) (lf 1116987273641558060) (lf 87971199107208) (lf 87971199107208)) (node (lf 13624729795) (lf 9150621011627589025888) (lf 13624729795) (lf 13624729795)) (node (lf 202317723713584) (lf 11140792358) (lf 202317723713584) (lf 202317723713584)) (lf 1116992772206690358)) (node (node (lf 55528894275589) (lf 1080963973643714614) (lf 55528894275589) (lf 55528894275589)) (node (lf 1687755) (lf 1130494776672829472) (lf 1687755) (lf 1687755)) (lf 17248952545) (lf 963853888912588824))) (node (node (node (lf 1630343) (lf 94564040146972) (lf 1630343) (lf 1630343)) (node (lf 16040468655) (lf 8486403099391829803072) (lf 16040468655) (lf 16040468655)) (node (lf 6376087627) (lf 6493929528659879837704) (lf 6376087627) (lf 6376087627)) (lf 3342661)) (node (node (lf 1220629) (lf 1008923970718318620) (lf 1220629) (lf 1220629)) (node (lf 1107986125593821334) (lf 1035945568885194828) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1108016365720846534) (lf 720657311219318804) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 83571943882776)) (node (node (lf 2214830101) (lf 1035926877187293236) (lf 2214830101) (lf 2214830101)) (node (lf 1630279) (lf 1130500272620437512) (lf 1630279) (lf 1630279)) (node (lf 2056371) (lf 108863462883376) (lf 2056371) (lf 2056371)) (lf 963880280480464968)) (node (node (lf 8412526040113556504708) (lf 1008906378532192310) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14966972619) (lf 1130514568150859812) (lf 14966972619) (lf 14966972619)) (lf 3547567) (lf 8264952076524132401176))) (node (node (node (lf 614411) (lf 900819985864507420) (lf 614411) (lf 614411)) (node (lf 12953460911) (lf 105560230543424) (lf 12953460911) (lf 12953460911)) (node (lf 6376054863) (lf 6494001586253917896712) (lf 6376054863) (lf 6376054863)) (lf 3244383)) (node (node (lf 84022336846697872777953286) (lf 1035953265466703900) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4228341815) (lf 1080989262411497548) (lf 4228341815) (lf 4228341815)) (node (lf 61030076604459) (lf 10067181590) (lf 61030076604459) (lf 61030076604459)) (lf 5100503051)) (node (node (lf 53330676293661) (lf 8486403092794760036404) (lf 53330676293661) (lf 53330676293661)) (node (lf 8486466154191170060422) (lf 16845471756) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16712130775) (lf 130855172161606) (lf 16712130775) (lf 16712130775)) (lf 1026938371845161046)) (node (node (lf 11879637129) (lf 8486511180285328752694) (lf 11879637129) (lf 11879637129)) (node (lf 1080987069697294480) (lf 1130511270018580522) (lf 1080987069697294480) (lf 1080987069697294480)) (lf 3162391) (lf 8486367048604578218008))))) (node (node (node (node (node (lf 286725) (lf 900803494398197784) (lf 286725) (lf 286725)) (node (lf 11141415048) (lf 8855473083357955145782) (lf 11141415048) (lf 11141415048)) (node (lf 12470404365078690807826) (lf 138000118644778) (lf 12470404365078690807826) (lf 12470404365078690807826)) (lf 3490073)) (node (node (lf 94567664820356) (lf 1026920777309929500) (lf 94567664820356) (lf 94567664820356)) (node (lf 132504104607917) (lf 8855446067257749012544) (lf 132504104607917) (lf 132504104607917)) (node (lf 15034212558) (lf 765686710423339016) (lf 15034212558) (lf 15034212558)) (lf 3424613)) (node (node (lf 118209782161559) (lf 1080990361923141660) (lf 118209782161559) (lf 118209782161559)) (node (lf 105565935550638) (lf 1117024657037197388) (lf 105565935550638) (lf 105565935550638)) (node (lf 1630361895557480490) (lf 999881586957287446) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 131948911755271)) (node (node (lf 87046201075363972919787536) (lf 1008905279020564532) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 57729259987013) (lf 137998105378828) (lf 57729259987013) (lf 57729259987013)) (node (lf 1117028512710705334) (lf 891817185730150462) (lf 1117028512710705334) (lf 1117028512710705334)) (lf 123154362794074))) (node (node (node (lf 1597603) (lf 8412679151501408124952) (lf 1597603) (lf 1597603)) (node (lf 24741897609229) (lf 125351037075514) (lf 24741897609229) (lf 24741897609229)) (node (lf 52232641372183) (lf 1130512370872401982) (lf 52232641372183) (lf 52232641372183)) (lf 3391789)) (node (node (lf 1140957193) (lf 105558217064476) (lf 1140957193) (lf 1140957193)) (node (lf 12282388627) (lf 8265105225299742343240) (lf 12282388627) (lf 12282388627)) (node (lf 15504023779) (lf 882780300735184904) (lf 15504023779) (lf 15504023779)) (lf 3482023)) (node (node (lf 48929945329673) (lf 7379562415175108132908) (lf 48929945329673) (lf 48929945329673)) (node (lf 1153027620231053472) (lf 1080989262411497562) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 132507192058031) (lf 10738270240) (lf 132507192058031) (lf 132507192058031)) (lf 100059450884103)) (node (node (lf 11476967587) (lf 8855446060660679245876) (lf 11476967587) (lf 11476967587)) (node (lf 1663051) (lf 137999446966298) (lf 1663051) (lf 1663051)) (node (lf 2105533) (lf 130849266532440) (lf 2105533) (lf 2105533)) (lf 1117018060974129252))) (node (node (node (lf 13221601413) (lf 8855464059666025971736) (lf 13221601413) (lf 13221601413)) (node (lf 4228259887) (lf 1080987063388209210) (lf 4228259887) (lf 4228259887)) (node (lf 66526963769431) (lf 138003608223832) (lf 66526963769431) (lf 66526963769431)) (lf 3391803)) (node (node (lf 1204243) (lf 1080973869248479260) (lf 1204243) (lf 1204243)) (node (lf 34638307581975) (lf 8855464086054305038408) (lf 34638307581975) (lf 34638307581975)) (node (lf 1062975421309026468) (lf 7231979437793722482700) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3359103)) (node (node (lf 85231410240267290920763402) (lf 1116987273641672748) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1613893) (lf 1117018059967381604) (lf 1613893) (lf 1613893)) (node (lf 1153054011731837104) (lf 855775194571587622) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 125351036928011)) (node (node (lf 125905692565667) (lf 8265006136212335362102) (lf 125905692565667) (lf 125905692565667)) (node (lf 5302214727) (lf 1130512368859136032) (lf 5302214727) (lf 5302214727)) (lf 3195139) (lf 83569997479960))) (node (node (node (lf 9740205143286557491204) (lf 864790088797028380) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 16040452263) (lf 105559156686912) (lf 16040452263) (lf 16040452263)) (node (lf 794715) (lf 765686706262458376) (lf 794715) (lf 794715)) (lf 3293511)) (node (node (lf 10182728842672787832836) (lf 123151745499164) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1414164371814629402) (lf 125351037190220) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 9076870067985174806694) (lf 87970996813846) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 83571944144920)) (node (node (lf 2080595991) (lf 7896071253637961613364) (lf 2080595991) (lf 2080595991)) (node (lf 98531217821735768226848774) (lf 137997836812296) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 2023543) (lf 96764003287088) (lf 2023543) (lf 2023543)) (lf 1080973870792310856)) (node (node (lf 88859811120685952352403462) (lf 963870381855916086) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15101190345) (lf 16845684774) (lf 15101190345) (lf 15101190345)) (lf 3178765) (lf 7896026202248525037592)))) (node (node (node (node (lf 548883) (lf 8855337958876459368472) (lf 548883) (lf 548883)) (node (lf 58827831877675) (lf 105559156588602) (lf 58827831877675) (lf 58827831877675)) (node (lf 14430134467) (lf 1130512369932877872) (lf 14430134467) (lf 14430134467)) (lf 3178785)) (node (node (lf 11543879812) (lf 1116992771199516700) (lf 11543879812) (lf 11543879812)) (node (lf 16174686353) (lf 1035933474525855808) (lf 16174686353) (lf 16174686353)) (node (lf 6510338137) (lf 792708307113869320) (lf 6510338137) (lf 6510338137)) (lf 3408231)) (node (node (lf 7896026202252887867526) (lf 8855247897879028072492) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 175926223028272) (lf 1080981565830021206) (lf 175926223028272) (lf 175926223028272)) (node (lf 131957302001836) (lf 11408850970) (lf 131957302001836) (lf 131957302001836)) (lf 819749693805658123)) (node (node (lf 123708011454609) (lf 1080962874132234292) (lf 123708011454609) (lf 123708011454609)) (node (lf 57729259986953) (lf 1130534358286712852) (lf 57729259986953) (lf 57729259986953)) (node (lf 206716307161192) (lf 999903577189843006) (lf 206716307161192) (lf 206716307161192)) (lf 7114276871))) (node (node (node (lf 2483101701) (lf 9150548914451132366872) (lf 2483101701) (lf 2483101701)) (node (lf 97318390292645) (lf 136347495530554) (lf 97318390292645) (lf 97318390292645)) (node (lf 103367511432038939215052822) (lf 138001460822078) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3244337)) (node (node (lf 3288473609) (lf 1026926274868150300) (lf 3288473609) (lf 3288473609)) (node (lf 169328347856916) (lf 9150548940839411433544) (lf 169328347856916) (lf 169328347856916)) (node (lf 15504007331) (lf 81373255860236) (lf 15504007331) (lf 15504007331)) (lf 3424627)) (node (node (lf 88520954929301) (lf 8486403088396713525292) (lf 88520954929301) (lf 88520954929301)) (node (lf 5570601027) (lf 1117019159478976602) (lf 5570601027) (lf 5570601027)) (node (lf 131957436039342) (lf 765702102512386084) (lf 131957436039342) (lf 131957436039342)) (lf 900819990092513334)) (node (node (lf 12013887651) (lf 900819985864540214) (lf 12013887651) (lf 12013887651)) (node (lf 58829979623499) (lf 2056218) (lf 58829979623499) (lf 58829979623499)) (lf 210014640652382) (lf 1117024658043895920))) (node (node (node (lf 73735) (lf 1116976278525526040) (lf 73735) (lf 73735)) (node (lf 7449468971) (lf 1080990361923141690) (lf 7449468971) (lf 7449468971)) (node (lf 66526426882073) (lf 138004682096744) (lf 66526426882073) (lf 66526426882073)) (lf 3350935)) (node (node (lf 1812127763) (lf 123151745384476) (lf 1812127763) (lf 1812127763)) (node (lf 105015642742935) (lf 9150620998433449492552) (lf 105015642742935) (lf 105015642742935)) (node (lf 61029942616103) (lf 675621309711040532) (lf 61029942616103) (lf 61029942616103)) (lf 3473791)) (node (node (lf 18143888236565) (lf 9150620983040286703660) (lf 18143888236565) (lf 18143888236565)) (node (lf 125907571876035) (lf 1117024657037197418) (lf 125907571876035) (lf 125907571876035)) (node (lf 1666396739890462770) (lf 792726998811541546) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 963875882433953856)) (node (node (lf 15369347237) (lf 9150449851752004452406) (lf 15369347237) (lf 15369347237)) (node (lf 7449731143) (lf 1130534359092019232) (lf 7449731143) (lf 7449731143)) (lf 3260675) (lf 7895981166252251250712))) (node (node (node (lf 10268844169) (lf 1008905279020367900) (lf 10268844169) (lf 10268844169)) (node (lf 62126769446957) (lf 105560230428736) (lf 62126769446957) (lf 62126769446957)) (node (lf 794653) (lf 87970057289736) (lf 794653) (lf 794653)) (lf 3195211)) (node (node (lf 99516071190661) (lf 131948912263196) (lf 99516071190661) (lf 99516071190661)) (node (lf 12953559213) (lf 136347495645260) (lf 12953559213) (lf 12953559213)) (node (lf 66528037642343) (lf 96767089967126) (lf 66528037642343) (lf 66528037642343)) (lf 1116976279532273688)) (node (node (lf 6375596055) (lf 8486367063997741006900) (lf 6375596055) (lf 6375596055)) (node (lf 118211393167559) (lf 1130484879725854732) (lf 118211393167559) (lf 118211393167559)) (node (lf 8121147447) (lf 122058542137406) (lf 8121147447) (lf 8121147447)) (lf 125351037075467)) (node (node (lf 15503581351) (lf 1008906378532306998) (lf 15503581351) (lf 15503581351)) (node (lf 15101141137) (lf 137999850078246) (lf 15101141137) (lf 15101141137)) (lf 3211535) (lf 864774695634288664)))) (node (node (node (node (lf 1204357) (lf 1008889885857775640) (lf 1204357) (lf 1204357)) (node (lf 95669055742114) (lf 109956263641146) (lf 95669055742114) (lf 95669055742114)) (node (lf 1720468) (lf 16845881406) (lf 1720468) (lf 1720468)) (lf 3162407)) (node (node (lf 1187975) (lf 117653516009500) (lf 1187975) (lf 1187975)) (node (lf 3691421747) (lf 109957203198024) (lf 3691421747) (lf 3691421747)) (node (lf 15101321377) (lf 9127526408) (lf 15101321377) (lf 15101321377)) (lf 3441003)) (node (node (lf 18143619768341) (lf 8264961094718503436332) (lf 18143619768341) (lf 18143619768341)) (node (lf 106115691421873) (lf 1008923971389489238) (lf 106115691421873) (lf 106115691421873)) (node (lf 7584211047) (lf 15972810778) (lf 7584211047) (lf 7584211047)) (lf 819754097288069172)) (node (node (lf 123158188531856) (lf 8412679166894570913844) (lf 123158188531856) (lf 123158188531856)) (node (lf 57730333745161) (lf 1130496975025029142) (lf 57730333745161) (lf 57730333745161)) (node (lf 17181909238) (lf 891820484265033796) (lf 17181909238) (lf 17181909238)) (lf 1026943869403299936))) (node (node (node (lf 2483200005) (lf 83569997987864) (lf 2483200005) (lf 2483200005)) (node (lf 6936768500368374268044) (lf 123151745499194) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 135804653068439) (lf 138001997561926) (lf 135804653068439) (lf 135804653068439)) (lf 3424565)) (node (node (lf 11879456909) (lf 1116998268757737500) (lf 11879456909) (lf 11879456909)) (node (lf 99517816152213) (lf 1080973869248626760) (lf 99517816152213) (lf 99517816152213)) (node (lf 1603338648727339076) (lf 720652912099065868) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3424633)) (node (node (lf 720660063086346376) (lf 1026915279751970860) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 13624713411) (lf 8486529217773582450784) (lf 13624713411) (lf 13624713411)) (node (lf 62129856913457) (lf 7231979450987862016036) (lf 62129856913457) (lf 62129856913457)) (lf 1008906381149601846)) (node (node (lf 29140078338083) (lf 1026920777309962294) (lf 29140078338083) (lf 29140078338083)) (node (lf 99740291233317385855918090) (lf 138003608223770) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 17249018097) (lf 864774695634042904))) (node (node (node (lf 1122439) (lf 900814488306286620) (lf 1122439) (lf 1122439)) (node (lf 11879702699) (lf 900825484630753344) (lf 11879702699) (lf 11879702699)) (node (lf 66526426767385) (lf 7305577260705321746440) (lf 66526426767385) (lf 66526426767385)) (lf 3522881)) (node (node (lf 12013723795) (lf 131948912148508) (lf 12013723795) (lf 12013723795)) (node (lf 855784546461073558) (lf 117653784674380) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 108203214782563847118798918) (lf 81369766248468) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 774702707851493400)) (node (node (lf 1946378261) (lf 98961147248692) (lf 1946378261) (lf 1946378261)) (node (lf 125907571875973) (lf 1130491476527284232) (lf 125907571875973) (lf 125907571875973)) (node (lf 2023603) (lf 7231979454286396899370) (lf 2023603) (lf 2023603)) (lf 1080969471201902603)) (node (node (lf 125906229502117) (lf 8855337975369133785142) (lf 125906229502117) (lf 125906229502117)) (node (lf 1827023) (lf 16845668388) (lf 1827023) (lf 1827023)) (lf 3449251) (lf 7379508360984463310872))) (node (node (node (lf 106507) (lf 1116991671687872540) (lf 106507) (lf 106507)) (node (lf 11216124835161333678096) (lf 963875880487796800) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 6510338139) (lf 7305649318299359805448) (lf 6510338139) (lf 6510338139)) (lf 3227993)) (node (node (lf 810731505810817156) (lf 123152416636956) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 35738356244535) (lf 1080987063388209228) (lf 35738356244535) (lf 35738356244535)) (node (lf 62129454227529) (lf 108861718052886) (lf 62129454227529) (lf 62129454227529)) (lf 105562176487452)) (node (node (lf 35736342732825) (lf 900818887560986676) (lf 35736342732825) (lf 35736342732825)) (node (lf 127008023109831) (lf 1130494775330652172) (lf 127008023109831) (lf 127008023109831)) (node (lf 7986798679) (lf 13288276038) (lf 7986798679) (lf 7986798679)) (lf 136347495530507)) (node (node (lf 8486322024707295297670) (lf 1080963973643976758) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 123159128375440) (lf 1130500274902138922) (lf 123159128375440) (lf 123159128375440)) (lf 3195157) (lf 1035911484024504344)))) (node (node (node (node (lf 1335431) (lf 1080947480969445400) (lf 1335431) (lf 1335431)) (node (lf 11678343330) (lf 1080973869248479290) (lf 11678343330) (lf 11678343330)) (node (lf 52232775721043) (lf 16846143582) (lf 52232775721043) (lf 52232775721043)) (lf 3309863)) (node (node (lf 1695879) (lf 7114014748) (lf 1695879) (lf 1695879)) (node (lf 12282405043) (lf 109958276939848) (lf 12282405043) (lf 12282405043)) (node (lf 6913040483) (lf 8191210127429340741640) (lf 6913040483) (lf 6913040483)) (lf 3375473)) (node (node (lf 48930482233367) (lf 94564040261676) (lf 48930482233367) (lf 48930482233367)) (node (lf 869299194305052832) (lf 1117010363385987158) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 7449960527) (lf 104464342564896) (lf 7449960527) (lf 7449960527)) (lf 1026919680147488820)) (node (node (lf 2885984291) (lf 1080962874132348980) (lf 2885984291) (lf 2885984291)) (node (lf 110514274869385) (lf 1130514567211335702) (lf 110514274869385) (lf 110514274869385)) (node (lf 2105595) (lf 1071965570348023878) (lf 2105595) (lf 2105595)) (lf 1117015861950873696))) (node (node (node (lf 11074084997) (lf 8486511163792654336024) (lf 11074084997) (lf 11074084997)) (node (lf 8707709976289488437388) (lf 131948912263226) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1108003719927611542) (lf 138002265997386) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3359031)) (node (node (lf 1187977) (lf 1008916274136809500) (lf 1187977) (lf 1187977)) (node (lf 99517749035156) (lf 8855446071655795523656) (lf 99517749035156) (lf 99517749035156)) (node (lf 125909316706469) (lf 765688909446594572) (lf 125909316706469) (lf 125909316706469)) (lf 3539321)) (node (node (lf 87971199090824) (lf 963864884297777196) (lf 87971199090824) (lf 87971199090824)) (node (lf 14161600707) (lf 1080987063388291168) (lf 14161600707) (lf 14161600707)) (node (lf 202317723664432) (lf 122056931524646) (lf 202317723664432) (lf 202317723664432)) (lf 105562176487482)) (node (node (lf 11611185315) (lf 1116992771199549494) (lf 11611185315) (lf 11611185315)) (node (lf 1663170) (lf 1130496975696117792) (lf 1663170) (lf 1663170)) (lf 17248952513) (lf 83568923738136))) (node (node (node (lf 1122313) (lf 1035922479140667420) (lf 1122313) (lf 1122313)) (node (lf 11745452199) (lf 900825485704495168) (lf 11745452199) (lf 11745452199)) (node (lf 6376087579) (lf 82472499068936) (lf 6376087579) (lf 6376087579)) (lf 3162439)) (node (node (lf 29138736029715) (lf 1026938369496236060) (lf 29138736029715) (lf 29138736029715)) (node (lf 1107989974220062870) (lf 117654858416204) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1108016365720846502) (lf 104463537258516) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 864774700399067160)) (node (node (lf 2214830093) (lf 1080962874132086836) (lf 2214830093) (lf 2214830093)) (node (lf 47833655337027) (lf 16845438984) (lf 47833655337027) (lf 47833655337027)) (node (lf 1859795) (lf 11811881008) (lf 1859795) (lf 1859795)) (lf 1008916274136809479)) (node (node (lf 1368103) (lf 1026920777310109750) (lf 1368103) (lf 1368103)) (node (lf 16040714443) (lf 1130525563267301412) (lf 16040714443) (lf 16040714443)) (lf 3383707) (lf 8486313005409049673752))) (node (node (node (lf 24740152582149) (lf 100060658843676) (lf 24740152582149) (lf 24740152582149)) (node (lf 16174686383) (lf 1080969471202115648) (lf 16174686383) (lf 16174686383)) (node (lf 105784551419033653416149022) (lf 91268592222216) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3318163)) (node (node (lf 84023517438318590189256710) (lf 125351439925276) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4228309039) (lf 1117018059967332428) (lf 4228309039) (lf 4228309039)) (node (lf 58830516477995) (lf 7305766419586253045782) (lf 58830516477995) (lf 58830516477995)) (lf 117656804573212)) (node (node (lf 53330676293657) (lf 8855337974269622157364) (lf 53330676293657) (lf 53330676293657)) (node (lf 8486466157489772093574) (lf 1130507969470382092) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 16712130743) (lf 13556711498) (lf 16712130743) (lf 16712130743)) (lf 1035945571099918422)) (node (node (lf 11879620745) (lf 8855446061760190873654) (lf 11879620745) (lf 11879620745)) (node (lf 131956429357200) (lf 1130512369530224682) (lf 131956429357200) (lf 131956429357200)) (lf 3227927) (lf 864774698452910104))))) (node (node (node (node (node (lf 548869) (lf 8265042148516679974936) (lf 548869) (lf 548869)) (node (lf 11812520072) (lf 900825483422728250) (lf 11812520072) (lf 11812520072)) (node (lf 1761491) (lf 1130534359763107882) (lf 1761491) (lf 1761491)) (lf 3195163)) (node (node (lf 9664831620) (lf 1035927976698888220) (lf 9664831620) (lf 9664831620)) (node (lf 132503030833297) (lf 1026926275271098432) (lf 132503030833297) (lf 132503030833297)) (node (lf 123160269340878) (lf 7010555456314998652936) (lf 123160269340878) (lf 123160269340878)) (lf 3457381)) (node (node (lf 118209782145171) (lf 131948912394268) (lf 118209782145171) (lf 118209782145171)) (node (lf 12819284142) (lf 1008923970718351446) (lf 12819284142) (lf 12819284142)) (node (lf 16175177957) (lf 82470352125974) (lf 16175177957) (lf 16175177957)) (lf 131948911755275)) (node (node (lf 87046201075363972785569808) (lf 1026919677798481972) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 40136939708425) (lf 1130534357749841932) (lf 40136939708425) (lf 40136939708425)) (node (lf 2039929) (lf 8191246185913173721150) (lf 2039929) (lf 2039929)) (lf 125351037190155))) (node (node (node (lf 873787397950718084) (lf 8486466127796380549144) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 26941055082509) (lf 126450682921018) (lf 26941055082509) (lf 26941055082509)) (node (lf 103367511432038939215151174) (lf 1130514569895690302) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3522861)) (node (node (lf 2214731789) (lf 963875879145439260) (lf 2214731789) (lf 2214731789)) (node (lf 819754100241744018) (lf 8412679177889687191624) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 15369789635) (lf 891787498916200456) (lf 15369789635) (lf 15369789635)) (lf 3539313)) (node (node (lf 48930482233353) (lf 864785691555921964) (lf 48930482233353) (lf 48930482233353)) (node (lf 1153027620096835744) (lf 1117018059967332442) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 131957436235982) (lf 855771896036704288) (lf 131957436235982) (lf 131957436235982)) (lf 100064618299446)) (node (node (lf 12013838499) (lf 8486529193584326639668) (lf 12013838499) (lf 12013838499)) (node (lf 50033081294923) (lf 137999715434522) (lf 50033081294923) (lf 50033081294923)) (lf 1941693) (lf 1080990363466727526))) (node (node (node (lf 11074183301) (lf 9150611964845915668504) (lf 11074183301) (lf 11074183301)) (node (lf 7449485359) (lf 1080989262411497530) (lf 7449485359) (lf 7449485359)) (node (lf 53332287348761) (lf 138004682096728) (lf 53332287348761) (lf 53332287348761)) (lf 3440955)) (node (node (lf 1543675923) (lf 1117002666804314140) (lf 1543675923) (lf 1543675923)) (node (lf 11437512784544503578662) (lf 9150611991234194735176) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 129757741613220) (lf 855760901994168332) (lf 129757741613220) (lf 129757741613220)) (lf 3383707)) (node (node (lf 85232590831888008332066826) (lf 8855446056262632734764) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 55530505183301) (lf 9150666049822886068324) (lf 55530505183301) (lf 55530505183301)) (node (lf 974899) (lf 855775195645329446) (lf 974899) (lf 974899)) (lf 7114014731)) (node (node (lf 125906229436579) (lf 8412580088802280210486) (lf 125906229436579) (lf 125906229436579)) (node (lf 6375989323) (lf 1130514567882424352) (lf 6375989323) (lf 6375989323)) (lf 3219847) (lf 1080947480969052184))) (node (node (node (lf 9740205143287027277830) (lf 98961147199516) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 16040583343) (lf 1008911876090331200) (lf 16040583343) (lf 16040583343)) (node (lf 745549) (lf 792708304429334536) (lf 745549) (lf 745549)) (lf 3342663)) (node (node (lf 99516071190675) (lf 125351037190172) (lf 99516071190675) (lf 99516071190675)) (node (lf 1414164371814563866) (lf 126450683035724) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 62129454243941) (lf 720658409657204758) (lf 62129454243941) (lf 62129454243941)) (lf 1026904286984699928)) (node (node (lf 4228112411) (lf 864790090541957172) (lf 4228112411) (lf 4228112411)) (node (lf 98531217821735768159698950) (lf 1130525561388253192) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 991351) (lf 108864402407486) (lf 991351) (lf 991351)) (lf 1117002667811340360)) (node (node (lf 12282290339) (lf 963870382929657910) (lf 12282290339) (lf 12282290339)) (node (lf 16174932169) (lf 1130507971215212582) (lf 16174932169) (lf 16174932169)) (lf 3195149) (lf 819738701105381400)))) (node (node (node (node (lf 548899) (lf 9150485864056349065240) (lf 548899) (lf 548899)) (node (lf 90067113590792198824411146) (lf 1026926274868150330) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14430134419) (lf 1130514568956166192) (lf 14430134419) (lf 14430134419)) (lf 3211553)) (node (node (lf 647199) (lf 105557411708956) (lf 647199) (lf 647199)) (node (lf 132504104607889) (lf 8855473088855513284672) (lf 132504104607889) (lf 132504104607889)) (node (lf 6510338081) (lf 104462731952136) (lf 6510338081) (lf 6510338081)) (lf 3424615)) (node (node (lf 963870386017198214) (lf 819749694074175532) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 175926223028256) (lf 1117010363385856086) (lf 175926223028256) (lf 175926223028256)) (node (lf 1957999) (lf 13556596762) (lf 1957999) (lf 1957999)) (lf 94561892663307)) (node (node (lf 105563922038928) (lf 1116991671688069172) (lf 105563922038928) (lf 105563922038928)) (node (lf 57730333745221) (lf 137998775828502) (lf 57730333745221) (lf 57730333745221)) (node (lf 206716307161176) (lf 104460584681534) (lf 206716307161176) (lf 206716307161176)) (lf 9060565082))) (node (node (node (lf 4630585349) (lf 1008889885857890328) (lf 4630585349) (lf 4630585349)) (node (lf 97318390292621) (lf 117653784674362) (lf 97318390292621) (lf 97318390292621)) (node (lf 122609976631495) (lf 1130534361105285182) (lf 122609976631495) (lf 122609976631495)) (lf 3309873)) (node (node (lf 3288604689) (lf 1035933474257109020) (lf 3288604689) (lf 3288604689)) (node (lf 1387137825643986964) (lf 1008916274136957000) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1035953273856082082) (lf 666609716570521612) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3252619)) (node (node (lf 84122774184073) (lf 963864884029259820) (lf 84122774184073) (lf 84122774184073)) (node (lf 5033746499) (lf 131948912394330) (lf 5033746499) (lf 5033746499)) (node (lf 1080995317645164718) (lf 765702103586127908) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 100064618446902)) (node (node (lf 15235113123) (lf 100060658876470) (lf 15235113123) (lf 15235113123)) (node (lf 58829979639883) (lf 138001460477978) (lf 58829979639883) (lf 58829979639883)) (lf 210014640652350) (lf 774702701744455704))) (node (node (node (lf 188423) (lf 9150666008041444212760) (lf 188423) (lf 188423)) (node (lf 4228243495) (lf 131948912394298) (lf 4228243495) (lf 4228243495)) (node (lf 66526963769417) (lf 5534689829625983565832) (lf 66526963769417) (lf 66526963769417)) (lf 3375425)) (node (node (lf 10134659219) (lf 125351037075484) (lf 10134659219) (lf 10134659219)) (node (lf 135802505322663) (lf 1080973869248757832) (lf 135802505322663) (lf 135802505322663)) (node (lf 57731273252903) (lf 82473304375316) (lf 57731273252903) (lf 57731273252903)) (lf 3506559)) (node (node (lf 18143888236557) (lf 819754093328646196) (lf 18143888236557) (lf 18143888236557)) (node (lf 15369543875) (lf 1130480481410842632) (lf 15369543875) (lf 15369543875)) (node (lf 2056439) (lf 792726999885283370) (lf 2056439) (lf 2056439)) (lf 1008911878707740736)) (node (node (lf 12148056197) (lf 900819986133090358) (lf 12148056197) (lf 12148056197)) (node (lf 7449862223) (lf 1130494776941264932) (lf 7449862223) (lf 7449862223)) (lf 3318163) (lf 8264916047727113371672))) (node (node (node (lf 13490069641) (lf 1026919677798285340) (lf 13490069641) (lf 13490069641)) (node (lf 62125695672337) (lf 1080969471202000960) (lf 62125695672337) (lf 62125695672337)) (node (lf 630813) (lf 720650713075810312) (lf 630813) (lf 630813)) (lf 3277139)) (node (node (lf 10268876933) (lf 136347495645212) (lf 10268876933) (lf 10268876933)) (node (lf 12685058221) (lf 1026943867054456908) (lf 12685058221) (lf 12685058221)) (node (lf 62129454243913) (lf 7305703369191469744150) (lf 62129454243913) (lf 62129454243913)) (lf 98965106622492)) (node (node (lf 6375858207) (lf 8855301945472603127860) (lf 6375858207) (lf 6375858207)) (node (lf 127007486189767) (lf 137998104739852) (lf 127007486189767) (lf 127007486189767)) (node (lf 974951) (lf 12751536190) (lf 974951) (lf 974951)) (lf 126450682920971)) (node (node (lf 15503646887) (lf 1026920777310224438) (lf 15503646887) (lf 15503646887)) (node (lf 16174882961) (lf 1130525563401519142) (lf 16174882961) (lf 16174882961)) (lf 3244303) (lf 963853888912834584)))) (node (node (node (node (lf 1335429) (lf 1026904284635693080) (lf 1335429) (lf 1335429)) (node (lf 95669055742114) (lf 1008916274136809530) (lf 95669055742114) (lf 95669055742114)) (node (lf 14094467220) (lf 16845946950) (lf 14094467220) (lf 14094467220)) (lf 3211559)) (node (node (lf 1433745) (lf 6040272924) (lf 1433745) (lf 1433745)) (node (lf 3959857203) (lf 1008916274136842312) (lf 3959857203) (lf 3959857203)) (node (lf 17248821409) (lf 122054918258696) (lf 17248821409) (lf 17248821409)) (lf 3457387)) (node (node (lf 13745439023113) (lf 819749697295401004) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115691323553) (lf 8855446079352376918102) (lf 106115691323553) (lf 106115691323553)) (node (lf 7584211023) (lf 91270202834976) (lf 7584211023) (lf 7584211023)) (lf 864790088797028363)) (node (node (lf 1008911880453030032) (lf 1026919677798596660) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 12101532535098123534404) (lf 16845553686) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 17181909238) (lf 891820485338775620) (lf 17181909238) (lf 17181909238)) (lf 1035951068658057312))) (node (node (node (lf 4630683653) (lf 1080947480969560088) (lf 4630683653) (lf 4630683653)) (node (lf 8707709976289488486564) (lf 125351037190202) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1108007568553951430) (lf 1130525565549002822) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3473717)) (node (node (lf 1187981) (lf 109956263641116) (lf 1187981) (lf 1187981)) (node (lf 103915996881045) (lf 1117002666804461640) (lf 103915996881045) (lf 103915996881045)) (node (lf 1603338648727339044) (lf 738667310608580620) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3449251)) (node (node (lf 720660063086346376) (lf 1035922479140929580) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 14161584323) (lf 8855464099248444571744) (lf 14161584323) (lf 14161584323)) (node (lf 202317723713640) (lf 1071946878650482724) (lf 202317723713640) (lf 202317723713640)) (lf 1026920779659116598)) (node (node (lf 55528894275619) (lf 1035927976698921014) (lf 55528894275619) (lf 55528894275619)) (node (lf 99740291233317385788735498) (lf 16845176858) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 17249018081) (lf 900803493189877784))) (node (node (node (lf 1237127) (lf 94563100622876) (lf 1237127) (lf 1237127)) (node (lf 11879702695) (lf 8265042170506912530496) (lf 11879702695) (lf 11879702695)) (node (lf 12691792317210438467608) (lf 666607517547266056) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3547567)) (node (node (lf 14161207443) (lf 136347495530524) (lf 14161207443) (lf 14161207443)) (node (lf 1107989974220161190) (lf 1008923970718318668) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 108203214755541699262988326) (lf 87970862596116) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 810731504870522904)) (node (node (lf 1946378253) (lf 98962086772788) (lf 1946378253) (lf 1946378253)) (node (lf 15369543813) (lf 1130494775062216712) (lf 15369543813) (lf 15369543813)) (node (lf 2056419) (lf 909820590197129258) (lf 2056419) (lf 2056419)) (lf 1116998269764829248)) (node (node (lf 125905692565637) (lf 963870381587398710) (lf 125905692565637) (lf 125905692565637)) (node (lf 1958095) (lf 1130507971080994852) (lf 1958095) (lf 1958095)) (lf 3482023) (lf 7896017195049270280216))) (node (node (node (lf 221195) (lf 100059450884124) (lf 221195) (lf 221195)) (node (lf 11879702701) (lf 1026926274868363328) (lf 11879702701) (lf 11879702701)) (node (lf 6510338135) (lf 7453223270889304653832) (lf 6510338135) (lf 6510338135)) (lf 3490139)) (node (node (lf 1237015) (lf 1080987063388209180) (lf 1237015) (lf 1237015)) (node (lf 4362592315) (lf 1117015860944044108) (lf 4362592315) (lf 4362592315)) (node (lf 66527500738633) (lf 10067050518) (lf 66527500738633) (lf 66527500738633)) (lf 105557411463179)) (node (node (lf 53328528777241) (lf 8265042163909842763828) (lf 53328528777241) (lf 53328528777241)) (node (lf 7896134315035445444742) (lf 1130496974353940492) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7986667575) (lf 122059079008326) (lf 7986667575) (lf 7986667575)) (lf 117656804606038)) (node (node (lf 11879637157) (lf 1116992771199811638) (lf 11879637157) (lf 11879637157)) (node (lf 131955221397648) (lf 16845717546) (lf 131955221397648) (lf 131955221397648)) (lf 3227925) (lf 7896071238244798824472)))) (node (node (node (node (lf 1597575) (lf 1116976278525280280) (lf 1597575) (lf 1597575)) (node (lf 1417261) (lf 1117002666804314170) (lf 1417261) (lf 1417261)) (node (lf 52232775721031) (lf 2056296) (lf 52232775721031) (lf 52232775721031)) (lf 3162411)) (node (node (lf 1695919) (lf 131948912001052) (lf 1695919) (lf 1695919)) (node (lf 12148170915) (lf 1080973869248512072) (lf 12148170915) (lf 12148170915)) (node (lf 7181475939) (lf 8781505937789120135176) (lf 7181475939) (lf 7181475939)) (lf 3408241)) (node (node (lf 48929945346057) (lf 1035922479140782124) (lf 48929945346057) (lf 48929945346057)) (node (lf 1153027620231151792) (lf 1035951066443415642) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7449960495) (lf 108862389141536) (lf 7449960495) (lf 7449960495)) (lf 1026919677798285323)) (node (node (lf 2886000675) (lf 1116991671688183860) (lf 2886000675) (lf 2886000675)) (node (lf 13490512009) (lf 137998776336406) (lf 13490512009) (lf 13490512009)) (node (lf 2056429) (lf 8781650087062056714310) (lf 2056429) (lf 2056429)) (lf 1035953267681312868))) (node (node (node (lf 13221568645) (lf 1008889886529028120) (lf 13221568645) (lf 13221568645)) (node (lf 1433647) (lf 136347495645242) (lf 1433647) (lf 1433647)) (node (lf 1108007568553853078) (lf 1130525565817438282) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3424567)) (node (node (lf 11879587985) (lf 1026930672914726940) (lf 11879587985) (lf 11879587985)) (node (lf 846776247694688404) (lf 9150593976835685220424) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 129757741859012) (lf 792710506137124876) (lf 129757741859012) (lf 129757741859012)) (lf 3187075)) (node (node (lf 50029859676187) (lf 8265105209906579554348) (lf 50029859676187) (lf 50029859676187)) (node (lf 15235342531) (lf 8855473108646722584676) (lf 15235342531) (lf 15235342531)) (node (lf 16175194289) (lf 11140923430) (lf 16175194289) (lf 16175194289)) (lf 105557411708939)) (node (node (lf 12148056227) (lf 7379562420672666271798) (lf 12148056227) (lf 12148056227)) (node (lf 13826089154) (lf 1130500274231050272) (lf 13826089154) (lf 13826089154)) (lf 17248821441) (lf 1008889885857382424))) (node (node (node (lf 9739988966106397196292) (lf 1080958476085461020) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12819226795) (lf 8855337980866691924032) (lf 12819226795) (lf 12819226795)) (node (lf 6107521051) (lf 675614716802023432) (lf 6107521051) (lf 6107521051)) (lf 3211591)) (node (node (lf 29139004465171) (lf 1035945568885194780) (lf 29139004465171) (lf 29139004465171)) (node (lf 9076653868811560468630) (lf 1080981565829988428) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1071983720075411622) (lf 9932832788) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 900803497418096664)) (node (node (lf 2214846491) (lf 1116991671687921716) (lf 2214846491) (lf 2214846491)) (node (lf 56630687899719) (lf 1130507969201946632) (lf 56630687899719) (lf 56630687899719)) (node (lf 1859763) (lf 122057602613296) (lf 1859763) (lf 1859763)) (lf 1008916276754251848)) (node (node (lf 10846928735012479320070) (lf 1035927976699068470) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14966972615) (lf 1130534359360454692) (lf 14966972615) (lf 14966972615)) (lf 3178761) (lf 819738698957897752))) (node (node (node (lf 42334217805837) (lf 963870381587218460) (lf 42334217805837) (lf 42334217805837)) (node (lf 132504104607919) (lf 8412724209487914467392) (lf 132504104607919) (lf 132504104607919)) (node (lf 123710025162959) (lf 6494019600652427411464) (lf 123710025162959) (lf 123710025162959)) (lf 3514795)) (node (node (lf 84023517546408279781031942) (lf 1080989262411497500) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 106115691372719) (lf 126450951569484) (lf 106115691372719) (lf 106115691372719)) (node (lf 1630363545429098570) (lf 855766398478565398) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 117653515763723)) (node (node (lf 87045020344130017658339344) (lf 9150485879449511854132) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 8486466157489704943750) (lf 1130512367516958732) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16577781975) (lf 14898937944) (lf 16577781975) (lf 16577781975)) (lf 1080981567373705302)) (node (node (lf 96768164659336) (lf 1026920777712959542) (lf 96768164659336) (lf 96768164659336)) (node (lf 1728595) (lf 1130514568553513002) (lf 1728595) (lf 1728595)) (lf 3277079) (lf 8855301930079440338968))))) (node (node (node (node (node (lf 286727) (lf 8412616101106624823320) (lf 286727) (lf 286727)) (node (lf 11812503688) (lf 105558217064506) (lf 11812503688) (lf 11812503688)) (node (lf 1728707) (lf 16845766704) (lf 1728707) (lf 1728707)) (lf 3244315)) (node (node (lf 94567664820356) (lf 100062672109596) (lf 94567664820356) (lf 94567664820356)) (node (lf 12953460881) (lf 8855464081656258527296) (lf 12953460881) (lf 12953460881)) (node (lf 14967029966) (lf 7305703361494888349704) (lf 14967029966) (lf 14967029966)) (lf 3539301)) (node (node (lf 819738705199775878) (lf 1117024657037197340) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1581121) (lf 1026938369496268886) (lf 1581121) (lf 1581121)) (node (lf 16175177901) (lf 87966836064282) (lf 16175177901) (lf 16175177901)) (lf 136348502523932)) (node (node (lf 106113677861009) (lf 1035926877187440692) (lf 106113677861009) (lf 106113677861009)) (node (lf 57730333745223) (lf 137998641610772) (lf 57730333745223) (lf 57730333745223)) (node (lf 66528440295513) (lf 891817186803892286) (lf 66528440295513) (lf 66528440295513)) (lf 126452897726554))) (node (node (node (lf 1089541) (lf 963853890255241240) (lf 1089541) (lf 1089541)) (node (lf 1351104630041640972) (lf 7114162234) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 103367511432038939215151126) (lf 138001460691006) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3178801)) (node (node (lf 3288473613) (lf 105559156588572) (lf 3288473613) (lf 3288473613)) (node (lf 1482805) (lf 8486466154184659615816) (lf 1482805) (lf 1482805)) (node (lf 15369789603) (lf 891787499989942280) (lf 15369789603) (lf 15369789603)) (lf 3359091)) (node (node (lf 10330573015638421454868) (lf 864785692495446060) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 1597507) (lf 126450951569498) (lf 1597507) (lf 1597507)) (node (lf 131957436235950) (lf 8191246169420499304480) (lf 131957436235950) (lf 131957436235950)) (lf 864791193073483830)) (node (node (lf 15235063971) (lf 8855473082258443518004) (lf 15235063971) (lf 15235063971)) (node (lf 58829174317131) (lf 137999849668634) (lf 58829174317131) (lf 58829174317131)) (lf 140754267504828) (lf 1117019160485757030))) (node (node (node (lf 13221666949) (lf 1035911484293300248) (lf 13221666949) (lf 13221666949)) (node (lf 3154468903) (lf 1117018059967332410) (lf 3154468903) (lf 3154468903)) (node (lf 66526426882121) (lf 138003608305758) (lf 66526426882121) (lf 66526426882121)) (lf 3473723)) (node (node (lf 1812111379) (lf 117653516156956) (lf 1812111379) (lf 1812111379)) (node (lf 11437512784544503578646) (lf 1035937872572366920) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1892455) (lf 76972793987084) (lf 1892455) (lf 1892455)) (lf 3408255)) (node (node (lf 85232590957989897477251082) (lf 8855464070661142249516) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 11953832472922519257092) (lf 1117019159479009382) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 811059) (lf 8781505954281794551846) (lf 811059) (lf 811059)) (lf 131948912001035)) (node (node (lf 12148121765) (lf 864791191127326774) (lf 12148121765) (lf 12148121765)) (node (lf 7449731147) (lf 137999447425056) (lf 7449731147) (lf 7449731147)) (lf 3227907) (lf 1116976278524887064))) (node (node (node (lf 9731907717) (lf 963869282075574300) (lf 9731907717) (lf 9731907717)) (node (lf 1450033) (lf 1026926274868248640) (lf 1450033) (lf 1450033)) (node (lf 745501) (lf 9127018504) (lf 745501) (lf 745501)) (lf 3457353)) (node (node (lf 10268876947) (lf 126450683035676) (lf 10268876947) (lf 10268876947)) (node (lf 1414162721943142426) (lf 7114276940) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 66527500755045) (lf 91269531746326) (lf 66527500755045) (lf 66527500755045)) (lf 1035911486239457304)) (node (node (lf 6375596059) (lf 8265006135112823734324) (lf 6375596059) (lf 6375596059)) (node (lf 118210990497987) (lf 137997836943368) (lf 118210990497987) (lf 118210990497987)) (node (lf 8121147495) (lf 111063425695806) (lf 8121147495) (lf 8121147495)) (lf 117656804573260)) (node (node (lf 15503515811) (lf 8855401025763917086774) (lf 15503515811) (lf 15503515811)) (node (lf 16175079631) (lf 1130512369261789222) (lf 16175079631) (lf 16175079631)) (lf 3244301) (lf 819738702179123224)))) (node (node (node (node (lf 77978150488493595035746308) (lf 963853888912982040) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90068884478223274941366282) (lf 105560230330426) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14161584277) (lf 1130525564072607792) (lf 14161584277) (lf 14161584277)) (lf 3244321)) (node (node (lf 647215) (lf 109955995090972) (lf 647215) (lf 647215)) (node (lf 8855301943827497320592) (lf 1116998268758081600) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 53332690018337) (lf 108860778528776) (lf 53332690018337) (lf 53332690018337)) (lf 3457383)) (node (node (lf 963870385950048390) (lf 7084369473998944649260) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1441187619047604256) (lf 8412724221582542372950) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 62129856929895) (lf 720922) (lf 62129856929895) (lf 62129856929895)) (lf 94567060308012)) (node (node (lf 123156108083344) (lf 963869282344288308) (lf 123156108083344) (lf 123156108083344)) (node (lf 48933166948361) (lf 1130491477466808342) (lf 48933166948361) (lf 48933166948361)) (node (lf 206716307046488) (lf 1071961172301512766) (lf 206716307046488) (lf 206716307046488)) (lf 7114276875))) (node (node (node (lf 1409392645) (lf 1026904284635807768) (lf 1409392645) (lf 1409392645)) (node (lf 95119232770189) (lf 1008923970718318650) (lf 95119232770189) (lf 95119232770189)) (node (lf 135804653068487) (lf 1130534361507938372) (lf 135804653068487) (lf 135804653068487)) (lf 3375413)) (node (node (lf 9731940489) (lf 105560230330396) (lf 9731940489) (lf 9731940489)) (node (lf 169328347742228) (lf 1026930672914874440) (lf 169328347742228) (lf 169328347742228)) (node (lf 1876069) (lf 82472767504396) (lf 1876069) (lf 1876069)) (lf 3375481)) (node (node (lf 88520954929289) (lf 94564040409132) (lf 88520954929289) (lf 88520954929289)) (node (lf 97322144410151951708749891) (lf 136347495776346) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 131407076245678) (lf 792723700276658212) (lf 131407076245678) (lf 131407076245678)) (lf 963870384875814966)) (node (node (lf 8338730055520019054755) (lf 100061598400566) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 58829979607107) (lf 138001997414426) (lf 58829979607107) (lf 58829979607107)) (lf 210014640521278) (lf 810731499300290584))) (node (node (node (lf 319495) (lf 819749693805658140) (lf 319495) (lf 319495)) (node (lf 7449468967) (lf 136347495776314) (lf 7449468967) (lf 7449468967)) (node (lf 53332287234073) (lf 666607513386516488) (lf 53332287234073) (lf 53332287234073)) (lf 3408193)) (node (node (lf 12013707411) (lf 126450682920988) (lf 12013707411) (lf 12013707411)) (node (lf 135802505322647) (lf 1117002666804592712) (lf 135802505322647) (lf 135802505322647)) (node (lf 56631493189671) (lf 675621313871790100) (lf 56631493189671) (lf 56631493189671)) (lf 3539327)) (node (node (lf 2214830107) (lf 819754094268170292) (lf 2214830107) (lf 2214830107)) (node (lf 15369576645) (lf 1130485978969063432) (lf 15369576645) (lf 15369576645)) (node (lf 2023651) (lf 11409227818) (lf 2023651) (lf 2023651)) (lf 1035933476472012864)) (node (node (lf 15369412773) (lf 8412616117599299239990) (lf 15369412773) (lf 15369412773)) (node (lf 1695947) (lf 1130496975964553252) (lf 1695947) (lf 1695947)) (lf 3326211) (lf 8486276976612030644248))) (node (node (node (lf 13490135177) (lf 1035926877187244060) (lf 13490135177) (lf 13490135177)) (node (lf 11215908654132681342992) (lf 8265105220901695832128) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1567305452923486236) (lf 8191075019440519381000) (lf 1567305452923486236) (lf 1567305452923486236)) (lf 3359063)) (node (node (lf 12147957909) (lf 1026943867054456860) (lf 12147957909) (lf 12147957909)) (node (lf 105565801316524) (lf 1035951066443415628) (lf 105565801316524) (lf 105565801316524)) (node (lf 66527500755017) (lf 792716003695263766) (lf 66527500755017) (lf 66527500755017)) (lf 100064618266652)) (node (node (lf 1318945) (lf 900818886621462580) (lf 1318945) (lf 1318945)) (node (lf 127008023060679) (lf 1130491476795719692) (lf 127008023060679) (lf 127008023060679)) (node (lf 974935) (lf 130854635290686) (lf 974935) (lf 974935)) (lf 7114162187)) (node (node (lf 127005875298467) (lf 1035927976699183158) (lf 127005875298467) (lf 127005875298467)) (node (lf 16175079569) (lf 137999850209318) (lf 16175079569) (lf 16175079569)) (lf 3293455) (lf 83568923983896)))) (node (node (node (node (lf 1597573) (lf 1035911484024651800) (lf 1597573) (lf 1597573)) (node (lf 11678351531) (lf 1026930672914726970) (lf 11678351531) (lf 11678351531)) (node (lf 1605780) (lf 16845979722) (lf 1605780) (lf 1605780)) (lf 3227943)) (node (node (lf 1695889) (lf 125351036928028) (lf 1695889) (lf 1695889)) (node (lf 3557187603) (lf 1026930672914759752) (lf 3557187603) (lf 3557187603)) (node (lf 140752589668512) (lf 9127657480) (lf 140752589668512) (lf 140752589668512)) (lf 3244399)) (node (node (lf 48929945346069) (lf 8855256905078282829868) (lf 48929945346069) (lf 48929945346069)) (node (lf 141300197744817) (lf 9150593984532266614870) (lf 141300197744817) (lf 141300197744817)) (node (lf 7584210991) (lf 8191102054232423186464) (lf 7584210991) (lf 7584210991)) (lf 963869285364187188)) (node (node (lf 1335331) (lf 1035926877187555380) (lf 1335331) (lf 1335331)) (node (lf 12101532526851584983048) (lf 1130507970141470742) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 2040054) (lf 107759119564868) (lf 2040054) (lf 2040054)) (lf 123154362876000))) (node (node (node (lf 9463472261) (lf 1116976278525394968) (lf 9463472261) (lf 9463472261)) (node (lf 8707655931444491223180) (lf 126450683035706) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 999917328870719638) (lf 138001997692998) (lf 999917328870719638) (lf 999917328870719638)) (lf 3506485)) (node (node (lf 10805715081) (lf 963880277192015900) (lf 10805715081) (lf 10805715081)) (node (lf 103366241173668) (lf 8412724213885960978504) (lf 103366241173668) (lf 103366241173668)) (node (lf 1603336999258325028) (lf 738667311682322444) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3473785)) (node (node (lf 84122707067016) (lf 1080958476085723180) (lf 84122707067016) (lf 84122707067016)) (node (lf 15235326147) (lf 8855473106447699329120) (lf 15235326147) (lf 15235326147)) (node (lf 1657386792662138928) (lf 108862791794726) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 1035927978913873974)) (node (node (lf 55528894341157) (lf 100062672142390) (lf 55528894341157) (lf 55528894341157)) (node (lf 13826089154) (lf 138004682096666) (lf 13826089154) (lf 13826089154)) (lf 17249018049) (lf 83567984214040))) (node (node (node (lf 1368199) (lf 963864884028997660) (lf 1368199) (lf 1368199)) (node (lf 12819243183) (lf 8412616123096857378880) (lf 12819243183) (lf 12819243183)) (node (lf 12691900407449987498008) (lf 675614712641273864) (lf 12691900407449987498008) (lf 12691900407449987498008)) (lf 3490115)) (node (node (lf 945853788350218387) (lf 117653784674332) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 1107989974220161174) (lf 1026938369496236108) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 131407143297191) (lf 720657310145576980) (lf 131407143297191) (lf 131407143297191)) (lf 819738704125280280)) (node (node (lf 18143888187405) (lf 1026919677798334516) (lf 18143888187405) (lf 18143888187405)) (node (lf 1026930679425286276) (lf 1130496974085505032) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 2056403) (lf 1071950177185366058) (lf 2056403) (lf 2056403)) (lf 109960223096904)) (node (node (lf 125906229436549) (lf 100061598548022) (lf 125906229436549) (lf 125906229436549)) (node (lf 13893198023) (lf 1130512369127571492) (lf 13893198023) (lf 13893198023)) (lf 3514795) (lf 810731501850624024))) (node (node (node (lf 352267) (lf 864791188308672540) (lf 352267) (lf 352267)) (node (lf 132503030849709) (lf 1035933474257322048) (lf 132503030849709) (lf 132503030849709)) (node (lf 6376087639) (lf 8781388844198808289288) (lf 6376087639) (lf 6376087639)) (lf 3195229)) (node (node (lf 47832447000599) (lf 1117015860944044060) (lf 47832447000599) (lf 47832447000599)) (node (lf 4362592311) (lf 1035953265466703948) (lf 4362592311) (lf 4362592311)) (node (lf 66528037642313) (lf 122055857782806) (lf 66528037642313) (lf 66528037642313)) (lf 109960223064092)) (node (node (lf 35736342732817) (lf 8412616116499787612212) (lf 35736342732817) (lf 35736342732817)) (node (lf 8486430125394151096454) (lf 1130500272888872972) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16712130791) (lf 13288407110) (lf 16712130791) (lf 16712130791)) (lf 1008923973335646294)) (node (node (lf 11208532105) (lf 8412724203990356328502) (lf 11208532105) (lf 11208532105)) (node (lf 131956429406352) (lf 1130507971483648042) (lf 131956429406352) (lf 131956429406352)) (lf 3277077) (lf 8412580072309605793816)))) (node (node (node (node (lf 1335443) (lf 963853889181499416) (lf 1335443) (lf 1335443)) (node (lf 26941055131685) (lf 6040420410) (lf 26941055131685) (lf 26941055131685)) (node (lf 52232775720983) (lf 16846274670) (lf 52232775720983) (lf 52232775720983)) (lf 3195179)) (node (node (lf 113261375783046) (lf 136347495383068) (lf 113261375783046) (lf 113261375783046)) (node (lf 12148170899) (lf 1117002666804346952) (lf 12148170899) (lf 12148170899)) (node (lf 7181492323) (lf 7305793433487435923464) (lf 7181492323) (lf 7181492323)) (lf 3441009)) (node (node (lf 18143619751945) (lf 94565114003500) (lf 18143619751945) (lf 18143619751945)) (node (lf 1153027620231151776) (lf 1080987063388209242) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 110620845065368920025317422) (lf 10738139168) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 1035926879402246196)) (node (node (lf 3422871587) (lf 8412724202890844700724) (lf 3422871587) (lf 3422871587)) (node (lf 13490495625) (lf 1130525562327777302) (lf 13490495625) (lf 13490495625)) (node (lf 2056381) (lf 111057654448202) (lf 2056381) (lf 2056381)) (lf 125351439925259))) (node (node (node (lf 10000375941) (lf 8855446045267516456984) (lf 10000375941) (lf 10000375941)) (node (lf 3288719403) (lf 1026943867054456890) (lf 3288719403) (lf 3288719403)) (node (lf 9076798001593970114710) (lf 138002266128458) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3522871)) (node (node (lf 1319057) (lf 1035937872303685660) (lf 1319057) (lf 1319057)) (node (lf 103366241058964) (lf 8486529204579442917448) (lf 103366241058964) (lf 103366241058964)) (node (lf 129757741858980) (lf 792710507210866700) (lf 129757741858980) (lf 129757741858980)) (lf 3219847)) (node (node (lf 50031738724379) (lf 8486466138791496826924) (lf 50031738724379) (lf 50031738724379)) (node (lf 14161633475) (lf 9150621013826612281444) (lf 14161633475) (lf 14161633475)) (node (lf 16175177905) (lf 130853024677926) (lf 16175177905) (lf 16175177905)) (lf 117656804573242)) (node (node (lf 15369281699) (lf 864791189114060854) (lf 15369281699) (lf 15369281699)) (node (lf 5167996941) (lf 16845635616) (lf 5167996941) (lf 5167996941)) (lf 3162371) (lf 1026904284635299864))) (node (node (node (lf 79791760533807327459983364) (lf 819754091852234780) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 16040452267) (lf 9150485886046581620800) (lf 16040452267) (lf 16040452267)) (node (lf 52232909840411) (lf 675614717875765256) (lf 52232909840411) (lf 52232909840411)) (lf 3227975)) (node (node (lf 29139004497941) (lf 117654858416156) (lf 29139004497941) (lf 29139004497941)) (node (lf 34638576050203) (lf 1117010363385823308) (lf 34638576050203) (lf 34638576050203)) (node (lf 1108012517094375590) (lf 7453376399873705295892) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 83571944030232)) (node (node (lf 2214846487) (lf 7379562419573154644020) (lf 2214846487) (lf 2214846487)) (node (lf 98530627489893313900199942) (lf 1130512367248523272) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1728691) (lf 11812012080) (lf 1728691) (lf 1728691)) (lf 1008916274136809483)) (node (node (lf 10847144907794593103878) (lf 100062672289846) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 16040714439) (lf 1130496976098770982) (lf 16040714439) (lf 16040714439)) (lf 3227913) (lf 7084369463003828371480))) (node (node (node (lf 80999653353768227677749252) (lf 100061598367772) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12953460909) (lf 8486511185782886891584) (lf 12953460909) (lf 12953460909)) (node (lf 123160269340878) (lf 7305676339897124077576) (lf 123160269340878) (lf 123160269340878)) (lf 3375461)) (node (node (lf 100615582834835) (lf 1117018059967332380) (lf 100615582834835) (lf 100615582834835)) (node (lf 12886466742) (lf 1080990361923141708) (lf 12886466742) (lf 12886466742)) (node (lf 1630363545429098538) (lf 8191210135125922136086) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 6040027147)) (node (node (lf 87046200935750735069642768) (lf 963869282075770932) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1646665) (lf 1130514566540247052) (lf 1646665) (lf 1646665)) (node (lf 16577781943) (lf 852056) (lf 16577781943) (lf 16577781943)) (lf 1117010364392734806)) (node (node (lf 11812520100) (lf 8855464076158700388406) (lf 11812520100) (lf 11812520100)) (node (lf 6107619411) (lf 138000118513706) (lf 6107619411) (lf 6107619411)) (lf 3293463) (lf 900803493458673688))))))
set_option maxRecDepth 524288 in
private def p23605 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x39cc003822f16ae2fec755838517f23abe05a8043010d3ab67398007045e2d5c5fd8e611d563a7e1c48bfe845f097410b822f1cc139ce2e680550b3e166c739825d042e086c1808e61002a02bc038812f064939ce003854d0aaa138c60f8c070b3a166c5d48e730a86198a748c5111491198e5948a4b027e240a2e6c0071d36307c603824506fe198c7308e4b0b9a2dd45ef8bfb014e0f2c6e98e9f16ad374e0148e7f00c2077c2ee800d0b82196c1b045cd8cc639847258e7d06fe001c2a6855509c6307c6038e9f0b99198e1bf80070a9a15542718c07183e3a7c1178e7d1d5617362e685f1879e0ee22e6c2450ba2173405680ab16a62d445b08dd309f22c9a2e8c3c7079630c22e6ce9b0b9a2f9c5d78c311d2613e430b8a49164e17240a08ea68b9b1744749861b1cfe17345b086631d2117465d38be909f20cb45248b2706c2050433280910ba217c273fc6130c3617042e685dd0cc639fa755c007045e3a6c60f8c07048a2f7c5fd8b57079602ac05a8eab013a0ee45fe832d06c2196c33185c10b9a177430d80610006077a755cba91cfa0154182809f05820f4c0f08c011d53185c0b385c91d4f17b4048422f84ba085c11781fc9d4b02442f485ed0b8217242ee865f1cff39fc0304ea38d5a197a74cc301060a0c1c16082730c4e17042f486130122078474c4ea1845e085a74fc557073e104274ec62d04e13a6e027805117cd3a660a08ba69d2f077c74ac19704353a4e0ce81de9d230cb41b04e8f8b3e166c2ac854d05b20c9417f4e8b846a021a741c32d08460d92732c25d04352de621884868c3b0f1c1e58c0d0672302a003c261000e0c0418282cb0b36167c7418324800f307c745861d1cc2392c13080571cca0c0418282cb180e2de41838007078202fc04f4e6584c23992003c0770442029c0034e8d867230d2745c61d1cc2392c5fa4e8981962ea2743c05d000203e2314c6bf0c513a1635685fa9cf316742cd85429ce317ec719c6ad0bd918761308e331cf239c402b8c1f0b3e166c1808305013e0c1c19282cb1cf6087430e462d8b9a18b230ec61d1d07371c740ce81176605ac5c64e8182c6059c5cf461d8c3a301a73fc00506c1187673e83c1000e0f44055859d0b3607dc0f68b5116be150c5b383cf1ba614cc2648b28800f09141378e470c4e001c02680510b822e4c5cc861d0672083c27c8b9a9cfb01d403b8ba89cf701040434e7984c239c402b8c1f0b3e167411a8301060a0c1c1658e33013e39e45fa8b95180e2eac125816300ea0f040268e470156393c5ad4e79980e2f4c10f8bf49cef1af42fc4e41809a00ac054811900ba024472085dc9ceb108c07e4e738a66300a719c59f0b3602c47194e718352086a737c39906ad39b612b827f060139ae21a81089cd3090402780911c8e17b418385c905fe185c16081dc9ca339443094e6782c603e2732c59f0b3638ca731c6bf0c0939862cf859d047208ec12e8e5f8346086a72ec6bd0cb5396e12b831506013966305817e9c6b15642a6805500ae0b6471a4e57819a041a72ac5fd0d321862729c0f900ba17e4728c6bd0bb917ce30686bf0be5393e01b80869c9b1b1c348c6c10d2117be30d80910b9a17ba725c25d042d39260ce81dc9c8f09bc722c0911c87189c720c6bd0bd138fe19984bc9c7b052c0a68b8b170a38ee01f80829c730f241e28e3798720ce46204e3581320c12350c095060917562ea86a09c670c941804e318aca16b4717cdb50b1138b62aa854d03da136a715c34f082138a60e78dec9b7315946dc4e2784ca0c0231fc59d0b360bf4144854307aa14ba2ecc5d90c7d37ee6fd86409c4b38142edc5db0d85388e03581389c43040c16c4e1f81b204d270ec5650b5d37d66fa86409c370a5470cc58d1c2f0aac70ac6b10c631b043184e1387da027a2e9c6b30ba6194418545db8bb61abc2c64e1185360ae2707c301013a1212706c0d90555382e2d985909c1315942c64e07834e0092702c5710b5d380e2ed864d0619380618682c71bff193431dc6c50c7518ce319830d0ba619426fec6c31bf71b143174df985260aaa6fbc0f7058d1aae2db85948c071aac2a545d78bae180a6fac6c50d5d37ce2e9863d058d19be362866e9be337bc2b0428d8d6a18ca13ec28d04fa027a6f7c01f004212b2109c25d0425085612d821487f71b0c362869a87e30fc404b83fa87af15c417b82c486730f5c19c83bc9bdb0ba415b4de99bd237ae6f584e509e22c026f5cb0309ce2bfa6f4cafb15f213ac57b4de78b6a16626f2c6130d7a189a6f1c2eb0b4d378604b818e9bbf01641bb857d06e904c602980b7026201c2330c6610d3217f20d3c1a5034e15826eec0b7025e06326edc3e1013d37662a7855b087111fe1e9847e9baf16dc2cc4dd58aee165a6e9cdc71ba110f60498192886f10f42a88436892b12542d34dd196c2117c5b24dcf839e13126e6c439086e15f46e44dcb86660eda6e4c3d100b20e6419883769b8f124c6e2c3d30905370e02980bb073e01c21dbc3cf076d075e0eb81c50049370612f82169b7f162c25a8dbd8d621a0636086809b770f8c1f5809e9b73162c6dbc5ad1b6b1abc6d9c6c50d8536c62b4844b0b1936be2da85949b5b15ac2c64dab880e102401245458b1a15141544da984d614ea6d3c29905e60b826d2c1a904b607ca1cac35d0729) (q (ReplayFast.packedGroup 6 0x3b662f88bfc9daf092411f8c0889af135c2974ed589f230f2743c2511809394e18482728bc3012c2f0867b0c36077400480031ca5178602585e10bfe3a1a71cc3cd1c711e2e3c581e09da70bd44d74ed1978a0ce45e146079d0a181a115c1a3045519963258664845b08b410b4ecf9d820c42115c22b04313b36730817c973b2f1c5ce4ebb8aaa153475d45e78bbe179a07cc0cb01f13b2e12b83009d9301dc1064ec78a4215542a683d109b13b1617a830a9d8705ac0b48e1d05c61b1c321c6c10c8539ee02580a902be05f407c8e850c1d08c634c8620816702cc1188e7a9d831acc328425b8352096c10d4bc7978e2e3c0928b4e978f047408d8b52973b2e745e3811916c5380e29e852a8d9b15942c546419c061902359c6b50d6519c6338867d0d993af614a82aa9d730c1c75e8eb89d7f03642094e999d320c0275ec2f905ea271a75dc4db09be0f7c2954eb985ee26da75bc3d318353ad670a82a89d6709cc29885249d6315bc23a85ae9d5b0a541544eab87723092754cc25078e30b274dc391005a018274cc26504ae08ba747c29905f20b8a71dc0b11c751b0e36286c31c393a2614a82e31ba3190436286af0b151a5e6e88b508c7f099c1178265060a18fc133822f04ca38d42cf85590a9a166c16c8301064a3a2410281ff016e04bc01d86969d130f5473ac5550a9a39a626f852e9c2f0f5404f4ba3847e09045ef463f84ce08bc1328e27060a07b431f8526971301346008bfb1d1205ac73a4b8787920f1470b4b6d815e393a5b5cb89170e2dac0a58b6c970f055c0a68b8697132e245d1815116dd310e14a8c428f531ea45c6815d171d2dc67348b7116e939e65fe833917f539ce0278e4903c213445fd4e6b8d5a185a734c22504422f3a730c60f0bbf1ab42ef4e4589f22fa2719c3c70796385e5f4833917cd374e02680911ce203f2117c5f1045e305a621c2a91bf60b8a61fc6c50c8130de08e8c3a98330e2461d4bf984ba0c025dac2a9172b38542c547a982be058c5d1422f845e2e54003822f1d1e1ea412e854d183e155c5fa84f91756371c60d845f183210e420f8b0896e3087c5b84131807204c2495ce170b151ea62ac854d05b20c12117c007125608ba28fcbe909a230c2117c22f000e147c3d48bb517d1179635f85e497b339141384bb5800e307c19c8ba597ce13245f747a9983e08bc28f84cb0f520ce461f47a9983e171626884cb186d147e1178007183e147c5d384cb1769147e60f851f09f208bc22e859d0b3617122e4cdb30cfd17162898543165917061a184108a3f39f41178c1f180e09140038bdf1752013c2688bfb0672198c3d48bfd18020f1c0b3845f012217a42f585ed0b8217142e486270c0a19ac30b851f174a077416082ff060e144c1394ba5843a13445fd833917fa0f1c004800d033205141d88bcf00fa24745ba451f809e0f1c12280910bd6171433585e90b82189c7348271001a143c1da422f983e301c1228007045e0ce4331851f12562f7c6008ba917fa0f344a5c0790f52013c3318c0102ce252c0488e470bda0c1c2e482ff0c2e0b040f047a980aa028405680ab014e2eec5ab87a916e9252e3318c0108be059c03c804f043a252c04880a10156029c5ab8e4f16e9252e10e8079009e17ac2f685c50b921814335861703c2077c1608009001a1a840a283b100fa02245ba492b84ba085c10d81bb03fd147e1178663183e301c12280070a3e24ac27c8b79174e252c5f64b7980ee013c0ce8e93041e185435f861e9297307c0038c07045e147c49584f90aaa153422f893f89b62c9a495c0770cc60ce402a8bb117d230f40b3819d079a39a405080ad0156029c5e28b6116fe1ea609780370d2f0e74038451f80ee198c19c8245043a087c110851f0a6609b434b8bb117d230f40b3804f1d260f342f7478b9c66185a34bc4f90d2e1ea4027893f0f151ea61e3869700ee374c3d485c90c2e3a4c5f747a98bda02440b3891d17491a5e5c0891d17b5147e331824512560f1c27c851f0d2e172430b87a917da25260278e928f5316742cd85430f522cb4749893f88be2e9a495c221043e087419c8b7f17b2247602085cc8cc70f745bc45cd816a020a117cc1f180e091400385550a9a138c11785cd0cc6087410f891d016a17c449584f91cf62f62495c5d11d362c9c28f86970b92185c7498ba708ba2fa248ec21f043a01dc74d82450a663a44136820b164e145405a891d012205045da491d9d3617b42e486171d2639ec5e64663845e01dc0038e9b183e301c1228663174e067474986150b8a187c10784f90be22ec2331c22f000e15342aa84e3183e301c2f88e79123a198c2998c3e923b13e422e8b268b9b08bc03b80071d3615342aa84e3183e301c1228e610b9a24ac49f8221014e2fe404e891c927f01dc5b98b6d16de3a4c056815d0bdd24764a0891d1292216c27c813f07722ec2495c3c1077217422e6c5cd180e307c49f892b079a0f2c6e38c34927f01542ab854d014202ac0538b4d1b8e04bc03880131cd524ae730822f0b9a001c2a6855509c6301c60f8e9b048a166c2ab854d1b8e374c11089411256165421a894b127e11dc2238c429ba701dc5b98b6d17023aa47494bf9848a250448e89490a223a62117c0071d36307c60382451ce608bc5ef8bfb16ae0f2c0558bf916ea3a7c6e94bf99d5a) (ReplayFast.packedGroup 6 0x78405080a90156028c61d8c3705be3d541e98f490772371c5e28bc3177201643318eff05ba2e3c5e58f57858613e44db4f559e7a078405480a3015630ec61b82df01423cec7a483b91cf53d2602b8255013d39ee1ac85550a9a0e942718dc7178a2f2c5dc84f91e6d30ee6e38bbc986f371c5dd822d16dd1786602822d17090e962aa854d1cf5078679e83d903c2059479e804b186e0f0424384830832122403283a5186201643318b9b1876032c08e80fb0bf21af430585e11b8e2f140c18309181a09547a44f5384c6135a2f0cb9b049217845f443a583c230dc16f83a5075a289a605c2f10b3e166c6058dc717860c841848a0e9dff15542a682590a5e3d2426f40658782120c244816500960d641e185d11832371c29e8bc5187609640928c0d061201947308182986f078412481651e7a01d402580910bda1ab42fd8eff08ba30c433183dd1736121c0658419186e03ea7a8cf4f090e10640258f51019603ec08e8c449e47012c7914f519872198c5d04f3f82ca01d479f4f4f87ba0f8461c4eff83c2092403a8165009602442f686ad0cbe17ac35f82df1e7a117479d8487083230641af860500ea002c77f4f3b87a63cf278dc00500c13c26784835e9cf7096473441e19e7a07841ecc3d9077107860b28f3d1d2e39ec0f083cb0ba20f1c78680590cc6096c7888dc71c660b0c5e28edf181a094c7a441e19cf609440b28f3d00ea012c04885ed0d5a197c2fd81e104b62ff478d8bfb0cc60f745c984870196106407d811d17fd3c6e12d832d07a6012c24384191d3e0d7a0f0ce7b04a201d40b2804b012217b435685fb1e7a3ae40f08b9108ba30c433183dd1e362e6a5c8c04b17ce198c1ee8b91090e032c20c80fb023a2faa0f0c25100ea059402580910bda1ab430b865f0bd21af42ee83591e9e2fa428f81df03c2065c006800305820b0c10d836500ba2e6c04c84191e753d3e03a804b012217b4356865f065a3d3c015809d090e10647a8835e805717a435e85dd0096086c0d18bcd005601847a8c38917d53d3e196804b012217b4356865f09a20d9420c8487013a086c0cb85ee9e930f747a2c0c1013d3ae6128807502ca012c04885ed0d5a197c5fe8bdf1d722fec33183dd1e362e4a75cc04b065a13441b284191d430f4c2434e7b9e7a3a5c17885590a9a3014620825b17e23a842e883ad0cc60b745d08dc71d72032c1618bcb136e04fc73d4ea1980a096c5f882f11dda059403a804b012217a42f686bd0d5a177432f8ea11872198c1ee8ba11e37121c06582c30832374a750c32d1d423b761c48c449d43012c1af8061083200a40158487170a2f7404e8ea09db717b435686170bd21af42ee8c0504b62fc41788eed00963b6c12981991dc2086c0ee81110036007c16082c3020e2e8274bc16500ea012c1f08e9704b6098c26b852b17f63d347a4865f0d5a17b404882431e353a5e1f081651e8a3b7474b8f4d0cc63d2c5ef8bff172604742f0c2c30bc13d367a38f2117f53d1e1ac83c31e8d3b76121824d17c13a5e7a283e102ca01d402580910bda1ab432f86171e923d345fd8e9704be3b727a6c3e1090e10640b280750cc63d2c5ef8f3f17253d2e12f8f249d2f012c5f38bfb04be3a5a7a4c3e1090e10640258f49065a0d941af84c7071214bc12f8bfe9e930d647a3cf2117f93d161f08f4384b2380a7a0c0bd013d3cfe06582c31ba53cf622d8c1a9e7704440864f3997da31242aa854d186a138c79bc4d1149108b6129822c9e530f3c0608f2907793cd62668c4a9e6714442898e911e6304fc4804f03809630e47818c2e9e5f16a46204f2d81560f0c7524de584e637947244f2b81560f242668ea48a7b0f54295853d1e4a3cac04f805700b239d2792c21b00363c92795cc0d17fa0bc42cf859b0b3a02fc05a8bc506422dfe5bf823904423bda792c59f0b3a085c10d809f03463c92794c01d013d3c9e1ea85550a9a0994182852f0596137a792c0b504750f6e12f821b00460f6c1de4f23898e17ba790c3d50aaa153412d825f1cd13c7e1ed83b89e3b31242118ba09db3300422f8ed89dd714f460785f11dd53c6e29e8bf2985b2e8461680cb05be05221d3c3a7143d3c661dc85d09e2f2e5c5cd8f0107693c5612d8bf49dab16a476a4e3d979630b471e82df043a0524004820c973f2e7c22f8b9a9e27312422f8e369e232e841e38b9a9e1b39e41e38c049d0f3a1c7864f0f984630a419c845f18493c365fb824b18593c2e025811901f53c261c58c1c9e0b012c7824f0796fe2e1422f83b589f20ed2743c2491d0d3c1604885e90d7a17740258f03805a0e140304efb89f23bea780c24905be002c0068149075e0842752c38b00963a9277fc46702853bf619c8c3c9df7117451c4e7b823239ea07cc11901f117462e88c390786310277cc5e901213bde18482df12313bd676b824317ed394e0488bd90bd21af43138e5317ee087c5ea4e439c860242779c0910612390e72182729de30f141e48c251ddf0ce46114eed9dda093c1288be49ddb2fc41268c2c9d1b3a3461e4eeb88be3032774c5a917ed3b9e2688e929dcb13e451c45ef8bde077a768c3c707963b42771c50d045d1aa636086a90a953b4e17b8ed29383270417c8a0a9dc3012c770462b8bbe18aa770c02b00b93b7e08c80a90482178276ec4c70a5d3b6e602822b17b9))) (q (ReplayFast.packedGroup 6 0xf5460f8b8f1d6e14761ac854d0aae11c421f851c971f051c0598255060a0b2c12d800500ea012c5c98f2904962e6c0488285177217aa28ec0750196108c584851d1ba5051e0598255028e015c7a241478166096c03a804b028e0f5474380910bd61afc33583d50166096c1e9878a828f02cc12a825b000a01d402583d51d0e02442f586bf0cd6051c5fb8c1f1e520a14612414780ea012c04885eb0d7e19ac3028005171e0b7c7828149028e16a4617800b1b9630647974b8f8b523b6a4f8cc351802312419c82df1dca30f23c5c00500ea312460085f1050a30f207ccb9901f22f0a142c32d076905560b28167185102ce2ac854d0166095c18282d9050a055412b8c1f1c720f1c79485d10cc630f2142c2851ce202ca142c0b31cb61e2c1e982848f171e2c1e88c149283396c5df478b87aa307c5f180b304ae0c1416080750096093c26883b38f160242142c16702ba2f22059c0050166030414283c11e863aa413b8eee850b02cc060800500ea012c1428c290cb60f4c0ae8f43090e3bb413b84190122308c2f686630d5a2e5c2fd8e7a850b02cc060800500ea012c0b382851e863bb460f80910bd61afc302866b04ee308c02c8339184a027c1298bf709f20ed41d9800b08da051213bcc1f17ca15542a6835909a2138c3c38b27146e027c288825316522fdc13b820b12810a160598be500ea012c1e783d107aa30946118eed183e0cb426880910bda1ab432f8361071630aa059c0050ab215340b280b307820a142418f4309122e3c5eb83390cc60b747888ed3178e38cc161851b13e12f1e02d8f51188a371c2fc8bc717961af47484bd787823c625c7c3c106b23c62142c1551c7231241e583c71dfa08b20aac3c11e8502ce0b28075009605541e98f431dda02442f686ad0cbe17ec0f08beb172205541e9816500ea012c0028f431dda02442f686ad0cbe17ec0f08beb0bd21af430585dd09061224243841900b615642a68f3f1b8e02cc33182dd171e2e74769818281672f0c619812502fe3b840a68bd701662df20f0c4870832012c7a88edd03c1055673a8f431d2a059403a804b1cea3d0c7768091000a05541ac8339050a0ec416f8ed514710ec602c83638b5230040608362850b059403a804b012217ac35f866b0c3e18140028edb1c6e030416f819d1e020ec40a3820d00fa08740448b8482ab3bb400285550a9a138c116815509a21e1c5938a3705be16a42888c01050a2ca20aac5eb0d7e187c3028165000a01d476d80c105be06740a38149041a38f4063821d1716055471d8b849ceb0f547768e7507a208b273ac5550a9a0d642718e751d2b2fb42d48bf09ceb059403a804b012217b43568617013a001473a84d1146e0b7c17c85a918023a540f14e7582ca01d402580910bd61afc335861f0c0a00146248edb079e3cbc16f8f01028e306623683b097731afc335436384a6027a142c25305090c9e02580910bd21af42ee8061000617ba142c217050a027a021c043010908b661a85a9187108465ef822d16e507861ac835f06c60c9c19683bd0a3e310209ecb7b045a2fda002cf3d03c2001405080a90156196c61d825707a638d2002cf3d0b3e166c1088bb9000a098460c8300800b2ee4108825b000a3cec0f08c2318120ce47a98ef51d5204f25dcc2111e7603047a4421184222ee473a8ee29d23182c0c14e7b81963c2a73acbb91e7639c612b8e9097730844286800503c2308c5dc83391d51084679e8f3b183e3d0c1088c27983e0994180859f0b3630666e3832484233cf40f08f3b090e120c7a180050912106403a805b17ca308c6048c270cb60ce43318f4b1b8e2e8c5e3815d184a2e5c5fb813d075a032c0ce8f0b0bf217f435e86990c1618840bf813f04212ee6776813d800a3cf479d84870832078403a804b1846198c5cb8c270196058c08e8007812239c407d40059e7a3cec243841903c201d4025813d1772306460f800707963024613865b048a0e240ae8125012217a42f686bd0d5a177432f805f000a0d7a60cc3591e7a121c0f080750a9a155c131852f1c06131c6e38f1f0f5210ec7938c091dae30ac7968c24977304f479d81e11e7a01d40258c19183e0f2c5f58bb90cbe1ab42f6809102ba08bc32d4c199e760d647348c190786078473a82651d5539d61ac8e749cd315542a6823d1cd130661ac8f3b03c215542a68c190712309c1328e6898330d6479e8f3b090e106403a804b183202442f485ed0d7a1ab42ee865f1e360d7a60cc1e11e7a057473a82650cb7371c5e0413d86b23cf479d848703c201d4025854d0aae04f41dc82551b8e196c60f85d11c06092c3d480911cf6306461247a982ba1ea45e08eff85960c1273dc32d0832012c2f686ad0cbe3c22701c25b090e15342ab8bf718330c14165843a8cb70954701413d86b23cec0f08f3d00ea012c1d28c1f07963bfc5f5865f0d5a17b4048815d027a371c5e28bc104ae3ca209ec3591e760e9460f83cb00ea3bfc0258f3d17d6197c35685ed012204f40a0815d0cb61af42f183a31cf630dc01480810756226a5f5c3cb06b2121c20c804b17d60c9c19683bd0a3e30641b14eff847a3bb4748c0c11c6b38d404f4beb8796121c20c804b06be0d941c484d117d52f8629885131495293652585131499292e7488a4a977309141278be083c33cf42ac854d05e2) (q (ReplayFast.packedGroup 6 0x30a461184870cb6371c2188419172e2e740658f0b0bf217f435e86990bba186402e8e93005a131c2fd43b3800a02cc194c59f0b360a14193c31d03c10a162ac854d05a9019600483c107863aac00483c907860a141ec8064850b17c461e41e19da627020a3c009016600142cf85590a9a166c0a38e390292307c1e583c71e1a096c7468dc717ae0c8476883390cc60b7461283091381052630e8c10828f0024059802b17ee051c73c83a3078a3a5c600414787923d1c1ec8c0080570f047a5400b9e962fca004c0b3001208bc0048265060a0f5429781ed001209940598b89001608fc01583d50a5614c418083070a1a01d40258c2717da059c721402b9712002c11f800904ca0c141608301060e012c72486130d7a189c139853107aa14aa005c00904ca0c1416082f10166012c1ea8f1f171e300c00584d70596380c5fd838b028d002e5c480b3001209941ea8b8f0a5e131c78f8bfd060a0b042868075009615542a68bdf184e137c5d183b312963a02004cb890166001403a804b178e00ac12d8ef5012217ac35f86050c3e19ac0f083270016002460f8c230672309427c83b5001a083c10e822116f6022605a808880132f0c77a8bc700ea0b7c51c81490012031c065820d043a088410f83b9079e3c5c2d484f913e2198c618400b864e07845e3807500962e24059802b04b63bd404885eb0d7e19ac002800b183e0a142f88c2480170c9c0f08bc700ea012c5c480b30056096c77a80910bda1ab432f85eb0d7e19ac30f8605000a0b7c51c814900160024063820d043a088410f8329079e16a428c878b06ca106424343cf97162e145ee80450b990ca603a809707a60f3c3c58f070b52020c5c5804517b90c9e78a802a83c32f1c03a804b171202cc015825b1dea02442f586bf0c3e181413181e1064e0f542978f53098e308c7528c2a864f098c02b800500ea0b7c0a48009041a08841ea8f1f0a5e027c29e84c7016a2e0c7a98f2d16f90786131825b07aa14bc7a984c717f63a94601402b978e2e24002807500960c9c77680910bd217ac2f686bd0d7e1ab42ee86270c0a19ac30b802b03c214746118be5183e0ce46128e93076a131c19485fb9b92308228ec00504122f0c77682df14720ee428e8e4517e114765e38075000a0b7c0a4800101861d040258e491d26017416087a90222041c61641e180562f1c03a804b064e3bb404885e90d7a17740f08c23179a15542a684da83c300ac5e3807500960c9c77680910bda1ab42fd81e117e22e4428e41e180562f1c03a804b064e3bb404885e90d7a189c5c480050cca0784263868b0f53146428987a914711a2e5c48075009602442f486bd0bba30e43458dc900c230bc1c78c448ccb00ac1938005180a39e41d18eb9177d078604885e90d7a189c1d985ef0582065c7698219043a09ba015cbc700ea012c1938eed012217b435686170bd61afc30f86050bd21af42ee8b8906b200ac0f082df17ca3b9c60f41e18a9a1554271800500ea28e40a48a370012031c28c820d17163c0c10e8221008e17345c2402b8a9a0c9c2aa835909c63bb45e38b89000a01d4025802b17ca2fdc60f84d1164e17bc0cb8511043208745ec402b864e2f1c03a804b1dda02442f686ad0cbe07845f88bdf00562fac28ec5a917d900ae04e802a83c30014193854d0aaa0d642718bc700ea012c77680910bda1ab430b85e90d7a189c5c48665123a07842988bd904e6087476982190582065c0ee41e18a9a15541ac84e3000a147403a804b012217b435685fb0cbe2e240f08c491e56312a48ec359180a39cc26882f9146d19961938bc700ea012c77680910bd61afc3358b89013a0f4c48e821b0cca085a48ecc051dd21e2a28ec4d10a3a2ca2193cbc7016601d40258b73064e3b5c04885e90d7a177448e8c2317ca06747918bcd9b92308474d8c2a923b01d402580910bd61afc30f860507aa2e2400282df02920024106821d0442087c48e804b012217b435686170bd21af43138e491e460bdc759432787aa02cc1938f4b17ed0c9e5e383d5171202cc1218f4b064e300c1c98bfe978f05940ae865b02a92dce5e380b31dae2e240028075009602442f586bf0c0a187c60c8be505be0524004820d043a088410f891d96e624745e64c198bda1ab430b85e90d7a189c1ea804b1c923a4c16084c7099a149429882731da630aa5e3c35917120f547908e6917ee059474f83268ccb065c10e8664971f09747924b898166301a3d4c2f504e51a2e0138003005219945c2821d0115199603a804b012217b435686171c8e0bdc0ee460189a61aa4345451d8a222c9a193c075009602442f686ad0c2e17ac35f86050bd21af431385dd000a2f7c5fb832700c2131c00080030a4a05240ee853105e609ca0a3c35918022ff45c9832d1712108c300866506bd03e65968519165102ce059805704aa03e41e08f4481f302cc12a80f902ca1ea472d8dc702a903e6059825504b6015c0a38bc71cb60c1416082cb1e8a01d4025851d171e092c04885ed0d5a17ec1e880f8978f051c059825504b6015c0028f4517870f4c1ea8b8f17722efe2d489f097730f446114b8f87aa0f4461c451d87a22fea0a3c0b304aa001403a8359028e0bc418282c105962ee47a18c1f171e032c28e8c1b090e380c20c824b1ba52ee60a380b304aa0c1416582c1000a) (ReplayFast.packedGroup 6 0x2f620aac039006e2dac44a889b075622420a4cbf317763d345fd80ad00a23bca03dc26307aa14ac297859b0b3e0c8412d81ed03c2117c76c8eeb17920b7c03d406584b600145ab8b5900ca2d4a0a3c009000a05240048005028e002c00481f902a905a61b7843a82ab096c0028b6907662d5a0a4c1f916b9051e0fc8b6082830f7c7a9400980122eaa09ec03d1b8500266098c170012117419440b389f23122050c04f03bd021e5fe8c0d0b3e16745bf406585be0c245078065141501ee1848a0f00cb0eac5034027815e021a004cbab0012094c10d801b00f600241048065027a08ac5ea803117ca013c0058ea9183e309403a8eed04a6086c0cb8c23065a13440138b970196058c00785c30d7e17ac32e80911d06029410840658012094c10d801b00ca01ee06083d1013d019600482530436006c047800b045a0024129821700161534013855905ba028403d8064814315342aa84e301422fc45f38bed17de117c26489ee8143155c2a6843f08ba27bc4f185c51e3a30e2013c00904a6086c00d8027011f0304046c3d3013d009e0048253004e086a032c27f03c1009e00f801b0ab215342ab82d5086a043a004c5550a9a009c0048bab02ca058c0aa8c2517ca2fdc60f8b970cc613e42718c23016613440a08a48801302345d68169001201945c6408d82ca058c0aa8b9700cb198c12640279cfa01940058bab0142023c60985590a9a0b7404682df004e2fa45cd8c41009e067406582c3136e16a428c8c3d03c60f74243861b083219ec2ff80fc804f0b7c1ac85590a9a0b7404681490172009c22e8a39028e13e41618bf080f7117c5cf82c317d9009e16f8723135e26dc1d6845f028e13e41d780cb17e231247a7819d090e106479f80fd0bfa1a642e58621001e0834013807b043a020c5c2408f98261534005855509c602845d5855900ca0b7416f808f17d22e6c620851f058626d2047c0a100162eac2ac854d00ca0b74047424990ea0bdc446408f85be023c2a6855509c62f8c1618b991742051c79b408f8a9a155427189b7136a13e40474149800a2d545a78f5716d102860058bab0ab2153403282dd011a00145ab8bf717fa2f7c5c98c05009e032c16180a102920f74243841901fa17f434c861903f62f3c0cc81dc829316a460040a18aaa15345fd84e3014211744f7406597ea002c5d5836300ca05241d28ddc82932fd40058bab00ca09dc331835906c602e402a8149184a2f047878c1f09f2027c12488e9029a2dea0a4c66306b22eac1d8814907670b7c77d43b185be198c1ac80b900aa2f2c789809f049222540a68b84874b02e402a8279013d09de2a6855509c60d8c05c83a5184a2f946118c1f04ee134427c8f3114910e962a6855509c602e402a82df074a2fa46188c4109a2292c1d3c27b013d0e9616f854d0aaa138c1d284f9149217145d243a58a9a15542718bf11872312c2668a3714920eac512406597ea002c1e983d100ca3094116cf2f187901960328c2918920b7c27c8f3880cb15342aa84e308be2f0c032822d0165019616f85a900ca28da1b1c0050aaa15345aa8b5d16c22da416f84f914721a5c33184e31e6e2d7a124c0b904ea393a046c08d0492091c5f2408d811a2fda193cebb0a4d0a1634c85f6849b0f841d2422d89f2307a108c65b1851051e0a38ba082db3b5c77a8bf2829316a47464005800a2eaa0a3c4f91725028660284d117bd02361268bde805b39742ee400b87aa3d0a004c16d1765001600480a1000a002c117802b84ca0f5471a400b800a00240548940800b002405580a9001600b40158005001615542a6808d00ae09547948147183e3d1461283d1177213e461584d909922c9a0a3c0050012023412a8f290056028416f8a391e920f4c76a80050012002c050808d1e920f442aa854d0b3616740fa84bf189613642c98a35146e139c51e408d80560014004800b014215542a6808d183e17c461284f90f1a02cc1e8809f04f62cb4289893e81672f9460f85550a9a138c61184d1164d02360158209000a002400580a905be28e40598359067202342d484f913e2371c5e2408d80120284002802b05be1d04054800b01560824046809f04f609e451d8a0b0a721a9432a8653062102ce002802b05be002c51c85550a9a138c51b8519011f2fc479a8c38811b28e42aa854d07a22f0c2718a370a32019679a8bf080570024055800b015200ac016cc3b181230442d48c0e80570024051800b0152178461b813d0056096c7748c00805700240518211015230dc00585e1000a00ac01683b1045900b62aa854d06b21344271878706c500ae002800b0aaa15341e884e3045a134401585a90716311a015cb27156214441f280f88017002405580050b3e166c1ea8f4318120c9c1ea8f43001202ac0058c0905be00140508741013e098c1424009816600b4117802d00120f04059850d04ca0c04182852f0a560c1c160853100563c7c0f6808f184e01940468b8717d902360258de480cb30341e28c0e805714340158f1f17fa0f146138c00805b002405980050b3e166c0a3802d1c72052403282df1472146c6248dc706422f2c1848a0a80cb00240168ea906722f5a016c14700120f040168f5304c63c7c0328c2307863092032cf1f000a0b7c29e83a7147100b60a38009011a023c1e0804b00b601941d98ef117ca)))) (q (q (ReplayFast.packedGroup 6 0x53468f41ad82a232ca0d5c1ab035a15821bbc04f03320dda1b2c3c7065a13441b247a98ada16b23c6cdab04dd151632786510c621acc2a2478b807601c23c4c4f509e22b223c3c4eb09de139c56146c38d861aba25cc4f109721db66de858a8d7b015435e4751893a12da3a0c65709fd1c8e29b86c58baa1ada360c65b1b591afe202843a8d7b016421b414382c6032c0a145e78bce01fa01ac03501c5097612e809e800f013400346b580920092137c4a90afe158207cc23f04de03e476446ad8af61652353c28d0ca11a9617c8e248c2f185c192431f83120c7a351c49b09691a660e382b68d2f03bc15c46958a2216b2347c55b09790c7e24b83250c2e0c7a346c5910a9e12fa345c43f05511a260b7849688c311dc23046858d0a1db2172c2f505c91a1623287888d07074c15e467d8b760a242a1467b869e105a33bc2e9039e0afa33ac5b90b4d19ce14982f7058d19b620284128cd70ba42d3466985360aea333c2e90571140628885008ccb160408184388cc716ec14483248cc31ac42c6465f894e1294012465d80f201dc280465b9d820c3232cc1cf056d0b9e14a82e68c7b01e403b863c8caf1acc349465584fe0c72329c6b30b19192e1e983ef013d18f624e850288bf01e41e3845e8c7302c404f4619816a010a1b0c0bf0c3100b61b0802d00950f160268423078a198407e452987aa14a2314cdd71bce064a301c3310862180a313c4ad0ac10cf619e833b0ac1018e1c584cd00c639440504625880a1042311c29b056d188673b8e588c3f015404f45418a8214fc2d3461d8052017230dc0bd07e60fd429f84948c33124c0c9461784ae023a309c0cd021d065e014814d032d18261328dda8c0b39840bf460387ba0c822fec29505c117ee0a880e28bf30f4419045f7855218c4327830a8beb0f441f945ef84ca14aa2f6c095060117ae0118356850b0a141be45e9875a18ba053c3d1014d08de24d8dbe846708dc2d282328bc7007c06982b903b11786132809e8bbb177c02e403f807e022a2e8c0bf031d173e22e830c866b0cdc19a85608b9b18ec31745cb8b6616622e3c0bf07e50dd6232814485b704641ba42d385a6154c16d45c5809e17ba2e1c56b1d1116fe0b18ec280a3014473f454b82be39021e2c3c51d0501860af8ede8097012c030405d80960172031c04b00c5017e025805e828701d40a141dd809e0772107c077041d051603a814486c301441b0407f80e601fa1afc05106bd0d96028836481fb013407e40fb809a03ea040c073010114f635a86028a3f1ad4346451d8d6a18f228dc6b50d0513e6360862286f71ab41bd44d78d5a19ca237c6ad0be9117e35e8ef886ef1af41bb445d8caa194a21fc6550c71100e32a8624865f19f419743d98cfa19d21e7c67d0cd10f26351869487831a8c34743b58d46199a1d9c6a30d090eb636283ac87631b1434443af8c9619621d1c69907450e9635f83a486f31afc1bc43ad8d4e152a1d2c67708dd0e8e3368402865f195c197400f8b9e003a1bec5cb001d0dee2e3800e86f3170c00743778b7e003a0cbc0a90096065a1bac0cb009a399a1b1c5770b2107ce02b81f2865301641bb410d80aa0432087c055021d01c6029807082170154085410980aa0422193c05906f10c8e02c837a864301641ba40278746009a18dc5771c150b7e02b8da4800b00145b24277800a2d8a126c00516c108c60028b5e845b00145ac422b800a2d4a108c005169d08360028b4c83f300145a841e3800a2d720f0c00516cd077e1328e16832f3b3402e416d80aa04ac72b4155819a041e02a81068293033406a8412828f16d40a0c5790b2103e6314861e816700dc0578084814f01641be409184621822043c3230b460c6a013c00904ae0c1400482570602009c13f8e4a804f019400482570a9a156416c83010aaa021c0138bab0122198c12684e3183e0a240538a4d027e3ccc48240919756095c18082570aaa153414481fb064e136c60f809108be029e07c8513164d02465f68c0117022f6c62382470446132c5bc40878172393c7368008804f00242a6855905b2396c2aa80270cc609342718c1f175613e45ef8bbb16ea2fec0a684d111ce0eac46740279756002412b854d060215540138289064e136c60f851101f1009e22f800b004d01ee03980a7044a00c403f402781663002004cbab1826009c004825b0b3e167403d808700ca07dc11a8c171b8e0b7c6038c1b08be246c10f8bd2810f3c54004407b801207e4032c00516b5009e609859b0b3e051c190800904b600140328b61178a021c01b825b0b3e167401381f7046901962cd859f028e0c84004859d00ca01ec05d8091073a0f442a183f4812300240a3859b0b3e0c84032807b02820b7c0aa80bb04b605b42ce85d1012207dc74540d781fe035a048c2df02ca096c73e85550a9a07dc26c81970122167c2ce823918222f2c5b88ef6828305942cd859f0642096c0b68e7d0b3a2fcc6028bbb078e02b418481f70a86300c29987511ca502465f0809080f700240a3859b0b3e0c84032816504b605b473e859d04c605041ea852b0a5e14c403d814905be05540f681f703c208d40cb81df004e024604881e3177a029c5b741e3815a02945bb41df87860eb4605419780a23052048c0910bd21af42f18197177a2f445bb814d0062088c03f419796e2) (q (ReplayFast.packedGroup 6 0x365e53a846314f931f62238b0e931b21cc236898c851b0a3428d82ad18fa12da6cac3430ed9364e6de85889a07011c1ab4cd5894e06fc25f4cb38a0a2d5a651c57d0ac1327e51b875098fb0d0c57ac0d9082923de57a88d508d223da57ac46d08d62bd2248c2f718fa1244245830d16f6381263ec2f71b5a3024357848d1b663812624c98315db11a423588cc94cb2614454ca6508da22a24c2c46908d6228a4c1caed08da23ba435c985130611b4435498588d211ac432486d930a11b44364c478a3213f472687a88ba7174c2c54c458a0a0d022fbc2f70bed1db63b68b5c8777118c474434186820eea2d5c5190ada16aa330c2930d521982621c4750b55134e1ae84ef088e134c2c643b187621aba269c6b70782134a620c49f0a322faa61ec289063928de51b82ae987715fc16c4c398af2382a611cc231b5930de1498eb50b1930d62d986ac874f0a2c1d34c298ace30a2619c189092d30c614982a889fb127c28c84fc808301040424b6589ce2d925f9c2f717e530be11a823903922e9a616c207016608ea615c5190b5930a6273858a8b9f173c3674c27839608d2612c3910eb9308e1498eb498433af415582931365307e0bc81731071306e2be84e297d30bac5f44c19827e22f2270c4e10b19305e27884f512f5305627884f511852ede5db88aa9827039c0124c1182f21f0a607c17318112b3e27884f3159d303632286538aca194a360c2f30d811d961c88764981705e4604c2f70d81301e2da85a6980b102c0124c039d9e1632600c57105ee16b25ffc1ed09b92eae24f856717552ff66fd85fc97f73af470a86cc86830d0471f4be597ca1b225fbc4f70b112fd628984eb1c612fce3198df897e315b428985aa97df15e421a44e189c21ac2028c05102712fb6361858c97d70d74269453d8a7a1a4c2814a4785ea291a5f4c27f04752f9e2888e3097672ecc6d641d583aa130a5f2c6b30d992f8e28987a88a4f13342934be185ea310a5edc1cb09892f0e46284f111852efe0e5823a976f05d43fb46f787221bda32bc6570a012ec61cd820096cf14444f846a58ae21a922f1c0cd0bc50b6e05482da8bf7139c5b343c58ada2f0a0b5c16b0789031e06385fa871f2efc1c7478989ce1e22230c3ff08c11a5e1748696975f13943514ba985ee38125d3c0b501090f6e03a807917620ce45d780771752096c5d383db176e15542a68bda97bf1d0c5eec07500ee0b9a5edc4d109c61a125ebc0d9055d2b0e561841097ab15fc16c8bd18aba137a001c0ab0005014608686130275000e0018050835b2f440d68d06959713cc27684f7167d2b1e2898511158d2afe27284f309e22b2a310cac50f0e2afa051c029014517e62b083350bcf12ac01245278aca38bc2d54215866217e20d4c1a90429028e05185e700b90b6e0b181190c420b6a0d0c1a103e51496292809d0a4d2f4e0c78b5f03192d9e2b3849b16ce162a5d5cbab0b15176e2ed85aa800f057c056800697a3055c0a58cb0979f1bec2338774979b036420b4bcb84d60c42302c0a90c0917762ee860e8bf700bc2fd4bc98aa2104a302c1190c0a01725e3c6b70b1d2f161058da69787144c2694bc18a260bdc3d44b9b8ad216321c6c387071a327a1c8c059173601640298c8f19260e1c64b438f871e364c1c98d94871f0e3c1c88d98977f0e141c583891b2d2ef600c801105da03ca2e2c19d0b892526123894897771b0c3664381994e0e046514bb9844631f2013c02704992ece3588bad8c6237e25d5c3ad0d5d2e9625184be9747156c2a7843a974311ac3834b9f8afa1afa270c631055d1376270854f09b92e6e5cd8393173b0e246bb4b9b9ae60e2c6bf4b998232333a5cbc5650b552e4e17a8e1c972318c4154402d893612ca006c093022206545c24003801a000c0164b8f8a0a12f25c2c05500a62e125c6c0f71a0517de14985f68c5715e435f45e98bd20aa2138c62b04e12e2e17882dc8d7f016402a86be97132e2402a8059086e015c6be8d7519ee34ec21085970aee1dec2668d809713026c2414b879926046c62d4b85970a2e1c628805500a6044c62d4b8780aa2e140298c6a970b2e1408c811f19992e1666a811519c52e0e08c8d20970301646ba46ab8132015c02a82d30af61aac1804b7f85ee38145bec30b16f711743674b7980b201540298cf3191e046468e4b7780ae015414d82d896eb016402b81658946137a028c051014102be0b181651c0100de01b80af00e12dce00b801d00462dc66d5841496df098477f40fd82c6032c07e4b6b819e005414e80f2825704ac0844b698cb6163a5b3c6b10d0212ca5b2c5670b112d8e2028b618b0215825afc5bd1bc5029e05383a096bb12742594b5b868a13d42594b598aca16225abc4a309792d562c0843486a70a7c07482bc86970d2c1a9802496a701bc09b4b5185ee0c325a7c31d04ce14da345c68b0d0d2d360e38232964f071c15f4ac9869e0e820cbc15d032d2b0e2a88594949b06241924a4b80de04e2524cdb30b5928e61fe85c0946f0ecc31a4a0b8526037c15541698afa05a24f8c2f91b71270635886311d5926d624e84b48aeb15d46fb494b893a082c1d585028c8f175429a43c98792191a2ecc56b0bb125066f986c88bb30b1c2c685d90d7524fe2b5829905561734163491d8ad60a641798e0092370d3c31243c79982) (ReplayFast.packedGroup 6 0x1e6c61287930936139c25a867f076636cc35b8e1d083e2d92612cef918492fd602b80550aba153c16c452d80ae015416982f100a6081477f84190d561e6c04d8289090a1e64263809b01320164298851317ea14b420f84211b393c0e14a83ac9e0318c414a8ddd07592f5602c805700aa2f5277fc05900aa3bfc679478387fe1e0a77fc0550832026c67a841d090a33da355c6ab171211c402c86bd0eee108c20f8d728d572e24238809900b2015435587331dfe10dc6eb87770e9a0c0c20e82f719f93bfe02c805519e53bf628385bb0506150a77dc08504753be61a78b8e96ef15fc5bb4ef784ce0c7277ac05900ae13725abc505069e2d5a779c1ab04353b3e0898ece9de30ba43314d4b8a12352a095c0cd02551e36011878c815f0574057431f8b7a0c7a767c15f1d9d3bbe01c80708d330bb434c4eed897a33541a54e17817e385a775c505097d196e32d858a9c1b0a5466ec0df1c31277e443846d13bd1a9e3538ca496eb0a8c150857f16ea128c1b4834b1c1a3572650ccdd1926045467a46c38d862d621c1c38f19420e0c6544ba3820a2e8a21cc10508760ca421c4ee99afa108c6b94ee781fe0b62772c1f705b13b8e2518ee18afe07b46fb4edf894a0d3425e495989de256276ec5051db70d5471c4e5b9cb6002276cc55b08210b5e16c82d703d20c0276bc471092d1f7617a87dc9d1b1604081843a9ab715fc26f4d4b894e070c25f4c478a46086a1dcc3b9001109be14d826e8c7f3a3449c45f38756311a071c5f301c508b631f822c9a5f087c1854d2b869a2dca510cd2b146611945104d2b88c611a450f4cbd9a9e356c1108cc09973168c2a14cb5996a352c65e82231a5d32d665a821f044a32e265accb5044234aa486c2f705ea243276ac22d0c7e0022769c253042d1f6675287d89da3068c10c4e818272040c1824b1b961a3a0458d4c6d866600925cccc6d19ae2e6462a4ecf818a03ea766c283047531b66368c5d023e3392636c113022a31b26b1c3bd0011352608482d88c6718cc15443dd84ca14ba194c3dd065101866948ca91ac634140308d488ce715c43394ca585ea0c325b0c29b16c10e0e1c18ca4800f032c00345cd986217343394db79b6e150a761c57f1aba15824e5cec3139526ae17a89aa9c2b0cc46d1480190023852759c2d901aa15826d1c29d053e00926aec2a11ab9368602b80991d6516a66d18d8d0b5236826dbc3d507e5357615180249a4315946db45db8aca176a508cd3b192a357467b80611a41272e50882f913952ce61a982bd053a00923d4c581081a0a8c2b045b18b621ea4595847316713b2608182d28147324c0518cc0937730044dd85ac9cb335a46ad83091a3d20b672c882d08ee2082761c2f713770bd44dd4ebb8a3a1b2275cc0cf01a215824f4c56513d13ade15182d493630a5414989b09d6b270436640d381a610ea759c05506020b4a5f2cbe5172d292e0818a4a9d57365420b45c18ad61702754c55f08213a962be84da9d3f119454f4107820e10ea74dc9c70ff603dc539496f92e611944b74e97893a2d6a74ac4e709e2269a701c4771c05357e4cd8465131526666918d5f061235b24c4c98908ca2662749c5b50d5920de41b846510393a4604a83029d1b11944a14e8b836207f2744c331064d26a64d484f312f93a1e102878b03fd3a0e2748b48971715bc5c54e8187562b7a73fc47117512e460db8b909cfb39a415b4e7b85ee0c2a73cc5110e462d625f5c3430bf5100e2878bea8453100c11449e98ade15c44f44e7796f616b273ac2f70b9e3002739c5771b5d39c604b84869cdb20e42258b0e9c93110c228882292bf13d44af4dc38afa15842f3c4a90bcd30f62558e4897db370c0124b8b8cde36cc1ff8477084e16bc07a8b8a8ce319c42134bc78aca2fb2329cbc7096918d62dd8c3c8bd33ac432986c88b8306dc2f483fd036e0a4c15486350766170425b468b8d161d4240fc44308a2207a734c1bd039a00921b4c57f03da12a41b484de9c4316047104dbd88ca2bea5e3c3b3178d19862b58660949316246de89b48d37292434d4e6788ca2b522f4c2930bd10a361fe828c9cbb11cc23a8b0a9cb311cc23a881e8d0f127427f440388061a1a72bcddd0d511a9e35382aa9ca710e421d83dd090538ce2b48e329b6f36dc2c64e51817e06523b1c3910ec5393e0e784c09c9b1444600453784d614da724c1e709bd391e0fb83a09c8b128c2604e3f8afe38fa721c5051749390628284c49c7f0dbc26f4e3d8a2214d271dc03d040138e60e884c48e831d042c54e37852615ac1624e3582da3732719c49f0a1e134a718c3910db91f6619084dc8d1f10442d0868e8fab1f543ec844b13211f5622884430fa938be27b89789c4b20dc2228b0c90031144221844d1001385670a844b08a62a8a70ac805088e2082706c1d10981382e2328b1e9c0714445cb4e018afe07b425184da9bbb0ff42a48ddc96fb2df42d646478d6e13dc3234dfb88ee2e5a6fbc4df09b60f7c1904df398020bdc5be4de581b238626f1c1f709b937767068414976b06c45da4ddb836e13c45c8c56517212fbe2028bee9583376c27884f71581376e5a084f5159936fe0df8daa97231b346df86b10a8e2e421ddcddb08d60eea6edcaf108da23ca6e9c0df02e62fca6e1c57f095615826dcc9f708c627b26d2cdab0821))) (q (q (ReplayFast.packedGroup 6 0x5bc0af83070912060c307860b1d0a16f424b83d300a61cfc043808d0c1208f46e5804d090e106407d80cb1a1a117c689473f87a60e7c387c28907e91bb669b82c31ac915ee2bd85968db322ec23988b88d971b2c0bd81790f711b2e3fa817511491b16282867c809f013402782c889ab139c26a45b3819a042a138c103027102ae2d98939015624dc27884eb126624d42518271098206c438742718b6624e4055893709e21bb449940d385aa0b6410282fd050e187a055c6c50b6624e4069892d0ad21b6448486cb125213d42778933126a14142518e43036230dc4888edf1dc1012e055827100951c3e2d9893901a624b436c89090d8a15a45e684e08d8b034c49685b31272110c498844b0f92111c494870f07d224dc27884eb126624d4251834f0cf6130420880ed1b7d034e2d9893901a6153c2be893509ce13bc275893312523be449b40d38b6624e4069892909ea13bc27b8933126a24dc65985051c8633540e886c50e1e114c3e4834d182619b2362c0d30db224242d98939125213dc49b84f5126613bc49a85651c8606c439884e081a716cc49c86c5126e13ac49a836f09e224cc25184df01a6391c26040d38e7e16742d989390d8a24dc275893506de13c449984a3187a1c3c1a5840d01a51cfe2d989390d8a24dc275893506de13c449984a309be1c3c77684bf081a07dc03280d381a61582362c5b312721b1449a84e7123624ca362c70f0d8a14842918e128d8b0dbc39f855b09ba07ac21a83ed0e1e027c23e86c5125d1cfe1b785b312721b6448484d909be14340ed81ed12220a4c2b28405086a10ec23880f5172e3aec164473b80920762398c0d90cd91bee29084da8b6716642d989370df624a427687308df716cc49b8dd50b2e24d42a884e508220d3c49945798af2165a36cc6d91272164c49986fb0b6624dc27287319baa24d237dc6d90b3224e22c9c1cf0b260adc2d285a30d19164e2a9855d0b26168425f46d98db21bec49984f109ea24dc36589288bd3110c2f4472789ba0e7410246fb839e128c2608e43126e1bb627b834f12511b6636c89348dc7073c25182b70b4a12fa36dc4a906e2137a36cc4e709de13ac4998929126e073c282834f09891b2e42a83e908d624c2362c46312611aae28986a3085a1a04178869d169d180e1788ef68ba70f0436545cd85d2188a2e4c2e90ac7073c311452783da07fa242c2890b76390c2a183d50a5e098c0ff448391961194471443d881a10ea216cbe30b922eba1e5c5710b990f0e2b889411c090e86217842d0355023605d805301190d7e1e1832d06bd0c461cc860284a334e41618d6882fb15a470d41358a1a3bd204dcbad0d8d000e0018b890af21b12001c527003a174c293843d003a000c26784510886015402984830e2e1b8437d813502f20e8406c8bf30ef615fc397400d9bfa3af2001c003001a2e24267400d8a4e000c006801d0132016402b8471013605f42bd85770af20c0c296877b05ee360c6a184cd1b1905f635e877e813711d400e400d803a1d545c485790135000e293800d000611c400e86bd013711d43a5400d803a118c001801d01360034188817d0ac6149c02a805304a21cc2188c4730dc500362b1801d0136163435d845d0a4e015c029817b0622099c00680d91d1613820bec5810d89026e0018471003a016402a8475086e1c5a001c01d0a4e026c0be8419000612141e585d388d21d221e5c2c10ac6163435d845d00ae015402983cb061a0c2c0b7826714210f2e02b805505e20b4a001c01d08d61bb400e856308d6000c293805500a610f4377813505263792128c293087a387c70c417d8a4e05f41288727178e0be439d425182fa158c2c686af1b662f1c5d482f50e4905f629385810e962f1c17a873e8007007429385630136024c02c805700a606542e9839104a205f42c0874b090a000a0bec251003a149c2e98bc70126065402b8b79079615f468f817b0e9e05f469c43cb8e960bdc39742518a4e174c0498195013601540298419090a33dc5c18c9480072f1c2ed825102f6345c6938c6f18060f2c0be80028ba7149c36d8bc705ea1b62293c6ab0906174c00e84430a4d1aae2e9874d0d56176c28680570ba61614241858300b213723a6c6ab0ba6015c02a82d305e22f1a1d0c3910eb2016402983a107221d641a1834f0bf61de2399c5fb0dc91c6614a82e28d57007424186aa8a4f11a43b3417d89a2149a054c0a902fa398402f46c5803a1aae23a84730ee9194e23a86e08ba7375c267452d88ea1cba267cba10039120e04d84830d790076355879b003a1ddc26787950a5a1e64275851317ca11c435e452d8a5a1ccc00e87770b021afa296c05700a60814144874d04ce00743bb86bd08e22dfa267c01d173e1dda1d9c6c50b15007600e879507662f5439943b39dfe106404d8485099e0b0c1d944cf80ae00743ca805909ba143477f84190d561e6c04d84851a42107c2108b8087673bfc02c80571a6e108c69d401d8d561e6c1d98733003a133c38c82930f062eac3cb44cf803a3bfc355879b00b2015c02982030362073c69e8d770f2610842678652803b1aac3cd84ef0eba139c3c98419098e014c00e834f014d0ece355879b0ad2015c02a8053040a0b4c13382f10a5a1d341d9879909d6174a1d9cbf500ae015416982f100a6080c0d88eff0d56) (ReplayFast.packedGroup 6 0x55c747820f012205122ecc2f9053203dc22585d88e9f082c0ab474d8aa238aa3a5c55d0a9e0b523a0c50903962e92122c0ad0489195632a82f705f21faa110c2211a9a088c6984221844a088469646b585d23842310c6210f122afc5684245848a3a9a303c33116e5171619a86b4828701dc2e240fd81fa181c0a1428b851602ec10345b188ce2b8a26ac5ad0aca16c2154c50705020aa21d8cc290762135239fca4715111cee39d89c505f2283239dc2f705ea26ca387c90d121e0be448c46a78342081a338cd1f18d6047467146658062346a26ac49b09a9196e4178465102919563ee87de8c5b02ec777461d85ee26aa30bc9d508da21f2308ce69057518364e6846d10f1182e4c28a548c0b101465145f9873212f22f5c1ed040917960e78ba4835b36b46fa8da680f706b403d45df839e390a2eec55f082502060408ba88a8f0d0c312453b8502150a08ac11519b5135e14a86a6890b1414242446f8aa62f4222fc14d02fd115e175865488ab07b426f855d05a910ce0f6828103fd04060738101026d100e27a8569077f364c5ae43b392a628ac61189ac83ab14241aa81d485530bb40e38234852f0bd473b8ca481bb0a5c06e82aa833f02dc3c541998332067c15443a18ad62e5461843898a8e0aa21bbc56b0cb509ee13d81e904090d962918e1686bf148c2a1432d8afe0b72191cd3d19f20b0c6b64313893e143c275874086230b647598b6302110b9e00a85ea859f204c23687bc855b13b4201425f880a3a3210dc56f0ce216ba10ac465118d084e6b183330011065e2028664830b15943b641818cda057e023841082af0be414c82e082a30f842f741218afa30f436d8024823f097c10d411387a20c8a062c345096502065bd8b5080ff02fc24b407b995a334c0a68cd680bf055c0a88d08809b0ecc29d4001814a0134040800100632e1c092811919e900be0178125023233ba017cc590236322a000c16f014a01346e5805f00f63b540b780a5009a056c0178081060e12240c2860f0c1a17946e5805f018a000408985bd092e0f4c30585df006203643358b5f00fe04e43d887ad0f5e0a54156862f0f8630fc10582e7032e320463f8387190501fe0898b5f0b7a19ac0b780a5009a00bc040805f00f6011c09c808701e6007c109407b8b7a030424b805d87a61c3a018c03101821c3a018c03100fe087403d8073023e01740908c651912321c0d480cb065a0ddc63c411380be05bc089411f99de31641c48cec822716f424b85a507a6167422f83248053119442c4001800202940ad83070912061401485dc800316f40b7802f092e017c10a84191b920cc41e98ddf018a0c1c244815b014a061430685e50c1e135c7428081081e013408984570002030c07380cf023e057c07d411f842215842518c5f09ea1efa000c16f042a0cc41e98ddf00b2011c0528025023e057c000411f8662016402380251b920f4c6ef82110bf204e45b54001883203ec00080cb00fe07e41d081a718c6088c630411398ba31a40af80c7819603ea062c0a502b6017c040816f009a04e43da405f860e12240ad80a5030a183c2ef808102de01341bf834f0732017c09c8489060e061430784d706fe03141f487bf0f8a13c46eb87c6818b317c6548455194d02a675c80f280bb00c402e408182de00bc0ad80a5009a0c1c2448081030a183c3068ea30bbe17946e585bd092e02a4043805504f2023a054c5bd0152125c066831100aa103c02380c505d20bac18980f3059e10cc06382fd04ca09843098113083200940d3861d0242047c63a4121806201ec5dc807e823f31c463b836518e5031e2de849700aa0f4c04f8e811ce103162de8617092d02a62cf8dcb00122dbc0138324810316f40b7849709120444054812500ca372c066810908320c441e98047014a05bc18380f305d2319c6478c91064a05740408180815305bc2de8497019a04440848dcb08320c441e98047014a0c1c244827701e60ba46b983251af60204687815d030102063078ea308be0dfc1af402f814a01340b7813b010200bc090862d173100be052804d02b602042448307018a00bc0b7813b030a183c23780c70c5a315a017c489060e0294040802f02b6047c2ee8184810305bc052804d0276056c04083bf00520c1c302862d199e332c092815d015118160af811901510efe336862d18aa1cec626811b18a60e643da40818cda0dfc10a80a5009a056c18384890c2205740c0860d0bca181462980290102372c1df8cde8c0b02940ad804d0cda05bc09d86050c5a1cea302c0a5009a19b4308815d014a056c2448029071201340b7813b0c5a1814667473b98aa313408d84210f7118b6336841308120422308c37f042a313c668838919a5150619b8356886706ac10942cf859e10cc028445f8a8203041fa445588421152171c3990429017e014805e81ab035408742a585320b8a139c90b1d7a24820cdcb850da1060e0248025069a1cea07cc2cb010d013605d804c81c7066c10f80f8818b031407141138046008413940e382be044c0ab802f01c6060a139c2a50669023643f846510f501362de816f027a0444183848908be05740c186110c5a125c046866d025a01341cf83d300a60c1c1fa85310512021c12e8ceb19d208fc139445f827a0234336812d02220134670408d8b7a05bc7508496809b)) (q (ReplayFast.packedGroup 6 0x329448e864f0ca21936321851d05c20b12325c2990d8e1b24321851d058a0b84163462b843a106401782db019e026c05782ed12dd090617685a30b4a139c277897b12ee072c1408e410a8603ee6a586190bc102be2b582f3053224fc155892b0c5e18c431d8c3f0c9e38dc152830d0616090405780cb023602b407d82e10bfe0f5e2758e9c8137033c2d18119028e0f1c16d82ed0b4a0874398862b0cda1014312893908e20bdc70e8bbb0d8e18c404d84f709e20f5c48d8c2112ad0f5e6fc895081370bdc2388e1d0d9e1174364851d0d8e18c45bf82671776106404d83d707d2150c32589510a462562315c95d17e637e40b7862f092e36cc73f409b92b6026c5d440cf85b60bb408c8147019e1934238862b0e620034445846713e919362d1849702de1cc426b862b929e119c42f43c78c561af4238811905b619b402a805305da03645de83c7027205bc04043c78e4a1c4c006873887330c3476086cc85bb0bd426b830d0c9a36cc70e898c85af1ebc23387d6823304642c082ed05d636840c0866d044203cc6ae80cd05ad046617682eb0b3e040c2c081810cda189435f8a810f522d8c07981191ab90b6e17582498492229c23288a28493119c2368a6282330cc412f40cf935e119c43a40a381460922052c1bb03920092051c2f5019d00be01781110b46087433689cd0c4a124c30c80a5025a343c68f8cc1029a028a052cd0f0c4a186466085a3139a124c0888489083233d40638e850c1e029468f40cf85f221da017c2ed005e0604336862501e60334067861901fa32c40ad8d06819f0bb4017866d019e060407980cd01fb371c3e340cf8c4a18641e3402f85da0bac017886110c6033c0a38872819f168c5b2406180fe063424b402f8b462da4238802f05e201845e38141113d01865b48471019e2c7c33685a305d6167c176802f0bda0634180826104ca095c04c82ff0b020b045fc85a50442101420881811aba04f430c80f30ac208cc0668ba309760e640a0854300c2231447f84f3120d033e175859f05da00bc180825705fe2fe42028411030219b41a1861901b203cc11987a9115e06c425d8c9f115500be5b484710b460bac17687b309122dac2028411030219b409e80d9177a03cc06680cf005e3af4317843f0c6236cc61f86bb0c9e382407e8147116503f617a8ba90e32329464c82db19f900be20c888d005e349468380fd19c900be0178c99023233f2017c30905ee00bc43a808f0b02095416e4b6b89262da62d1859f0b4a01fc5e9849681fb0bdc07e47c7880a373420847b38f62051c3d987c716cb23cc58f8b5f82de3b5a1d8c56707612d165a288f6969f11a47054b4985e60a924d4cc1713512d162d18140967b05e46524a818aba0b5a4d9cc0d0e3123ce4d98e0887af0a4c17b867316fe0c341eb82ab1d9e02b41208e9d0bfd05d60ba8a8111e605cc41e400d801a2e4a58fc2f5178d1c6617a8718960b154c2ac855f1de52b2e60a88fc85c30a9417080c71caa25220d5c55d0aa615642af81ab04b6047c26d442587fe11dc212415d81ce03b401240a582ba02920efc0bf03bd0f1627283c4924305ec490456f8ade310a544c18902751b6e2de8c328a9b15f436d44df8a0e2a220c0c40503010ce62a685550a4a137c1ef83390bde0022015c0bf00552afe1518eb289a715a4269481f903e38922f1c0130bc52a261758ecc94ab2a8423a8aac81631a9c10240438162010a22fc3990be9058e0228e06814b029422f40c782c6031a314c62900a11fee1988e6e82eb1fec0ba817b115d1fee60887fa948f03bc3364921994a3b044904a378a1a3802515c51d0589174e2e98efc942303b41a884148293052408440d581aa184c20947238692104229cc7230b150fee2d683fb0a7110d61b7857d08692836289856d0d3527360cb89c58cda101449c8410938305cc6d889b39d8232924d5c3e7090d254e28482eb04fe309a4a0c941169214645a549418a22144c5a345e1823e08ca2e9c3d505d618d433180bf0bc10f1624d8bf10ba60f12335c5bd0cd51a6e34d8534927338d424b4107887603340834937946e2eba499cd1519ce046463d493184c207ca496c2b70aa61652494cdff0589246614c86a88a3f147c1e24389836e1a0431883890969123617a8e09178e1aec246891892431144704491988ba3292488c9c11c11243e2268e08921b1d2c26d490b85ea3ac2484c28706490d2e2ae82a305420d2c5c7487980b238523fac33d06411fae2888686825f04bc169461181a230120c3c1871c4513fe07784130abe101c2048610879313fc1e482e08fbf0a6c1378bec8fbb197c0e984c28f930bb40e98b388c43188456587c909ea13bc59e47c995962d142578acb1d0508a611484b48f7b0bcc0b983768f5b10142038ee08f373bb466a865f069638e23cccc311bfa30023cbc4c1098a15742d282bc8f2b0ba42e680451c2103ae14d80eb05751e4e0b98b688f130dbc5ff4783853638823bdc4531afd1a0e17686828eef0bb40e386228eeb238c2368ae0886b101421a42218042005c079421f844232fc65b821f19750c762d085a506391d9e72e8b1e848f118c2338482822f328408b8ccd0246316a08bc11d022e31420a1c247028519c601886708ebb0a4c66e44c38a12130a3aac34d0821083e7338b04828b0b1c20f8e048123) (ReplayFast.packedGroup 6 0x1ba436986d51c6214b46ed86e4809b004400c8003003603cc049871f003a09fc04186eb0e221c1c39080df009a32aa00dc71f003a0a24001805900ae015400d86b50cee199c237805f0dd61eac3bf87390f462e1407b8195062a1f1c680405f8e3e0074174801b057e015c02c866708de06c433b86b50f5e0d8402f83151ada1f1c39a82370e6d017e38f801d04fe000c1338b8503361b4c37286e7093608a402f815b19b1006e00e805700aa006c2e482d30b9a2ddc17881b100fa1c7c00e82890f561e8c21687a680fb006c00e805700aa0b4c38f85cd03620c5c18a8b770b92000c174828900a60d8433886e90dca1aac373401b8006004400e80930e3e09fc041805500361bac38887070efe1ce407b8caf009b01f43b8401b8006007438f828904ce1ebc00d86dd01321ba429686e5009a13c437381350a71026600186dd0e3e0074144805700aa014c22586710e5e1df418a852d0ef213c4191401b8f5e163435c85d70ca6000c008801d01261c7c13f808300361b44370801d00aa33d466082c3062a056c68f401b81b21c7c02a80530ce2007402b816f062a094409340038006006c29687648037000c38f801d04fe015c02982030022006c0ec805500a602640778132813300740c484ce8007007434b80030e3e007402b80530022006c13f81d90405000e38f8099003a016402b805500a60a2409c86f7062a000c169852d02ca0e443b1872b0ec213ac191409980ae014c04c4361839e007414487330e5a0d84399c4e709e21e92396c01d0512073c3d0471f80ae014c10246dd8dba114c22386e08dbb1b7422587588ddf177415c46d78dde0af229cc6eb0dae14e4374471b88ea35f238bc5dd05791bde00e805500a6062409c46f3979236ba377c55f08291bb66c88d47099a362236fc2f31a5e369a314cebf1bf1159e2b38cfe8a5b01640298ac8886f14241a78bda86c313ac3ce419589e213943d3404d89d6013204cc1cf0405007631481950a5a007437583610dc202646d086d688431b7c23686d086c318945cf891b06861ccc373419580b210840ca825f179d06560ca84210dda014c02a81390f0205bc06c86f306c22fcc397436180b201541b084368ddb14b43c080ef0e2e246c3128b9f0e360d0c2fd871e8843014c02a813900b20d8437684211dd11bb602c805519e633d420e8cf688430164210841f06c235d2329c6ef08da1cb20cac05300aa04e43c0801d01de1c840b780d90de636845f9873881331bcc04c82c105ee0c0c0ca411780aa014c08b46298222024c0c6805500a619c2296c3910dee11b43ab42c3832a016402b86ed0586108469c419580aa065467884211ad100766d0801c832b016402b80550fad007637980990126015c02a80530606379c2bc801d171214b43148653032a05ec49986650586338a314c5790126014c31447d78dda33ea29cc56b0a711f1e178805700aa0c8a3d9c50f0a691d262b38cfc8de71bcc23687488f5f15a42b5872e8f03014c02a81368d2f03bc2ee86968e6311b444b472588d2284a347c34f0d1e16421e5c0f707951c6675c840f02c51c4e12d82348d7f2b045a18acf16951946450813f14a5159e2b38423083e360a2b3cd850842362a19fc15d082909be19f826e8627159c189464b88d211b4241464188a6111c4144115822a3232315c2ed164d17fe5a788d308d62bca2fecdd91d4917e66d68db51801173e54b846d1179161e3108d7e8a7710644008abd088a203226bc5cf17c510fe400882b1556113c58b43d7883a107c67d43c78aa6157426d42418b46169429d40c589d2126c062423f88ca23b207dc5a30b4a03ea11ec929061903ee14080fb0a8505de233899a8233119c4ca40fb8b4a072c07d8bda800f00340038b44819f0bcc3208b48801b001c175800d14c900be202841104be08f40cb400d823200bc14a8731078e1cc408c802f0482033c2358ebd0c5e30fc5ee86310c9e36cc10e800709ee0f5c2c3800d09ae1c6417a8ec50b5a05840bb813f0bfa08fc1e6878117b10f5e3988119005e159470d40cf82321cc40178241000e0f5c0678bfa87af0464398802f1d7a10fc35d890f04830904063c46b018d0906120800707ae119c48d88ba87af0904003891b155909060038983023200bc14a8731000e09041e3c56512550906273824105bb23c42338b1c8483090416dc8bb0497119c5564241880a15f400e86250cda0d241a8836f187a10ec0668024847b0cc41944119800e0bb443540cf89ea13bc477874111e1031e23184691191026e23488ce805f2884003c731019e0b6c04d82f3053200bc08c814708320bb4063898d055618bc3188db30c7630fc3278da7054a2f742b884d713762ea43398ec5079a092c08d8006818f033c16d809b05e60a642d1802f028e0f1c20c82ed0b4a08742b580af0c56090435f8643054a031c0b78ca5052e0b7448e865108e203d428e84371bb20b141f4836f0bf2132c74a89a4818f15ac17982990832125c2388dbb17260b745bf83c3047a02b408d80c70bfe0f5c32546bf8b46193c363830d16be2e4a315c56b05e60ddc2c5816f0d5e125c6d984711725090610e8419005e0b6c067809b015e0bb412084f709d613c44bc874112ed090610e8419005e0b6c067809b015e09042b582f30532168c31584530c962e4c238849702de))))) (q (q (q (ReplayFast.packedGroup 6 0xbc416943eb86d207b42bf806f091617ac10180a504ae0fac14742578afe095a2a2c2d31d960c042f5826509730e745ff425784ae0964486448b85463b9a23dc477178d11ce583846515ad107e2348af8879b07b40c787890e960f542f743ad8afe11d42ed83ad178d092e03785eb04f207b412543c383da05be2bf85e902de0eb6178850d12190eae2c284691bd10e6607a832c86eb11a456b433d8a8a0c2a169c1ed05a615fc75b845506de0422162c46316410af670486bb08ba3484155c53306150a962868d20847b01bc075823c80f70da40f6857f05361ddc16a82d90bda064c76585eb03fe2db40cd80cd00f5059e14d86b502ce033416c424b8afe136c1258d5a852f3a646ad833d1dc1092e1b6852a847b05fc07f8024833b2afc6a4418f83da38fa0bfc1e5037a080a075c1cd01d505e655b84f7166905be23a84430bb5059e0cd85cc829f062c4844145953611b4460413785262ed2065ca3907590246026860880a71a840c7404d809a014c048860d117a223c355829905f215ac2dd813708e22eec2d783c309ce1b1c36486430a3a0b1474781570b7e032c4a486151cc60dd445a41378db61ed42ec89c5116d033e1748634815b0624043409180a60eac3068091015a04dc30580cf028a053c0bc824a827f04fc556414f853215ac18683990102247415e823d0c9e139c20f89210339051614c856b1176051449085e9091e2eec2d783c309ce1b1c32686c8819f22f455b8179019d02b67048bc702ce1ac435d864308ba0a9436c813f14a62cf455640918c1a0eac04886670c8e16e4244856b0b9e02b415e816f092e11c42d7814f0d8d02b614c84890ad605140b7849708e22eec2d78b7f0786139c36386c9015a16fc08d86430a3a05fc0ab82c50556183a0a2c2990ad60e640408297123a08f427384710a1a03d420f81db117e17f445b40cf8c3a033a048c5b91c122f1c35884710c86051415280910ca105160a28a04829f190c0a782a485c316e424b42bd853215ac186839901020a5c48e80cf047a193c27383cd083e16fc09f864308f6055c33c82ab9cd625220cec64305c1059e502888f181628520a9ca5508e611dc55141458d123022048c5b90d4a2d7c479405380a62ad474f805380a6173c5e184f10cbd014e0298667028a183417c86cd0d62190c15286eb05f21b343588643054a18c414c809108ce054c1558972828b273c4bb82f90c3a170a048c2f9053215ac36689f117761ac435785170c8636cc31d81571d1e0b1c1628167019606745dd82a50ad61a5422d89731bb60242029c6670c1a0514310805305d21a5c2e784f11016176455484050afa1044336818101d2041c43c83710039014e3068667028a0be43c38621053215ac2e78bc309e2014c0a182bd047a020414b891d03b611c428680f5083e17f455442bd82e611bc40541458c1a199c15e82f90b9e051446186cd0d62190c37482a4828b12e42b5848b0b7a1b0414c856b0d9a2eec35886af08e2190c6d9863b092e0a940a2816d01fa116c55046c185d2105c3608716897315ac2c486c30d62190c152845b009a22e215ec60d0cce1b4415e88c314ba11bc36942bd87560af407786cd17761ac432182a508b622e452987bd10050af61d582bc89172eec245824b0db10af620984170abe0d0c2b586cd09721ac435d81b10c86191c22e82bd054a0ddc36f82ed029e214a368c46f0da11bae46186e9827e2aca372c20b0fd51b060d886e482c316f4526414385f20a642b285f91b5a1b0435886af0d761a940b086430c7611741e68157058a3b1405681428c3b3064557453d84d639ea1d5c61d137a187417c8a04851b082c24e894b07561a4c146853c8dcf11b454846d5809a1b522e0c49d0b81027e04f82328dcb0d0c25c46e1880a0d9236ec05708251b5645c846511691b4e568880b0f7a274a213c3ff08b6109a368ca17158a295c45e88070f7a273a35ec6ab08da11ac54a46ab917611a445a4667911e11b45094661812a098c03882008cbf11b454e4653812a064a323c8a108da29420c6c097031918e64be87d3089625c2308cac5100e112c5524609953e119455a45e788ca2ac22e9cab308ca2a722e4c3431bba198209bc7251429043e08781368b8b079c6fb453b840614ec0ff403d840607fc01e853b817201c202ac055143914e620384108a5b156c3d6400380061c6227fc00316e10cfe001833e82c7000c0b140a5800602920aec00302b9077e00181de899f000c2e943a780060e9a237c00309fd10fe00187c88697000c1a5442d80061f72210c0030c210e4600185e686cb000c6e1436180061f7a191c0030b890c7e0018ec2862f000c32f41838006060a161c0031b4904860018120855b000c1b2427d8006385a12ec0030f3509460018c6c846f000c6d1422980062ce20ebc0031ab9066e0018e68832b000c3c6413980063d0209ac00304b9045e001831e813f000c31c409980061822047c003011d024e001827c80fb000c0eb405f8006027a02cc0031b750096001802480af000c6d54055942e13c450d405394ba13c452f404d88da119c549401d800639f200dc53b087d00663238bf6800700746eb80028023127c15640038006108400880030126015402986bd0ce2124c0c7401180220064001801b01e6045c026800300361c7c00e827f0512) (q (ReplayFast.packedGroup 6 0x104a03fc5b900fd01a603480a50c1d03d60248e3a814b002c03481ed0f1203d4291800b00f70fb402f406b83da3884764806b02720f1a034c00b0b0a01ec0808149027e049c052813b00d2111c31c413b92be25a2034c00b00f60524080813f024e01a40a983e70275054e2868d2105ea254427a8956824f07b42bf812682930a9c080813f0a5a104c20882211a0504fe08081ed0afe122c0b8413b83da15fc71683c70fea1372080c00b00f60fa403440f58a420db426e407b83da15fc14484cf0a4e17ac01d807b00d6090c0cf8ef103b101ae14485eb0a4e00ec0f6857f091604ec035839105fa1bec02f407b807607b42bf836900de059c12181d880d307b42bf806900f6040407a8127853605da07ac801014a0eb407a410180f601a40f68101014a05bc07ac97509ea267a052c97109ea264a03dc069001601ec09f80f5014a259a07ac1ed0afe0a6c0a482d4814b07b44b187d5075901ee034857f03da04fc052807b13222084589829b0eee064446c82d51c9624f451781730416346203dc0a5027e01a42bf81ed00f61f54225829b0eee20f43e682d51c96383c3f8820b105a354203dc069014a15fc0f6886b0536086c03d88e2814b04fc1e180a508a2054a052c069027e0f0c052807b112624843dc40a588d6219a034c069014a29bc23588a4814b01a41e188a880d301a407a80a5024e2c3c27a8aa2824f0dd427a8296814b20040f683ad024e13d4402875b0ebe029450a4127900214b420980d902fa28fa07ac06901ea049c107858508c6207a093c06901ea110c22582ce81eb01a4005857f03da159470486bb08ba03d41788d210616143413383ed17fe136c2ad845f073a08040d88af509c103d670486b90bae15940f680f5048a236441080df19ba05cc09382910731091636588f308d6224a0a9c46b0f7103d670486af0cde36cc2b28153059e03d4286824481eb15946d9866f02a607b42bf8bff078e0d641968b8b01ea10a42a48cdd11c5091670486af1b6634846fd82f51465054e0f6856f08ea14345ff83c706b20cb407a842a80d301a409f8d9709ea182a09fc245001501a6005813b03da09140348257054222ec7078a15027e054c68842a182de0a5e23588b684af113427a8c7c80d301a409d4245827601bc13d83008487007c1508d4882ef0b542f68ecb1d0d058e1e887f482933b2c18085eb0a4612e209dc1ed0afe0b5422a83c707be148c02f83a700d617aa080c1ed0afe122c121406983da15fc24582f1020201a41c884db0273148c180410183da17ac101826703620cf202ac1930275002e02a800b09ce13c42c28deb01c31194594404b880a01bc12f8101142209c41b58367004a194c09c81e50409002e00581ed0a9a0f34304400b80aa139c278800b0b0a11cc481400b8016012c07081ed0afe015427881770536052416c400b8096002c02a8585048a058c23789a8848b07b42bf848b07d626a4121c29b01d60b541c882968097038402a84f10486038402a85650096112c06f84f11c36119c51d404b80960154278812901c1012e025800b01c2015427884f502c6197a025c0e100aa13c4025824388ce2c2a025c05509e2002c07082450096112c094404b80aa13c400580e1048a012c2338a7a8097038402a84f10aca13d45cd86b90d76175c22e812901be05cc025412988ce20d2025c4e118060c3409481b9036e090c025424583da15fc24583eb02e314b4209841101da0e4477083311ab503860f6857f00aa13c40b888e101c22b2c438836902cd0386122805509e2038422587c481c301542788565113a23ac1ff80e10d623822122c1710016015427a858502c62f0a0b8c05509e2095c2a28aca814b112c05288f281c318c414a8ead09621aa2052c17117361aec22e86af1b661ac431885691c363ab45c982f51d8a029407080db036a11e42d6824508020dea12bc00b00aa13c41f58aca814b3ab42588f028017015427384f100160eac59b400b80aa13c427a800b157611ac565400b80aa13c4005847b084a15fc0f68369014a2c5441f856904ae059c5218e0d1345095e278883f150636c40b986bb08ba0b4c18640a588d61092005c57f03da0da4037848b0bd6080c12b80a500160304147424b9d32358a005c57f03da01bc2f5824b0aba034c1b6800b17fd11ee23d8b15089620fa23dc451088620a2212c1ed00aa13c447a816f11c101562c28055084a37a42328b22884b11ec02ac055084a183e0f6854d0c1306041ab862488f713ac23d4425879a015211ec4770ad236cc3378b9709921092072c06f02fe03ac11e802501ca2d4a2fec0e90049015602a85c391fa16be2338b2280ab13ac02a847b91f21614239c46d1bd10af614380868233239423288cc80ab11cc2b482bd0afe13dc2c281ed0b86046445e8055100e184470689770536086c557411983da15fc1b481670bfa046423d844b0b5d11ee30782f10c1211ec51a46098ad20a54304460f83da15a42bf82d50522182666e85ae8bfb15fc3df88e5089611dc10d85db0a1a0f1a2e1c2bd09ee31242e781638afe07b4245818906d2092c037855b0aaa080c0b1813a857b11cc27b82bd0b9d0d862bf81ed091603ac1b0421b88ee0ffc16a82d905e203d410d42bd857a16fe455846714e90af662483eb057a112c32d45af88ce20ba15ec2bd05a7) (ReplayFast.packedGroup 6 0x32cc76f8e43094615f433686c50436000c29183050425009e1508027089a111c099800505ba083a169c46b05a50bc6611886a85bb0bfc65984a31c86141476f857d0436358c001866c826704cc01382cf88a6113416740278542390c0e78e430362009a169c46d13b104ce15085bb1c8632cc282800505a607d4291830502650b4e72184050826141476f82cb81ce077a15ec60906e2041a150c4f5023213d414bc46d0b610a46441846d13b50a3604e87d883eb150c0fa82e309b909f617f873b1ad108f610581ac8357071c15481ab056d084618281d7812a07ac743418f800a161402684f70d7e27fc4a38a451b5a37d43a741338c6a0a240b882ad010d03d6290837309b9035e2518165066237da049c46908c62a4c27b8ae8801726842348986800b002c0f88093000a002c06b813301ea3b8c1a6821081af073c06b4133826613ac717413392f613bc4d34101839e04ca049c00b03e2024a053cad908da2372049c0930202075c27b84eb0016063c1a68ee3014d063e049810103ae13dc2758211014f2a9c563844b0bb611dc55840938202075c27580050016024c0c780a7047a1f02126c18b080e077a11ec4eb046311b440b40938202075c27b84eb0016024c1a68ee3153213dc27585e68127002c0eb84eb09ee08440498808842314b4208410183ae13dc2758005001603d448d810083af00140eb824d0422112c1324211800a08c4005834f049a08442b2858d0d5e09f458c823d165909f635886af1b661a4424f84fd0b563c0422c8a3a84cb2b7423688e0849b002c48d8231800a084427785d283af002c0eb81f1869e07be208818b080e10240ef40a7869e01bc29c80a683af075c0f8800503de00140eb8525001608442778acd0a3208c41aa834d1d1235e42668d3f03ca0652118c00b0127024c0e881bf058508460eb800501c3038457f40938982156c252809283e3002c48d8005005e07be42484ef1015075e002800b094603d40c7852d0eaa3b820c7ce010afe07b40b283df0bde2dd416a40d781ae169431140f58b02128c0f68e01031e05942a6833906e61ea40eb81df01ea14aa0efc1d1037e009207ac2591c8a03d433041d78b0207b40b283731c0217bc764419580ae04ea0c5ced9098104ce2608797094a129c09f406b812a02741fb402790d624445104005800a0fa40058505000a3b6c01383ef010a0a0407d8bbe80bf04fc21f4027801600141f3850501ae04cc76f805f1dba335402b806b004e104a0bbc46708da2b92013c5b907ce0edc0ae862d02d60f742a182ef03ea009c33a416b9ac603fa099c50500be12fc2aa80ff85de19d2035c4a304960c7a02fc5b905121b1402f826503be04cc1924005800a002c282834f1b9e09740098cd500ae05ac07f806b082905ae002800b0696141412e802116ae0d3c3128505097a3904053854f1dc9057e2bf852303e2136a06bccd50536073c25f82bb094a04fa061c5810871001635e800509de026e04d82dc80d70334079804500d5025e02082388127129c19f406b898a12fc1aa8316800b002c282857f1966390c2518049000a01ac4008edf1bee07bc0fb827702ed01ae02484a30afe3b7c6fb81d703de009402b815d01ad01a604b8192800b002c0028cb31c860124251857f0a0a086c0358edf080a0ef418f859b042617b46db807103da009a002ccb31c860124251857f098e141416080691dbe37dc0f781f702ee00942408dcb1d8e084c12680c3000a0c84165823102d60842034ccb31c860124251857f0a0a086c76f8405063e084c0498195017608b2025c86f08da261a005c15f0096002c03483e902fa13bc2e7417d91f211b457b415f801601a402584f509ce0fa4080c8bf08da2a62076c45108862092072cdb31855012e62484e700d20b7402584e700d203942288469102d0396072806909ce12340c540e581da01a4273846914d1026e235809a809703b4080804b09ce01a407282dd09ce01a4221846b11b903960768101009601a4273815f01ca382435d845d0d5e36cc2b2817d148223c447989b30296386a0bec17d1216062e235889882fb28c459e88dc81cb040443580ef01ca0d245b9415f81da139c034812f930a29fa080c06909ce13d40768a591572040440489211431040603484f509ce2ae450c84f509ce01a40768a5905ea17a40178aa681db002c076812f05fa04cc331818b020104ce2d2867d07aa04e2097c0ed0016017e1448245010e02b41ea80bf07d2017c1318e8681db002c034815f01da04bc17e81331de2378429741338016133c09782f101da057c2868069026605f413e8aed161e112c690427d905e118c41c417d8aca139c0be8d2108961144588417d8fe61f6c3e78831102e211c14a81b7051904ce17e84050a5e0f7c1f08b54825f03b400582890ba2021a076c15f00161a5c09782fd099e0a241ea81df00be02ec14582050596079409980ed03b104be0af800b0512021c0be827b04c604ba0bec27d010d057e148800b02fa057a148c00b051209162dd831d0a85090e1f985c70579086e290837309b106562dd809306be017a0bec2fd00f505de02b831e80f70f9403d41718b4a32e200bc017032905be14d8109019a0ae20afcc4909ea1af20a9c55b09520526209813f81e217f209dc15d082504e61f7805e82030f9c02f40a582be))) (q (ReplayFast.packedGroup 6 0x8d6174855f081208c6203801c8453000c5108b6707750876001811916ba086e0dd88e908ca23420ddc46708da2b9a025c0030686012c624856b037507be0d98411082e15442ad855f0812101c0788025033607ba0d9c351069208dc10b84ab037a079c0d981ae842f0d441a4813f0db907d61c8806c83df079c0d78dc109b507262bf829b03da0b5474c83110956054a0ddc76d077501b60f381ff040606bc129806d051d06ce6e08ed3176213720c7c9f908d227720bcce491cd905c61628b32829714442fc4149829627ea08fc5d916150036444890510ba22c45e2889c8007000c0f8800d09e2046614b8118823b118c465409785d609fc0b0400d801a036a020c0d91765009e678811d191900360028027008205e4001802705020104002858501f605240b881c90376015c04b859f001a063c2098def0b063ae204bc027000a000c2838041050205240b881bb07da047c04b417183fe0b7c131823303e600545d34149804e000c02080fb07da0a0428380050b0a150c0b8859b0366052404b81c900ae063c16f84131bde3ae41028583073e18920efc351008a105a0c7c057031e03cc012834909fd063e0f7841280f70d241614041804e000c1f681df039201040dd8057031e0904291807a83df1c8c0ae418f87da0a04283818f012e096c26e836f05c610420efc2810a0e30b40ff824103ce17840598206836707fc16f823483570e746f141a18e2608020c7c2810a0e08ec11c81bb188d052600a81bb1df5009e00183e9000607c4013413b85e2012a013c0271892192c2738aef08d6233a087c289040e08140d0826304c20912055c351069208da040c409021d01562be836f080a02aa029c2890c6a0c1429181eb0e4d009e00183e900a6000c0138a65000a012c02a849109061244236881302e602046048471089610d456a404b85a6012a02ac3ed00de03bc02a40e1940e1d3c5354053804e000c00280528157041c33640539de2033c05583e900a502ae144806f040a07ac03d402780062d5c001802707d221aa025c87b08d22202013c027000600141f48c490c9602ac43d85c111a1009e001846b08da02ac10d83e91892170457840038006038427b800309de06ca001c04b0006141466a81cf1dd6156c25281488007009c001804b027600140bcc2a9038e0a0416f81fe827713bc27a804b000600140be85051dbe3b6c09d82371c5205e423688851202216c456823d113105e657e81ab13b9038600181790ba611b42758a9880971b5400180e109de012a070c4ef09ee000c0c780e08367000c07041ab926a29a411e8a2481f7141c14080fb17b6072c30c823a831f000c0c78505035604ee76d8edf09de114c66a8057027608c43e041ab8006063c0d584ef000606cc467846511cd06ce2828edb19aa015c76f813b000615ac3ae8230835713bc002888508da27720c7c00309ea13bc0be4097812e08d20bcc8bf09d6230a001c0030da9009e0028026827319b41108608804f16140264003804e1d0400184f709ea170a090c03d1c89036e06d88d308ca23aa06dc46d08ce2ba2050c46d181e206a049ca6d08da22c2013c00309ea13dc013844708a6024c132813903de0d341aa84a301b6039c0ae81df03ce048475283730a5609640ff40938b5e2b2a013c005004e13dc00184f501260284080c4a3039e04045d28355069a16941148237027e079c0d78dc1051a085a050c003000a13d427b80270126028400284f509ee000c01380930946159423781ef06aa0d3406d80d90b1a1ac40c1863102f1036e209866d01b505e65d98273131225b411e895a81b715442e2805681272d044ff8947148a08f45434027800613dc04983870726114c013800501b604e640d846d0f89036e36d818907a60fd405d818700a210c464740a189ee00140c185651abe131c1498bb31846063c2c680d9006606c4382890510ba1c0c46987c50d5e1ae43368e450366036c31d88e1068615d407b82fb0592028430a837909420d6c20083a9065d024e0498179000613dc0498027000a04e40c18d5f17660364336818f11c21f142ec889c831f15ac236875d1035060e4f0846d111104e600286db07a602241fa8095018202ec10b8a8901b2039c09c8bb31abd04e648b8cb503de06fc0c14093800613d40c74027804e1d0400184f70126113409c4179820219dc714816b869a0a7409f4093800613dc0028565012625144fd8b3b1486082c2c68df502ad052e23489e08273382c5794027800613dc27a841f02f1000e01380030b72141c14085430a42148c09c4003804e1d04013800305da06aa05acd730716324a057c037040d000e0138003000a13d439d82ff015e095c05a81bb0392015c20882a505c613740fb8d650716323205ac0050e760a941408507048208d411d80b504b617d426e40af89ea009c00280030e760a04283821d0832003461681b102d6113453e89f711de267c51f89b1015e2f840a5863282d7001413e40278542390c0138003039e141476f8cb3000a16e472182dd03ea148417f816a8007009c1508cb306aa141476f80050bbe000c185844708a6335402b813b101e11b43dc430b9c8614142dc8cb30362001400181f50a1a0c2c611831d063f21942328868863b161469082f908da0eca185c005011a086e002813388da119c4eb40038a0a) (q (ReplayFast.packedGroup 6 0x29cc2c586bb08ba03d446f4033806a00cc3f084650fc900d609384530066013c01a891b0c19013e0938033000600d431283430aca1db414840358896185a019c1ab024e114c01a819d024e112c22980330dce22da019c1270066112c01a804f000615ac2c586bb08ba0d3c208855b171e017c0c1817308da2f2c56e405f9276119c42b404f806a049c229844b006615ac00181b31236248c2c586b10c861d3c50240358ad6000c2c586b10d0207cc093844b033500ce019805f006a013c2368815006a15ac00182250532119c3f7404f806a15ac00187bf044a0a643d84035809e049c22980330ad6000c064811b0b161abc6d980dd006a00340a98a1b1782286206ec56b000603242c586bb08ba03d42b580030192162c3588681024e046c22581f31125032609384530066032401a86468193000c2b58127089603242c586b10d0211b406e862506862d7453340dd824e112c2b5800314e2089414c8a088193229410e88aa809f049c2288453089600cc001804f006a0b6a027c56b041e0874624403583a60d3c0a84033824e0324120400f8ad6162c35886311bf20e8401986af0c760a4c0278691093a18f43b681b5006a1aa406e846d08ce0cac1be800f07460ebc223834684830b5c2b580030b161ac4340829312560364336841706862d7432d867b02f705ec236880f088e1ffa0bdc7b9088e1ed2064c12708a6112c2b580030b0a162c3588631019205ec0cec91b0da905ee21b8639141622da064c56b0006162c35886310d020324312866d068603645ae8df910d903262b5858b0d6218c40bd876d0686105c06c8df9033900d6019858b0d621a4424e863d0eda06d435480c906560a1401a411b8ad6162c357863b05320bcc163811b06ed08e6336822981b224aa112c58b0d6212743b68a390d5108766ca8624842b18c41498e568427240407a884684232fac54241f38c4a0d0c5ae811883d707ac2c441ef870a325a0f5c6b10d02151c5ae41d784aa07ca0e4c5051b9d06ee0868d04811b04cc04641b3914a11b453041ab835611b4233881083571eec23287b6833b219c233898e8337060c236846715a5060e10a88d682f7264c46d8a0b104505be3f784670f61059e51684671125056e4c98e9712fd03fe28280fe82b305645e5411d823a23220a9c50705da19d417f85f10011017e0e5805e82a30bb41a9842d01e21b5a02fc5091dbe352c262835500bd04b60968c1f176e29f20a1c56b0eb900462b98010825b22ac3df817b11dd04ae2c786b10c621a0424e85c916b904a6431814b10e1049e0018d7e823f2194084c4671301038e4c5896102962532026c62b01e209fc071825b009904060f5827503f903d60b98b5081d7206423687c281c71a640e381fd006e01c45a68095160902be0dd88d0809b071c0578b4c801b00340268ea90d3101361a1800d0e82000c2b2858b0d621a0410e400d809a0404006404d801a128c1a78e4e801b00340718ef1009a1ad414485eb03da0a6c2bf82d9025603d416a82fd016e187a071c04d001a03ac14d857f03da0b540f683011d96148c13d81d7035607fa026c46f009903862af8409080e066c15d404d801a013417480528143085c20840538c6a0a240298210809b0284006858501c60fa40268109098e0384148812708da047c4df412790fa221c43d83450805047e23687e113aa27044d640e18006159408485890d62190c08f85bf01c211b41a283bf115d03860708924823f000c2b281090b121aec22e82ff05ee30240a18e7b011233140ad889710a2226c1128a48821315940018453088e209c3f187cb0fda37443a740e38afa10143368055057902860018a6503220bfc6b68d2304c61952006c46f001a15fc14d81ed05b205440e4800c812704240a9819c801b084c006823501c6159400180930b121ac432180a108da28a40c1812908ce047a050c89d120a22243a7885c81271614320841103660132006c0e30b0a084c0f780910c821594001858b0d62190c006809313921fa44dc82f50f25024e050809281c7038c093869701d70a6c2bf81ed05aa0b6407586691d9604b40fe40eb853615fc0f682d51d32122c075836103360e4419d8e2709c5049e07181ef024d054617485cd0bc60a6c2bf81ed05b20ba40b785cd037a1e5435a84210f2a0a6c2bf81ed05aa059c1c8837116aa054460d4127853615fc0f682d9024e0ba40b781ed0afe15340b340e388de09040f784c70452161404880030aca09142c486b10c86038c17485bd047209b413289de84db226c2368a2684cb000c17c8e8f0d86116c41985d9161108e65f386031cf1038e00185650b121aec22e80e30472000c2b285890d7611741328a0f0a7a247a132c0030b121abc33786b10c86050c7478a731d36109c53c426382e6028a122c44708a61fb43f187cb1046209c14c82f90416144424e83c8845307bc120880104510906523821281c72d6435886910aca2f9c2888e790e761c3c343826d149209ac10580e2847326dc1208914842715f4202866d03021044074810706e20dcc11c82ff042621e41b2423985d221e400e422980060eec510822916b208e435882450d221b92114c2291b71054e00f815284af073402382be84a704fc0cd82be848b213c23589128483271c1358ec484770bd45f342398ad6162435b85d51c79) (ReplayFast.packedGroup 6 0x17940484043808600e415a816a810302ec1fa4043807216945d2814d1ce604740218dcb0102054c083c0ef0c59020600789cb05fe041c33682bb01020a7c0858114820f041c07780fc8087053401c85a5174a0474739800f13960bfc23780430c5a0386070841480871894021810d004d010e4258043029505ae070841282ab047400785a306c623da0a6c0390b4616640a641538bba0aea0a6c11d0305041e158859f0c0a03c407483908203354c69982231985027604e83028147132c2648d4081430964147408b8ae216b451586c880fb081c0eb8202807300e407786ee804f009c6b4407b80ae028201cc03900fa06f40e6808b057201ec09f408b8abe0acc209407d807201f415b403982a600e2021c04303e5019e292800f139625046b7404389ee13d44214039823a05340458699038e18ac2af85590aa60a740788411020e019c0518101031a010c30d8038820f16d449640a3823a022c31586990abe154c078841110f2041c08681aa81171bbc0a6811d05fe03a407881ad082205ac1ab83330116002405180fd180e172c28540fd801e0bfc0488837139635a42248b1b1acd028e0b680fc8117053407481ad082203c40b5811d02aa0434338808b0b960672045c08b014606742858c0682d705ac32c41ad8abe08c20aac14d023a051c0aa81ab8ce206760078836822b045441b414d823a0fc42e5818281470bfc0f181f9045608340a680a28307003c47b41538176054a033c0670a7505460a8800882b723542338aea823b047417486ee82a3149411781fb03c1047608e81bd002e0ba411a80e90e46094a0a5c151109904c610f8028823b37b400b807d81563aa2024c3bb0bfe39e447b40399de608ca00bc049002e00e42e686b503ee1e0c316403980721a5c02481fb00760ba403e811c82531a84043411d810e1a84038403980920ba415f8131007207fc0438261060900e602482e9057e00e405c869700e1045608a8cf0819f189419a8608816f0f4c1fa408587060e3c1c6818280fb067c0d5406783ae081a00bc2e9046a104c074801700460a7400e40178d2e0ba40248153050e02dc0438067012a04a418282e90d2e01240a98287016e0c9411a814f035a10441a6801b0b363bc414d80170b0d014e0ad8d7e809b095c199812880930ba4026814b009237b415f85590cd6014c0b5819d0a15014e08e80498d2e012403e8289040a033c0de82e900a624c203ec0490d6a1e5414d80e903a6103c03e8357019e0a2419b822d0ac20b34102404985d2074c02481c5009a052c0e9804905d206f40a78129010a142c199866b041a0024000822d062a08aa03ec34d00f907ce42684f31089052e34b83f102963bc20e9c2350821052e6f085c68037052c00d41c5838a0d34094404d8d2e0132094c2370251052e400814a835b0ba42db8324835704c415f419d8512081a0c1c38f070105de1e9849682b72e7464b41538f1601c407882be829f16f40a7415193d2144434d414b8296113c220882a829721042248b16824f3974093412b88ea35d2094c13f0571049e58a84770ecd047e04e8304817f02fc1fb411d9d5237b2084c6d50aca04240738c4102372b4c23388c68213119423688d71882239a073c177119d0376325811d019311ac2338ae080ab114c223882280530154236802880ab2154233892e809f013c2368108809f287c2338890806b1cc451140338362089a007c08d0436003c0198a47006a01540274035801e00d42dc804f0ad6000c2c586af1b6639fc4e2404f8006003c33680d9009d01562b580030b161abc6d98e4d01b500d60078033148e15ac001858b0d6218c400784050c5221aa007c0350066003c02a80ef0cf6017e36a844703350156007856b0066000c0778eab023100d600780550066000c2b580ef082e0d0c3b6841307fa372c08c803500be15ac2c586b1035a246427d8d9e80bf017c2368467143d017e0848891047a2152007c0f50006015400780c90ad6162c35886311bf203641d081b10526104c06e867b07fa2eac06d86d50236111c073805e823719ec36a84470e82029a073c56b0b161adc071c5d51b51032607380c901c503d607a831e81c704a423680e28193003c064803281cf003c2b580550006162c3588631074237e40d880d901ba039a084c46511290376209855b1dd5012e18b8eea801f04640018033009615ac2c586b10d021abc088800f01960a6406e40f588da0422025c04b00aa039e0a580da81bb21842338954809700cc02580dd023215ac001858b0d621a04088800f07d225bc223815a81bb04642b580030b161ac4340812b07d225bc74b811e809715ac001858b0d62012c624886b093a085202ac1b30066015406e80030c8e111c6bf40dd869e19ec20880e7049903262828cd51dba3b7c0ca4055819200cc07784170ad60d0c00180548103020420940cb893a032c25940c9800615ac02780d9082e0d0c02ac76d0b7d013e2b5858b0d6218c46fc886308ce259201ac1d302a21a0c6958355046d00ce0938033006a1f9c225845313ca2744312805512360d0c50085fb13f900d601980eb006a049c22980330ad6000c027858b0d76117406480f51181032631283430ad6000c2c586bb08ba015448d82130bf603d447d404f8066296c02a86251516246c1084035824e112c019856b0006)))) (q (q (ReplayFast.packedGroup 6 0x65c12f87550651012e02080490002002402e8289009a00fc07e404180120124020800101fa149c01f40418092000402580410059012e0b0804b0b4a2e92030c5bd0312125c1e983f50176061c07c81fc809b15fc0f68e4500da035a024c04d00c2390c13380030b0a0124000804d00c2390c033807b8db6030405b406d8afe07b4700827902ca0dcc295406783da048202ec6db01820172030c0010a4e01360268001001200fc2b284850033006406d404d890a0004001804b005e15942c486b70d5e17546d985ff0776192c28887b315b215bc577404b805e010e75086da808310142c081031ca500fe3368181080a088406180f2805b192c013401d8b7a121c24b4001801e00042848be9016609fc3a0895305be0802000c00f090a0024000800d0006007407a808d004e15ac1498238803b03d4046846d08ca15ac14982390039009e08d84470da9007645c844711ad000600085ff0002000c3258b590d6e17540648e3d11a1000606d800f0012000c01384a3174a39142ce8eaf06aa00042d28b590d5e36cc01680af0236007470188c8803b119c08b801c800319b42be8eb9198e03cc00081891a5100b65ac86b70baa11942368e3d11d1009e00680090aca0064336808d008203d200cc6d5003202bc0738e330235006623684650032239c28788e880470b3c35e401d93ae26040a188108037069c3134009804605ac00d8009053604742be81ed05aa30ec74c810501e21b8200dc46f00460474004857f053607b416a8c3b1d32024a004c01b0012189400e8023080a104c3bb8043037a03b200ec1cf001b0d3c0c5400980361014011829b0012164c0a0859b014a2d8c2a086248013008c00d8581023a0a6c006801d004e002447b40278a4a25043108c4b019d00762028563009a167c5b0401b804615ec0b580f1003606f403d811d001a006c0e7816b01de008c3bb88371da20ad40d8803f009623dc013862d00521b5400e84490b7209dc2d3853f1979009e030802d0d021a744a0862100f9006e006801b004e0fa447b4027804605ac013806703ca052a033c16b01de03c429d404b80c21b541a2815a804f008c311859f001a1ddc0b580e901e2006c02582e7053603bc0708219106e0474083853b05a20b3401380670052013c00e86d5041611246a74067951e0bd4527401b804605ac07880ef001a1ddc14d811d0036019c055807a80cf00fc4a085250c4214ec69a8cc90352355c111863e8037047401186230b46169407780e9001a097400d40618e7e019a00dc01b11ed01360e784a5094e04fc334404782b611b411f402d896e1d4424d8b46803b2b7c2328b0c801b00343bb8022801b003401185630b4a373c00681cf004619a4077800d039e008c33480470ac6167c2d1829b023a03a41a78317000a3bac5b1801b1002024200dc0611ce202da006c00d00460a6c0268585023a00b42c08405148e0024036841301d2020c00d801d0c4a0cc46e28b548037167c07082e70035020e011802d080a104c3128043073e05fa004c5810c4a0fa46e580cf1d320022036ca47000a04740c88d29025a05d42b281ea805b020c026846f005a0fa407e402d810611bc400802d037a073403d402d823a008c041846f01c605e42b28005013615442088343005a0eec33f806d01c9026e01186230b3e19a4074846f053604046a44083823a008c2b2846f010600142c486b707821ac4340804d07d2046408480eb028a031404d8a6a818b11b4062890081372b6c46889c1144d020e00283bb0106146404d41018046079414d80e10cd101b603682f50491020e2b285850b121abc6d98a2104920bd426a404d801a008c04180ed080a104c15a81bd01d21604002829b0c4a01340a8832281db101414d811d0c46167c5b18411066e02ac256408381da07340de808308de015c2098411008603f636a845302f503b608e8023053603b4055c1e5015607fa076c023010611bc33480f10c46168c08e814b0086200429d810703d2081c1478e7100c1038e07688f114fe2c4452089c11075038607480f1004a0cd40a540ab9da63b2c3a581ae8123024453240838046047404140918aca16243578db3077628845c9823b024d020e00285650b121adc06d824901c600a203ec02901b614dc124406d82ce112c0b7406796862bec59f85f31649010e1a4813e807b36f4592402388de008c0b54039801e272a011c11d0072008c0a9804307d2060a011c10700721694021803d056a008c023806719aa0a2c038807c80cf0b9c03e402380720ad40218e41007a03c40a683e9022a1894048828b00e201f401183270109006e312801a807b00f402183e902aa00e201ec11d0072168c1b1800f13960bfc033803d027a19b42d18363023a0434013819c80cf047401c85a306c6010c00789cb05fe038408e85a306c60724048862505da003c15a80f10b660a2c29d8071010606a401387d1108a20741a28100807b047401c85a306c6167c15882b5008e03a4371803d03ce094437080fc8087010c08e814d1bce019a021c043021600e417683490156085c25581bd023a0aec036813e821700e408581538b461662085c10b01c200e4176804305620ad408e80f101d207d40a5c0f10585010e0a68de7008504562d18ac28087010c085c11d00cf0bfc0334043829a00e42d28e730086) (q (ReplayFast.packedGroup 6 0x1adc2ea8005146e14d2032c009000e21aa02ec007031209c400681f700761e0c71081a503b1006e00d854a80b335c40f78d7680af015c0338412808b000c2c586b10c623ab4019c89508da287a00ac4f100290096472846d15c500864c0846d10d1007e02284e08037006c3b784650f1d006e00d8003003e18f4349851b16ba0d0c359858f0c4a02aa00fc01b003e0c1c007802100ea01dc03f86b10c860b943a240218036007c183800f00421a4c359807e8043006c00f8307001e016400d801f060e003c010868500ea01dc012803300fe1ac432182e50e8500ce00d801f060e003c2518e4302be006c001807900ee397c6228d54804b006c00f8307001e01fc358864300b9008603c8077093e140a00fc01b003e00842b2801a8043000c2c5801a803f007c01086b1001201b43c284650ed5008601080b70e8d008600486b10c862f746af80070d62190c5ee886a803f007c35880250036009c3cf801b01260082012c69100f201dc280402180421c2c358864300ee055c3864021804a002401040258d6213e403b8073044e06c43218bdd0036009c00087428043006c01386b109f201cc03b871d0066000400d401f80361ac43488005004218f400f8b91013d007e358801f0042190c03286b10d020084012806d8d2218f4321806d131100961ed801b000a01d403c87950b9a1ad40e081b10d4612d434284991a1a15fc75c826f00490196257807500ee1c345ee87090f2a17340428d0a80430024358802100ca2624358864300db2f743a240658d22006c03b83130cba28dc34240218c8600245ef871c803f006c00f80210d6201fa02cc01b00f201dc32b807e8043190c010401f80b20a9c394801b0166191400f40218012007e38a8bdd0e79006e00d846708da1da200dc01b0e02007c1ec8020803f007c2da86ff00ea01e423081410df90086324802080bb01d403b874705ca1d4a010c02100ea01dc37882e50de9016600487148093036437940219bae007e3c884650ee5006e23584690df1004e079805d020a160421e801b0736004c00f804900420a8c02c81e901a50086082858100ba1034009801f009205a42c081f1081a0084125806c803701740828581087a0e6c206816901860d3c2c082a3081a0084032801a818700342bd88f680bb030c004805d007d030e00f802102b902e66ac8d6506123472024c36b087a012421d405f80be0c82055c0b90006066c2b4858b0d621a04055821a8173066c22386d503e2046205bc007144102ce2b586b30006162a055c0451369026608881ba812313b41ca408781223ab203fc0050d9901160d8800c8083002416b402b869e19ec02280ac800f001c01582e0800f3a842828009005616e423e80410a860fbc04c80ab010e001a020c47d074d00ae24985050682010428285b9092a02cc0158e5b0a85010603f81890012010203fc5050b720fa41f3807f016e1e2c05c83190a86030c156810e818709ec2f5852e817302dc0e5800905dd02de28285b90d1a000402340b38a0a16e41f380aa815f0bdc5be40ad81e6034420840ab8772169a050cb2b08ca2c02041c0830e91027e004898880df03bc037841281372ff475e409581220e82049c1cb000102460d88000811310742118d0480df157c2a8806f057102160d1800903b1020e1eb856680fb123c410407b82c60212038c05f064d01be2d1859480db0a8c6f8406788220d340ae40578ab6075402b4061832a015c3aa405f8442181a02ec2a3019a07b461d40558a3e1a7a024c40b004900de08f8305012a0fd201acd8709a23512017c49b09a5009e0048026805b15ac09b800c804f000c00a8003001a06c436686b10d0226d44c4400d801a000408c4007800e0bba006c00901ea00340028015809e00540c2821a802b0d0c14a85650452105a006c00f01ba0034013801500860624525807b00c100560008119001a16f401682eb04fe115c00a814f064a0bf41f18048805b00342e6802e802b16f4175827f08ae053c103827f016601c411980151cc9009e00685cd00ba009c1f486db005a26aa013c3e9000200342e68037004e21b402e8565000a1b3435b83c10cb605f42e7803500aa383446d8c4111f5009e00685cd004e00be002802e80bb0a24293403787d204e2013c289004d00360068001006e046427880da809b062403780508097002407a4049826a027a01bc0090002159407a858b0d621abc3408119011a086c14980ca805f1b343588029071203d2006c00305120034013c50705d6137c1f48097006e0682006c00d051202240148dc1043d00361448089001a392c09840198e9a1a3a006c289001a02b406e400d801a00240008c4900522e44435400d801a371c2dd89c507d2017c2d4400d87d2002400083e7001a04e4243400d8b76125a000c0190e82000400c800d1c86149c0f68e01040602e40504019801a00bc00185650b161adc2ea804b005e00640048001009a000c01385650b161adc2ea83c100ba11b471e804880bb0514236844711bd013648d802c8033003401780030b1e1adc2ea801900970d3c208855b098600a406d8da9049100660048001005a15940178018809324142e988e11882240a020c0fb05dd00be07d8009001a3bac06e855501fd00b6017803e801b0034024804b00460124025804100020a24026802d080a) (ReplayFast.packedGroup 6 0x2e1a783f0800f00142bd85cb00020522002c001000a001c272857b031d001e0028001000e0d3c2bd8db8800f14c400083f0800b14c400083f1000237241cf834f000a13942988dd7058201ac18180070a2a14cc28b812f05820bdc0058ba90d921b3c28e845d0022005418780250bee006c3394025824a0104037886a802b35840478d8a8023326c0478c84801711c45f780a701aa020a003c4e50a62375c160806b060614a4008800705ee363c64e8015008201bc0054015824a39d2008c57109ca0a4c00882f70f3237cc04f808b1b1e362464e81b5037209a46fc812300c500466eb812e800b14c46eb82c100d60c0c00285bf02e214c403585290582375c18182930a260bdc04581db0069001629885290582028c00489a505ee001400a82670d4d001617b8034800300041f4834f0009001e004896a800b379c0128de88003379c00880010026001c0128004800300440018000804f0e5c36a4023870e1b52010c4490da9007e1ae86d4803b110436a401789e61b5200ac56d00290006000803c80230004050400f8002011a006c00111ed00160008b02800713a436a40018002003c001807f0d6218c400480f5010e013a000c011048e008436a800100fe1ac43188005001200340d8801d0ef6005a00ec001004216f400f818902ee008c040805d0039008e0c4827100850006000802183e2000a00fc0270126046200bc16f1d5a0b5a001c027023100060008017037e005c000800300760184000800303f61e2c0cf8129001d000e01080010362002400180230275000e00180210012007c31286d500b20f4402f401f800200840018c1d001e16f400b81d100121b5425d80290cda2714054842f003d00a60008009036202ac0394021805200841f84029801e005c0008029069a0b2c54440298daa189420885510aae157c03d402588ca0042000c001002d008600780170a0a19f41ea82890b76001c6db86a10485005e0078017004e000c00681b107420a4200bc017004e21b200fc053016a0e1c1c98c8e803335dc0448d80802b144c1fd401389da1b52008c011008e0134749801310fe11b44eb4013809a16d4010808d00260bdc31786311b66193c03c8ba8802701246fc4011804e002407a804d0aca00444728001000e06c4475800300ca162c35886b70c620ed415780d90cda19ec20b88d700ce1b541a184470122239a008c297002600340e1846d0022015c4084013809a001c016800d0362004c03f86b10d7618c422e82af008a11b4014815914c5004e001809502650046004811100221b54009800d00560092009c047003e005400c802d0012007c4b280df0026249c00886d5009a011c7398a77036e24dc1f48a7a803f00bc00f804d1d26011a017c02f003205cc02680471ce600246e982f700d900be01780110daa013400483e9133500be00c804d008e16d46e986ad003f04cc00cc013008e0134016800910d2229c42c801911d6001c61a8c3911ca21fc03b88d68033013473988e70ada00b4453851304d602bc749887e8027004436a804d008e39cc01683e90032004c47588e5114e239c272889505ea2832009c009005a013400886d507d239cc2da801312ca265c4cd817309ae0bdc356894e803316d428481cb0d19005600886d5005a006453a4013805a092402685b51ba61ab4099401180e2011c008804b01be1594229801e802301c447685650012114c2c686b10c6221a408880110cda18940c080d9002601d2008c07111da000c008807111da159400484530b1a1ac4434806500ce23941c48859002a15940198432802301c44768453007e235c47688e709de0194160835d009a12242b2858d0d6e0f0435886310d020024434801111ca126c5ad802f0762093c0cc81dd074a1852008c04d000e23ac00888e880cb00244348065004900fe03888ed0aca0024229858d0d6218c4434837f022219b401f80d900eb37e443f4071809a051c03888d708920dfc03a811311ce0d746b940759ce60132038c08d009a01d42da837f00120444739814100e23a4c6e989e313de11241ae8d9909da13a44f9800713d90236016824880eb01d4749804c80eb002403a898f08920444026894f01ee04340468007063626544cb84e91a090236004899b001201d44c7894f01ee112402685b50b2202642bb84ed132d01d60a3804c80db135c4cb404588da2ba200ac01511d500ce0d88044805b00846eb8047005a001400681b11d6a00ca010c009004101360638774805b375c0238025001200b4001807510fe11ac4f5402d804a0024026802d0da9019604a887e809b19ec1a7891b0002077c02680ac805b023401684f7004a002404a80f4804b009c012402d9bae01b40168b31004e2c8a016c065012e01b401389ed000600b204bc06d00ca375c47689f5164a02dc1758507050602cc04b8837147a037c17c809b041230ba05bc0b31bae250c0db89f505262cbc34583e90daa0d1457540b39bae23da036c06d01b501960048dd71336267401380651329028e0048968813f18bc3188db30c9e0aac2d64085817a064a03ccb5f061901de0db83ca80eb0254435407381ea308c04640358dda028c01a406d800e0372033c07f0d6218c4033806d000206c45eb84a31a563b82036c07f0d6218c400081b100ce0abc06c867a80cf00240328d5f00fe))) (q (q (ReplayFast.packedGroup 4 0x3c00380b91cb2008c4cc4007801e013406083f107ea01140bb4003809a012400380030052005401280d50036280c4f3802113f5006e23f82f70035008600e801f1ae5006e007804d1ad2346c0418d6b091e2c52001c00f001600a40268009006a00cc01d80030056011400a802d022601042a8801f1ae6008401e8411082601441a180d900b637e400d802680570134014803500560054012804108fe007c0954017802e0102007c049009a012c05f400b808e1684017854f097a0124026800a801b003c1f84007801a001a001c00d0005003e749800e809b172c007404b801a01a2024cde7001d011e2cc800e808b16d40074043801a29fa020c00d036500fe00687f6807b00343fe403b801a25b201cc00d0ff100d60068a8c806700344e4402f8b2e003a016c595001d00ae0068a82802f003400e886b150629f44e18a7f002e0f142b885130526126c20d8600805337540074025802a044a00dc3cf0c6d005600686250af2004417f8039000a35b2008c57b001d00366eb800e800b003c6ea8001800a000400640058b96000400283f080072a340018a86800f3a4404e83f8800b000400380051b920e7c6eb82c100d60c0c2bc801108fe0434728801505ee2a0c0d987fd088a11d45c640158106199441440119bae15e402880850161) (ReplayFast.packedGroup 2 0x2c2098411014a11fc3fd8613000a0062001c04d001a005400380290082012423f80030086007438d4003809a012400380410052044c001800b0012004c00f851301aa006c05d83f907aa005c6cd401b800e0104001800f001600a40288671007200fc00f849b0a26015429a4007809a00dc00a80290226)) (q (ReplayFast.packedGroup 1 0xa40018d7f00021042001c003005e15440088049002a003c014800508261044000847f0c260e7c6918d810062014403e4005805e15440088049002a) (ReplayFast.packedGroup 0 0x2f0aa2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23605 : (runProg 6 (evenMask 217) (s23605,get4 s23605 0) p23605).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4109 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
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
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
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
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h63 h64 h69 h78 h79 h84 h92 h93 h102 h104 h106 h108 h109 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u77 := (R (R (R (R (R Z649 u69 69) u78 78) u79 79) u93 93) u109 109)
  have u20 := (R u84 Z970 84)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s23605 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4840,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5499 u117 117),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u57 Z2097 57),Z6484,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3430⟩,⟨⟨Z269,(R Z4959 u78 78),Z269,Z269⟩,⟨(R u84 Z1221 84),(R Z5634 u117 117),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),(R Z6825 u108 108),(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,Z3776⟩,⟨⟨Z523,(R (R Z5047 u78 78) u117 117),Z523,Z523⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),(R Z5745 u102 102),(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7263 u116 116),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R Z4095 u78 78)⟩,⟨⟨Z782,(R (R Z5365 u102 102) u109 109),Z782,Z782⟩,⟨Z1820,Z6092,Z1820,Z1820⟩,⟨(R u121 Z3060 121),(R (R (R Z7766 u28 28) u92 92) u116 116),(R u121 Z3060 121),(R u121 Z3060 121)⟩,(R Z4621 u109 109)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4869,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1079,(R (R Z5535 u93 93) u102 102),Z1079,Z1079⟩,⟨Z2198,Z6572,Z2198,Z2198⟩,Z3522⟩,⟨⟨Z334,(R Z4979 u78 78),Z334,Z334⟩,⟨(R u121 Z1276 121),(R Z5672 u109 109),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2524 57),(R Z6859 u108 108),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3829⟩,⟨⟨Z559,(R Z5232 u93 93),Z559,Z559⟩,⟨Z1656,(R Z5823 u109 109),Z1656,Z1656⟩,⟨Z2857,(R (R Z7450 u28 28) u92 92),Z2857,Z2857⟩,Z4306⟩,⟨⟨(R u65 Z840 65),Z5398,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1868 u108 108) u116 116),Z6232,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u126 Z3201 126),(R (R Z7849 u108 108) u116 116),(R u126 Z3201 126),(R u126 Z3201 126)⟩,Z4682⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4887,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1135 7),(R Z5567 u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2247,Z6672,Z2247,Z2247⟩,Z3589⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R Z4998 u78 78) u117 117),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1341,(R Z5694 u117 117),Z1341,Z1341⟩,⟨(R (R Z2610 u116 116) u122 122),(R (R (R Z6997 u28 28) u92 92) u108 108),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,Z3875⟩,⟨⟨Z615,(R Z5287 u109 109),Z615,Z615⟩,⟨(R u65 Z1704 65),(R Z5857 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u104 Z2924 104),Z7598,(R u104 Z2924 104),(R u104 Z2924 104)⟩,(R (R Z4390 u93 93) u109 109)⟩,⟨⟨Z895,(R Z5435 u109 109),Z895,Z895⟩,⟨Z1977,Z6316,Z1977,Z1977⟩,Z3318,(R Z4746 u78 78)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4938 u78 78) u93 93),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u71 Z1172 71),(R Z5599 u102 102),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2321 u61 61),(R Z6765 u77 77),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3647⟩,⟨⟨Z454,(R Z5026 u78 78),Z454,Z454⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5725 u102 102) u109 109),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2664 u116 116),(R (R (R Z7178 u28 28) u77 77) u92 92),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z4014⟩,⟨⟨(R u7 Z714 7),(R Z5341 u102 102),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1788,Z6008,Z1788,Z1788⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z7701 u108 108),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩,Z4494⟩,⟨⟨(R Z942 u20 20),(R Z5461 u102 102),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u71 Z2023 71),Z6408,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3357,(R Z4802 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4844,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1023,(R Z5512 u93 93),Z1023,Z1023⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6500,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,Z3446⟩,⟨⟨(R (R (R Z297 u69 69) u78 78) u102 102),(R Z4963 u78 78),(R (R (R Z297 u69 69) u78 78) u102 102),(R (R (R Z297 u69 69) u78 78) u102 102)⟩,⟨(R u84 Z1226 84),Z5641,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2454,Z6833,Z2454,Z2454⟩,Z3784⟩,⟨⟨(R Z541 u79 79),(R Z5197 u102 102),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1614,(R (R Z5792 u109 109) u117 117),Z1614,Z1614⟩,⟨(R u126 Z2816 126),(R (R Z7305 u77 77) u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4191⟩,⟨⟨Z803,(R (R Z5369 u102 102) u117 117),Z803,Z803⟩,⟨Z1827,Z6112,Z1827,Z1827⟩,⟨(R (R Z3092 u58 58) u64 64),Z7781,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩,(R Z4631 u109 109)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4873,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5539 u93 93) u102 102),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2213,Z6592,Z2213,Z2213⟩,Z3546⟩,⟨⟨(R u7 Z339 7),(R Z4984 u78 78),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5677,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2547 121),(R (R Z6879 u108 108) u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3835⟩,⟨⟨(R Z572 u28 28),(R Z5247 u102 102),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u1 Z1666 1),(R Z5829 u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2874 u117 117),(R (R Z7484 u108 108) u116 116),(R Z2874 u117 117),(R Z2874 u117 117)⟩,Z4319⟩,⟨⟨(R u65 Z849 65),Z5415,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1877,(R Z6248 u77 77),Z1877,Z1877⟩,(R u63 Z3231 63),(R Z4709 u117 117)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4895,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1143 7),(R (R Z5577 u93 93) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2251,Z6708,Z2251,Z2251⟩,Z3595⟩,⟨⟨(R u1 Z396 1),(R (R (R Z5004 u78 78) u102 102) u109 109),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1365 u28 28),Z5699,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2619,(R Z7036 u116 116),Z2619,Z2619⟩,Z3883⟩,⟨⟨Z625,(R Z5303 u117 117),Z625,Z625⟩,⟨(R u106 Z1740 106),Z5866,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u57 Z2947 57),(R (R Z7628 u108 108) u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4426 u102 102)⟩,⟨⟨(R u84 Z902 84),Z5440,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u7 Z1995 7),Z6340,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3322,(R Z4773 u102 102)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R Z4944 u78 78) u109 109),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1191,(R Z5603 u102 102),Z1191,Z1191⟩,⟨(R u62 (R u46 Z2362 46) 62),(R (R Z6775 u77 77) u108 108),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,Z3658⟩,⟨⟨(R u106 Z476 106),(R (R (R Z5032 u78 78) u109 109) u117 117),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u126 Z1539 126),(R (R Z5729 u102 102) u109 109),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2669,(R (R Z7228 u28 28) u92 92),Z2669,Z2669⟩,Z4038⟩,⟨⟨(R u7 Z722 7),Z5346,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1794,Z6028,Z1794,Z1794⟩,⟨(R u57 Z3021 57),(R (R (R Z7737 u28 28) u92 92) u108 108),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R Z4523 u102 102) u109 109)⟩,⟨⟨(R u84 Z948 84),Z5479,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u104 Z2073 104),Z6428,(R u104 Z2073 104),(R u104 Z2073 104)⟩,Z3382,Z4810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4851 u102 102) u109 109),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1049,(R Z5519 u93 93),Z1049,Z1049⟩,⟨(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),Z6532,(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122)⟩,Z3473⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4968 u78 78) u93 93) u102 102),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1235,(R Z5654 u102 102),Z1235,Z1235⟩,⟨(R u46 Z2467 46),(R (R Z6842 u28 28) u92 92),(R u46 Z2467 46),(R u46 Z2467 46)⟩,Z3803⟩,⟨⟨Z546,(R Z5211 u102 102),Z546,Z546⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5797,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u63 Z2827 63),(R (R (R Z7359 u28 28) u77 77) u92 92),(R u63 Z2827 63),(R u63 Z2827 63)⟩,Z4246⟩,⟨⟨(R (R Z807 u78 78) u79 79),Z5383,(R (R Z807 u78 78) u79 79),(R (R Z807 u78 78) u79 79)⟩,⟨Z1834,Z6184,Z1834,Z1834⟩,⟨(R (R (R Z3118 u108 108) u116 116) u122 122),(R Z7796 u116 116),(R (R (R Z3118 u108 108) u116 116) u122 122),(R (R (R Z3118 u108 108) u116 116) u122 122)⟩,(R Z4643 u109 109)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4878 u109 109),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1114,(R Z5554 u93 93),Z1114,Z1114⟩,⟨Z2233,Z6632,Z2233,Z2233⟩,Z3564⟩,⟨⟨(R u71 Z362 71),(R Z4988 u78 78),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1320,(R Z5682 u109 109),Z1320,Z1320⟩,⟨Z2564,(R (R Z6928 u77 77) u108 108),Z2564,Z2564⟩,Z3859⟩,⟨⟨Z583,(R Z5261 u102 102),Z583,Z583⟩,⟨(R u65 Z1689 65),(R Z5835 u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2878,(R Z7520 u116 116),Z2878,Z2878⟩,(R Z4338 u109 109)⟩,⟨⟨Z864,(R Z5424 u93 93),Z864,Z864⟩,⟨Z1893,(R Z6272 u77 77),Z1893,Z1893⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z4737 u78 78) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4923 u78 78) u93 93),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1149 7),(R Z5587 u102 102),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2261,(R (R Z6738 u28 28) u92 92),Z2261,Z2261⟩,Z3616⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5008 u78 78) u102 102) u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1387,Z5705,Z1387,Z1387⟩,⟨Z2632,(R Z7061 u77 77),Z2632,Z2632⟩,(R Z3974 u78 78)⟩,⟨⟨Z657,(R Z5328 u93 93),Z657,Z657⟩,⟨(R u106 Z1753 106),(R Z5968 u77 77),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u121 Z2956 121),(R (R Z7649 u28 28) u92 92),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4457⟩,⟨⟨(R u84 Z906 84),(R Z5450 u117 117),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z6360,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,Z3328,Z4782⟩⟩,⟨⟨⟨Z189,(R Z4949 u78 78),Z189,Z189⟩,⟨(R Z1205 u20 20),Z5619,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2401,Z6793,Z2401,Z2401⟩,Z3722⟩,⟨⟨(R u106 Z486 106),(R Z5037 u78 78),(R u106 Z486 106),(R u106 Z486 106)⟩,⟨Z1553,(R (R Z5734 u102 102) u117 117),Z1553,Z1553⟩,⟨Z2677,(R (R Z7248 u28 28) u92 92),Z2677,Z2677⟩,(R (R Z4067 u78 78) u93 93)⟩,⟨⟨Z764,Z5354,Z764,Z764⟩,⟨Z1805,Z6048,Z1805,Z1805⟩,⟨(R u63 (R u57 Z3031 57) 63),(R (R (R Z7746 u28 28) u92 92) u116 116),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,(R Z4546 u102 102)⟩,⟨⟨Z961,(R (R Z5484 u109 109) u117 117),Z961,Z961⟩,⟨(R u104 (R Z2077 u102 102) 104),Z6448,(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,Z3390,(R Z4819 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4855 u102 102) u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R (R Z1074 u69 69) u93 93) u117 117),(R Z5527 u93 93),(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨Z2189,(R (R (R Z6556 u28 28) u92 92) u108 108),Z2189,Z2189⟩,Z3503⟩,⟨⟨(R u71 Z328 71),(R (R Z4974 u78 78) u93 93),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u57 Z1248 57),(R Z5658 u102 102),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2507,(R Z6852 u108 108),Z2507,Z2507⟩,Z3823⟩,⟨⟨Z551,(R Z5222 u93 93),Z551,Z551⟩,⟨Z1646,(R Z5811 u117 117),Z1646,Z1646⟩,⟨(R u63 Z2836 63),(R (R Z7424 u28 28) u92 92),(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z4286⟩,⟨⟨(R u1 Z814 1),(R (R Z5393 u109 109) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u104 Z1845 104),Z6208,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R (R (R (R Z3123 u92 92) u108 108) u116 116) u122 122),(R (R Z7828 u108 108) u116 116),(R (R (R (R Z3123 u92 92) u108 108) u116 116) u122 122),(R (R (R (R Z3123 u92 92) u108 108) u116 116) u122 122)⟩,Z4662⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4883,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1126,(R (R (R Z5562 u93 93) u109 109) u117 117),Z1126,Z1126⟩,⟨(R Z2238 u108 108),Z6652,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3570⟩,⟨⟨(R u71 Z366 71),(R (R Z4994 u78 78) u109 109),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1337 u92 92) u122 122),Z5688,(R (R Z1337 u92 92) u122 122),(R (R Z1337 u92 92) u122 122)⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z6978 u108 108),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3863⟩,⟨⟨(R (R Z597 u92 92) u108 108),(R Z5266 u102 102),(R (R Z597 u92 92) u108 108),(R (R Z597 u92 92) u108 108)⟩,⟨(R u65 Z1698 65),Z5845,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2902 u40 40) u54 54) u64 64),(R (R (R Z7593 u28 28) u92 92) u108 108),(R (R (R Z2902 u40 40) u54 54) u64 64),(R (R (R Z2902 u40 40) u54 54) u64 64)⟩,Z4362⟩,⟨⟨Z884,(R Z5428 u93 93),Z884,Z884⟩,⟨(R (R (R (R Z1921 u69 69) u102 102) u109 109) u117 117),Z6300,(R (R (R (R Z1921 u69 69) u102 102) u109 109) u117 117),(R (R (R (R Z1921 u69 69) u102 102) u109 109) u117 117)⟩,(R u126 Z3304 126),(R Z4742 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4929 u78 78) u109 109),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1165 71),Z5593,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u46 Z2297 46),Z6753,(R u46 Z2297 46),(R u46 Z2297 46)⟩,Z3641⟩,⟨⟨Z440,(R Z5022 u78 78),Z440,Z440⟩,⟨(R Z1391 u92 92),(R Z5720 u102 102),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R Z2660 u116 116),(R Z7080 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,(R Z3994 u93 93)⟩,⟨⟨(R u46 Z665 46),(R Z5335 u93 93),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1765,Z5988,Z1765,Z1765⟩,⟨(R u121 Z2960 121),(R (R Z7690 u28 28) u92 92),(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4478⟩,⟨⟨Z915,(R Z5457 u102 102),Z915,Z915⟩,⟨(R u71 Z2018 71),Z6380,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3339,Z4792⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4954 u78 78),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1213 84),(R (R Z5628 u109 109) u117 117),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u63 Z2418 63),Z6807,(R u63 Z2418 63),(R u63 Z2418 63)⟩,Z3753⟩,⟨⟨Z514,(R Z5042 u78 78),Z514,Z514⟩,⟨(R u63 Z1566 63),(R Z5740 u102 102),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2735,(R (R (R Z7255 u28 28) u92 92) u116 116),Z2735,Z2735⟩,(R (R Z4079 u78 78) u102 102)⟩,⟨⟨Z774,Z5358,Z774,Z774⟩,⟨Z1815,(R (R Z6064 u28 28) u92 92),Z1815,Z1815⟩,⟨(R u121 Z3047 121),(R (R Z7753 u28 28) u92 92),(R u121 Z3047 121),(R u121 Z3047 121)⟩,Z4598⟩,⟨⟨(R u84 Z1002 84),Z5489,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u104 Z2081 104),Z6464,(R u104 Z2081 104),(R u104 Z2081 104)⟩,Z3422,Z4833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4841 u109 109),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R (R u84 Z1020 84) u92 92) u116 116),Z5500,(R (R (R u84 Z1020 84) u92 92) u116 116),(R (R (R u84 Z1020 84) u92 92) u116 116)⟩,⟨(R Z2105 u42 42),(R Z6488 u116 116),(R Z2105 u42 42),(R Z2105 u42 42)⟩,Z3437⟩,⟨⟨(R (R Z294 u69 69) u78 78),(R Z4960 u78 78),(R (R Z294 u69 69) u78 78),(R (R Z294 u69 69) u78 78)⟩,⟨Z1223,Z5635,Z1223,Z1223⟩,⟨(R (R (R Z2451 u79 79) u109 109) u127 127),(R Z6827 u116 116),(R (R (R Z2451 u79 79) u109 109) u127 127),(R (R (R Z2451 u79 79) u109 109) u127 127)⟩,Z3778⟩,⟨⟨Z529,(R Z5048 u78 78),Z529,Z529⟩,⟨(R (R Z1604 u79 79) u127 127),(R Z5750 u102 102),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7287 u108 108),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R Z4109 u78 78)⟩,⟨⟨Z783,(R Z5366 u102 102),Z783,Z783⟩,⟨Z1821,(R Z6096 u116 116),Z1821,Z1821⟩,⟨(R Z3069 u127 127),(R Z7778 u108 108),(R Z3069 u127 127),(R Z3069 u127 127)⟩,(R Z4622 u109 109)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4870,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1082,(R (R Z5536 u93 93) u102 102),Z1082,Z1082⟩,⟨Z2207,Z6576,Z2207,Z2207⟩,Z3528⟩,⟨⟨(R u7 Z335 7),(R (R Z4980 u78 78) u102 102),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1277 121),Z5673,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2535 121),(R Z6861 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3830⟩,⟨⟨Z561,Z5235,Z561,Z561⟩,⟨(R Z1657 u92 92),(R Z5825 u109 109),(R Z1657 u92 92),(R Z1657 u92 92)⟩,⟨Z2858,(R (R (R Z7451 u28 28) u92 92) u116 116),Z2858,Z2858⟩,(R Z4313 u93 93)⟩,⟨⟨(R u65 Z843 65),Z5400,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1871,(R Z6236 u77 77),Z1871,Z1871⟩,⟨(R u126 Z3203 126),(R (R Z7851 u108 108) u116 116),(R u126 Z3203 126),(R u126 Z3203 126)⟩,Z4686⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4891,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1137 7),(R Z5569 u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2248,(R Z6692 u108 108),Z2248,Z2248⟩,Z3591⟩,⟨⟨Z387,(R Z4999 u78 78),Z387,Z387⟩,⟨Z1358,Z5695,Z1358,Z1358⟩,⟨(R Z2611 u122 122),Z7001,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3880⟩,⟨⟨Z620,(R Z5290 u109 109),Z620,Z620⟩,⟨Z1712,(R Z5858 u117 117),Z1712,Z1712⟩,⟨(R Z2926 u116 116),(R Z7601 u108 108),(R Z2926 u116 116),(R Z2926 u116 116)⟩,(R Z4399 u93 93)⟩,⟨⟨Z897,Z5436,Z897,Z897⟩,⟨(R u7 Z1990 7),Z6324,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3319,(R (R Z4747 u78 78) u117 117)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4939 u78 78),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u71 Z1174 71),(R (R Z5600 u102 102) u109 109),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z6767 u77 77),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3649⟩,⟨⟨(R Z462 u42 42),(R (R Z5029 u78 78) u109 109),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5726 u102 102) u109 109),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2665,(R (R Z7192 u28 28) u92 92),Z2665,Z2665⟩,(R Z4018 u109 109)⟩,⟨⟨(R u7 Z716 7),Z5343,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1790,(R Z6016 u108 108),Z1790,Z1790⟩,⟨Z3018,(R (R Z7728 u108 108) u116 116),Z3018,Z3018⟩,Z4502⟩,⟨⟨Z943,(R Z5473 u109 109),Z943,Z943⟩,⟨(R u104 Z2061 104),(R (R Z6412 u28 28) u92 92),(R u104 Z2061 104),(R u104 Z2061 104)⟩,Z3372,Z4804⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4846,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1032,(R (R Z5513 u93 93) u109 109),Z1032,Z1032⟩,⟨(R u121 Z2123 121),Z6508,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3469⟩,⟨⟨(R (R (R Z298 u69 69) u78 78) u102 102),(R Z4964 u78 78),(R (R (R Z298 u69 69) u78 78) u102 102),(R (R (R Z298 u69 69) u78 78) u102 102)⟩,⟨(R u84 Z1227 84),(R Z5643 u117 117),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u46 Z2455 46),(R Z6835 u108 108),(R u46 Z2455 46),(R u46 Z2455 46)⟩,Z3786⟩,⟨⟨Z543,Z5205,Z543,Z543⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5793 u109 109),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2821 u102 102) u117 117),(R (R (R Z7333 u28 28) u77 77) u92 92),(R (R Z2821 u102 102) u117 117),(R (R Z2821 u102 102) u117 117)⟩,Z4195⟩,⟨⟨Z804,(R Z5370 u102 102),Z804,Z804⟩,⟨Z1828,Z6168,Z1828,Z1828⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7791 u108 108),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,(R (R Z4633 u109 109) u117 117)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4874,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1103,(R (R Z5540 u93 93) u102 102),Z1103,Z1103⟩,⟨Z2214,(R Z6596 u116 116),Z2214,Z2214⟩,Z3547⟩,⟨⟨(R u7 Z340 7),(R Z4985 u78 78),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5678,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2548 121),(R (R Z6891 u28 28) u92 92),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3837⟩,⟨⟨Z573,Z5253,Z573,Z573⟩,⟨(R u1 Z1668 1),(R Z5830 u109 109),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z7508 u108 108),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,Z4322⟩,⟨⟨(R u65 Z854 65),(R Z5419 u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1879,(R (R (R Z6256 u28 28) u77 77) u92 92),Z1879,Z1879⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64),Z4722⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4899 u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1145 7),(R Z5578 u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2252,(R Z6712 u116 116),Z2252,Z2252⟩,Z3613⟩,⟨⟨(R u1 Z398 1),(R (R Z5005 u78 78) u102 102),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1384,Z5700,Z1384,Z1384⟩,⟨Z2620,(R Z7037 u77 77),Z2620,Z2620⟩,Z3884⟩,⟨⟨Z653,Z5305,Z653,Z653⟩,⟨Z1741,(R Z5869 u117 117),Z1741,Z1741⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7639 u108 108),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4434⟩,⟨⟨(R u84 Z903 84),Z5441,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u7 Z1996 7),Z6348,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3323,Z4775⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4945 u78 78),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1197,(R (R Z5604 u102 102) u117 117),Z1197,Z1197⟩,⟨(R u62 (R u46 Z2364 46) 62),(R (R Z6783 u28 28) u92 92),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3663⟩,⟨⟨Z480,(R (R Z5033 u78 78) u109 109),Z480,Z480⟩,⟨(R u126 Z1541 126),(R (R Z5730 u102 102) u109 109),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2671,(R (R Z7238 u28 28) u92 92),Z2671,Z2671⟩,Z4042⟩,⟨⟨(R u7 Z723 7),Z5347,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1796,Z6032,Z1796,Z1796⟩,⟨(R u57 Z3022 57),(R (R Z7738 u28 28) u92 92),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4531 u102 102)⟩,⟨⟨(R u84 Z950 84),(R Z5481 u109 109),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u104 Z2074 104),(R Z6436 u108 108),(R u104 Z2074 104),(R u104 Z2074 104)⟩,Z3384,(R Z4813 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4852 u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1070 u69 69) u93 93),(R (R Z5521 u93 93) u102 102),(R (R Z1070 u69 69) u93 93),(R (R Z1070 u69 69) u93 93)⟩,⟨(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R (R Z6536 u28 28) u92 92),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122)⟩,Z3498⟩,⟨⟨(R u71 Z319 71),(R (R Z4970 u78 78) u93 93),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u57 Z1239 57),(R (R Z5655 u102 102) u109 109),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u104 Z2489 104),(R (R (R Z6844 u28 28) u92 92) u108 108),(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3805⟩,⟨⟨Z547,Z5215,Z547,Z547⟩,⟨Z1634,(R Z5798 u117 117),Z1634,Z1634⟩,⟨(R u63 Z2830 63),(R (R (R Z7361 u28 28) u77 77) u92 92),(R u63 Z2830 63),(R u63 Z2830 63)⟩,Z4254⟩,⟨⟨(R (R Z808 u78 78) u79 79),Z5384,(R (R Z808 u78 78) u79 79),(R (R Z808 u78 78) u79 79)⟩,⟨Z1838,Z6188,Z1838,Z1838⟩,⟨(R (R (R Z3119 u92 92) u116 116) u122 122),(R Z7799 u108 108),(R (R (R Z3119 u92 92) u116 116) u122 122),(R (R (R Z3119 u92 92) u116 116) u122 122)⟩,Z4650⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4879 u109 109) u117 117),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1123,(R (R Z5559 u93 93) u109 109),Z1123,Z1123⟩,⟨Z2234,(R Z6640 u108 108),Z2234,Z2234⟩,Z3566⟩,⟨⟨(R u71 Z363 71),(R Z4989 u78 78),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1322,(R Z5684 u109 109),Z1322,Z1322⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6942 u108 108),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3860⟩,⟨⟨(R Z593 u92 92),(R Z5262 u102 102),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u65 Z1692 65),Z5838,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2885,Z7531,Z2885,Z2885⟩,Z4342⟩,⟨⟨Z869,(R Z5425 u93 93),Z869,Z869⟩,⟨Z1895,(R Z6284 u77 77),Z1895,Z1895⟩,(R u126 Z3301 126),(R Z4738 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4925 u78 78),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1158 71),(R Z5590 u109 109),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2262,Z6741,Z2262,Z2262⟩,Z3619⟩,⟨⟨(R u65 Z427 65),(R (R Z5009 u78 78) u102 102),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1388 u92 92),(R (R Z5717 u102 102) u109 109),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2634,(R (R Z7064 u77 77) u108 108),Z2634,Z2634⟩,Z3982⟩,⟨⟨(R u46 Z659 46),(R (R Z5329 u93 93) u102 102),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1754,Z5972,Z1754,Z1754⟩,⟨(R u121 Z2957 121),Z7652,(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4459⟩,⟨⟨Z908,Z5451,Z908,Z908⟩,⟨(R u104 (R u71 Z2012 71) 104),(R (R Z6364 u28 28) u92 92),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,Z3333,Z4787⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4950 u78 78),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1207 u20 20),(R Z5621 u117 117),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u63 Z2404 63),Z6799,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3727⟩,⟨⟨(R Z487 u78 78),(R (R Z5038 u78 78) u117 117),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1554,(R Z5735 u102 102),Z1554,Z1554⟩,⟨Z2678,(R (R Z7250 u28 28) u92 92),Z2678,Z2678⟩,(R Z4070 u78 78)⟩,⟨⟨Z770,(R Z5355 u109 109),Z770,Z770⟩,⟨Z1808,Z6052,Z1808,Z1808⟩,⟨(R u57 Z3032 57),(R (R (R Z7750 u28 28) u92 92) u108 108),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4547 u102 102)⟩,⟨⟨Z969,(R Z5485 u109 109),Z969,Z969⟩,⟨(R u104 (R Z2078 u102 102) 104),Z6452,(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,Z3413,(R Z4821 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4856 u102 102),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R (R Z1075 u69 69) u93 93) u117 117),(R Z5529 u93 93),(R (R (R Z1075 u69 69) u93 93) u117 117),(R (R (R Z1075 u69 69) u93 93) u117 117)⟩,⟨Z2190,(R (R Z6560 u28 28) u92 92),Z2190,Z2190⟩,Z3505⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4975 u78 78) u93 93) u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1265 121),(R (R Z5659 u102 102) u117 117),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u57 Z2509 57),Z6853,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3826⟩,⟨⟨Z553,(R (R Z5227 u93 93) u109 109),Z553,Z553⟩,⟨(R Z1653 u92 92),(R Z5812 u117 117),(R Z1653 u92 92),(R Z1653 u92 92)⟩,⟨(R u63 Z2839 63),(R (R Z7444 u28 28) u92 92),(R u63 Z2839 63),(R u63 Z2839 63)⟩,Z4290⟩,⟨⟨(R u1 Z817 1),(R Z5394 u109 109),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1848,Z6212,Z1848,Z1848⟩,⟨(R u126 Z3195 126),(R Z7829 u108 108),(R u126 Z3195 126),(R u126 Z3195 126)⟩,Z4666⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4884,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1128,(R (R Z5563 u93 93) u109 109),Z1128,Z1128⟩,⟨(R Z2239 u108 108),(R Z6660 u108 108),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3572⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z4995 u78 78),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R (R Z1338 u92 92) u122 122),Z5690,(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨Z2596,(R Z6980 u116 116),Z2596,Z2596⟩,Z3864⟩,⟨⟨(R (R Z598 u92 92) u108 108),(R Z5277 u109 109),(R (R Z598 u92 92) u108 108),(R (R Z598 u92 92) u108 108)⟩,⟨(R u65 Z1700 65),(R Z5847 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2904 u40 40) u54 54) u64 64),(R (R Z7594 u28 28) u92 92),(R (R (R Z2904 u40 40) u54 54) u64 64),(R (R (R Z2904 u40 40) u54 54) u64 64)⟩,(R Z4370 u93 93)⟩,⟨⟨(R u84 Z891 84),(R Z5429 u93 93),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R (R (R Z1922 u69 69) u102 102) u109 109) u117 117),Z6304,(R (R (R (R Z1922 u69 69) u102 102) u109 109) u117 117),(R (R (R (R Z1922 u69 69) u102 102) u109 109) u117 117)⟩,(R u126 Z3305 126),(R (R Z4743 u78 78) u109 109)⟩⟩,⟨⟨⟨Z141,(R Z4932 u78 78),Z141,Z141⟩,⟨(R u71 Z1167 71),(R Z5594 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u46 Z2299 46),(R (R Z6754 u28 28) u92 92),(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3642⟩,⟨⟨Z443,(R Z5023 u78 78),Z443,Z443⟩,⟨(R Z1392 u92 92),(R (R Z5721 u102 102) u117 117),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R Z2661 u116 116),(R (R Z7128 u28 28) u92 92),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3998⟩,⟨⟨(R u46 Z667 46),(R Z5337 u93 93),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1767,(R (R Z5992 u28 28) u92 92),Z1767,Z1767⟩,⟨(R u121 Z2961 121),(R (R (R Z7693 u28 28) u92 92) u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4485⟩,⟨⟨Z917,(R Z5458 u102 102),Z917,Z917⟩,⟨(R u71 Z2019 71),Z6392,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3341,Z4794⟩⟩,⟨⟨⟨Z259,(R (R Z4955 u78 78) u102 102),Z259,Z259⟩,⟨(R u84 Z1215 84),(R Z5629 u109 109),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2423,(R (R Z6808 u28 28) u92 92),Z2423,Z2423⟩,Z3756⟩,⟨⟨Z515,(R (R Z5043 u78 78) u117 117),Z515,Z515⟩,⟨(R u63 Z1571 63),(R Z5741 u102 102),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2738,Z7258,Z2738,Z2738⟩,(R Z4086 u78 78)⟩,⟨⟨Z777,Z5360,Z777,Z777⟩,⟨Z1816,Z6068,Z1816,Z1816⟩,⟨(R u121 Z3048 121),(R (R (R Z7755 u28 28) u92 92) u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4602⟩,⟨⟨(R u84 Z1008 84),Z5491,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u104 (R Z2082 u102 102) 104),Z6468,(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,Z3425,(R Z4834 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4842,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R (R u84 Z1021 84) u92 92) u116 116),(R Z5509 u93 93),(R (R (R u84 Z1021 84) u92 92) u116 116),(R (R (R u84 Z1021 84) u92 92) u116 116)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6492,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,Z3443⟩,⟨⟨(R (R (R Z295 u69 69) u78 78) u102 102),(R Z4961 u78 78),(R (R (R Z295 u69 69) u78 78) u102 102),(R (R (R Z295 u69 69) u78 78) u102 102)⟩,⟨Z1224,(R Z5639 u117 117),Z1224,Z1224⟩,⟨(R (R Z2452 u79 79) u127 127),Z6830,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,Z3780⟩,⟨⟨Z535,(R (R Z5051 u78 78) u117 117),Z535,Z535⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),(R Z5789 u109 109),(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨(R u126 Z2809 126),(R (R Z7288 u108 108) u116 116),(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R Z4111 u78 78)⟩,⟨⟨Z784,(R Z5367 u102 102),Z784,Z784⟩,⟨Z1822,Z6100,Z1822,Z1822⟩,⟨Z3071,Z7779,Z3071,Z3071⟩,(R Z4627 u109 109)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4871,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1088,(R (R Z5537 u93 93) u102 102),Z1088,Z1088⟩,⟨Z2210,Z6580,Z2210,Z2210⟩,Z3534⟩,⟨⟨(R u7 Z336 7),(R Z4982 u78 78),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1282 u93 93),Z5674,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u121 Z2541 121),(R Z6865 u108 108),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3832⟩,⟨⟨Z564,(R Z5236 u102 102),Z564,Z564⟩,⟨(R Z1658 u92 92),(R Z5826 u109 109),(R Z1658 u92 92),(R Z1658 u92 92)⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z7457 u108 108),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,(R Z4314 u93 93)⟩,⟨⟨(R u65 Z845 65),Z5403,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1873,(R Z6240 u77 77),Z1873,Z1873⟩,(R u126 Z3208 126),Z4698⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4892,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1139 7),(R Z5574 u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2249,(R Z6700 u108 108),Z2249,Z2249⟩,Z3593⟩,⟨⟨(R u1 Z389 1),(R Z5000 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1363 u28 28),Z5696,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2612 u116 116) u122 122),(R Z7007 u116 116),(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,Z3881⟩,⟨⟨Z621,Z5295,Z621,Z621⟩,⟨Z1724,Z5860,Z1724,Z1724⟩,⟨(R u57 Z2941 57),(R Z7603 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4407 u93 93) u117 117)⟩,⟨⟨Z899,Z5437,Z899,Z899⟩,⟨(R u7 Z1992 7),Z6328,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3320,(R Z4748 u78 78)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4941 u78 78) u102 102),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u71 Z1175 71),(R Z5601 u102 102),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z6768 u77 77),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,Z3651⟩,⟨⟨Z469,(R (R Z5030 u78 78) u109 109),Z469,Z469⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5727 u102 102) u109 109),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2667,(R Z7198 u108 108),Z2667,Z2667⟩,Z4026⟩,⟨⟨(R u7 Z719 7),(R Z5344 u109 109),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1791,Z6020,Z1791,Z1791⟩,⟨(R u63 (R u57 Z3019 57) 63),(R (R Z7734 u28 28) u92 92),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,Z4506⟩,⟨⟨(R u84 Z945 84),(R Z5477 u117 117),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u104 Z2062 104),Z6416,(R u104 Z2062 104),(R u104 Z2062 104)⟩,Z3373,(R Z4805 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4847,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1044,(R Z5515 u93 93),Z1044,Z1044⟩,⟨(R u121 Z2125 121),Z6512,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3470⟩,⟨⟨(R u7 Z315 7),(R (R Z4966 u78 78) u93 93),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1228,Z5644,Z1228,Z1228⟩,⟨(R u46 Z2458 46),(R (R Z6839 u28 28) u92 92),(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3787⟩,⟨⟨(R Z544 u79 79),(R Z5208 u93 93),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5794 u109 109),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2825,(R (R (R Z7356 u28 28) u77 77) u92 92),Z2825,Z2825⟩,(R Z4199 u93 93)⟩,⟨⟨(R (R Z805 u78 78) u79 79),(R Z5371 u102 102),(R (R Z805 u78 78) u79 79),(R (R Z805 u78 78) u79 79)⟩,⟨Z1832,(R Z6172 u77 77),Z1832,Z1832⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z7792 u108 108) u116 116),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,(R (R Z4634 u109 109) u117 117)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4876 u109 109),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1105,(R (R Z5551 u93 93) u109 109),Z1105,Z1105⟩,⟨Z2226,Z6600,Z2226,Z2226⟩,Z3550⟩,⟨⟨(R u7 Z342 7),(R Z4986 u78 78),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5680 u109 109),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2556 u117 117),(R Z6897 u108 108),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3854⟩,⟨⟨Z574,(R Z5259 u102 102),Z574,Z574⟩,⟨(R u1 Z1672 1),(R (R Z5832 u109 109) u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2876 u127 127),(R Z7510 u116 116),(R Z2876 u127 127),(R Z2876 u127 127)⟩,(R Z4326 u102 102)⟩,⟨⟨(R u65 Z856 65),(R (R Z5420 u93 93) u102 102),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1885,(R Z6260 u77 77),Z1885,Z1885⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z4734 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4901,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1146 7),(R (R Z5581 u93 93) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2259,Z6731,Z2259,Z2259⟩,Z3614⟩,⟨⟨(R u65 Z415 65),(R (R Z5006 u78 78) u102 102),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1385,(R Z5702 u117 117),Z1385,Z1385⟩,⟨Z2623,(R (R Z7043 u28 28) u92 92),Z2623,Z2623⟩,Z3885⟩,⟨⟨Z654,(R Z5316 u102 102),Z654,Z654⟩,⟨(R u106 Z1746 106),Z5956,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u121 Z2954 121),(R Z7641 u116 116),(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4442⟩,⟨⟨(R u84 Z904 84),(R Z5443 u102 102),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u7 Z1997 7),Z6352,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3326,Z4777⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4946 u78 78),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1198,(R Z5605 u102 102),Z1198,Z1198⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z6789 u108 108),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,Z3703⟩,⟨⟨(R u106 Z481 106),(R (R Z5034 u78 78) u109 109),(R u106 Z481 106),(R u106 Z481 106)⟩,⟨(R u126 Z1544 126),(R Z5732 u102 102),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2672,Z7241,Z2672,Z2672⟩,(R Z4058 u78 78)⟩,⟨⟨(R u7 Z725 7),Z5349,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1797,(R Z6040 u77 77),Z1797,Z1797⟩,⟨(R u63 (R u57 Z3029 57) 63),(R (R (R Z7739 u28 28) u92 92) u116 116),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,(R Z4535 u102 102)⟩,⟨⟨(R u84 Z952 84),(R Z5482 u109 109),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u104 Z2075 104),Z6440,(R u104 Z2075 104),(R u104 Z2075 104)⟩,Z3385,(R Z4817 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4853 u102 102),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1072 u69 69) u117 117),(R Z5525 u93 93),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R Z6544 u28 28) u92 92),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,Z3500⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4971 u78 78) u93 93) u109 109),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u57 Z1242 57),(R Z5656 u102 102),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u104 Z2500 104),(R (R Z6845 u28 28) u92 92),(R u104 Z2500 104),(R u104 Z2500 104)⟩,Z3806⟩,⟨⟨Z548,(R Z5218 u117 117),Z548,Z548⟩,⟨Z1640,Z5799,Z1640,Z1640⟩,⟨(R u63 Z2833 63),(R (R Z7413 u28 28) u92 92),(R u63 Z2833 63),(R u63 Z2833 63)⟩,Z4263⟩,⟨⟨(R Z809 u79 79),(R Z5391 u109 109),(R Z809 u79 79),(R Z809 u79 79)⟩,⟨(R Z1839 u40 40),(R (R Z6196 u28 28) u92 92),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R (R (R Z3120 u92 92) u108 108) u122 122),(R Z7801 u116 116),(R (R (R Z3120 u92 92) u108 108) u122 122),(R (R (R Z3120 u92 92) u108 108) u122 122)⟩,Z4654⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4880 u109 109),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1124,(R (R Z5560 u93 93) u109 109),Z1124,Z1124⟩,⟨(R Z2236 u108 108),Z6644,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3568⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R Z4991 u78 78) u102 102),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1331,(R Z5685 u109 109),Z1331,Z1331⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6955 u108 108),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3861⟩,⟨⟨(R Z594 u108 108),(R Z5263 u102 102),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u65 Z1694 65),Z5840,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2899 u40 40) u54 54) u64 64),(R Z7566 u116 116),(R (R (R Z2899 u40 40) u54 54) u64 64),(R (R (R Z2899 u40 40) u54 54) u64 64)⟩,Z4346⟩,⟨⟨Z873,(R Z5426 u93 93),Z873,Z873⟩,⟨Z1897,(R (R Z6288 u77 77) u116 116),Z1897,Z1897⟩,(R u126 Z3302 126),(R Z4739 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4926 u78 78) u102 102),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1161 71),Z5591,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2264 u42 42),(R Z6744 u108 108),(R Z2264 u42 42),(R Z2264 u42 42)⟩,Z3620⟩,⟨⟨(R u65 Z428 65),(R (R Z5010 u78 78) u102 102),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1389 u92 92),(R Z5718 u102 102),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2637,(R (R Z7072 u28 28) u92 92),Z2637,Z2637⟩,Z3986⟩,⟨⟨(R u46 Z661 46),(R (R Z5332 u93 93) u109 109),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R u106 Z1758 106),Z5980,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u121 Z2958 121),(R Z7676 u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4462⟩,⟨⟨Z909,(R Z5455 u102 102),Z909,Z909⟩,⟨(R u104 (R u71 Z2013 71) 104),Z6368,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,Z3335,Z4790⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4952 u78 78) u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1209 84),(R Z5626 u109 109),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u63 Z2407 63),Z6800,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3739⟩,⟨⟨Z493,(R Z5039 u78 78),Z493,Z493⟩,⟨(R u63 Z1557 63),(R Z5736 u102 102),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2680,(R (R (R Z7253 u28 28) u92 92) u108 108),Z2680,Z2680⟩,(R Z4071 u78 78)⟩,⟨⟨Z771,Z5356,Z771,Z771⟩,⟨Z1813,Z6056,Z1813,Z1813⟩,⟨(R u57 Z3034 57),(R (R Z7751 u28 28) u92 92),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4590 u109 109)⟩,⟨⟨(R u84 Z997 84),(R Z5486 u109 109),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u104 (R Z2079 u102 102) 104),(R (R Z6456 u28 28) u92 92),(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,Z3415,Z4829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4857 u102 102),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1076,(R Z5530 u93 93),Z1076,Z1076⟩,⟨Z2194,(R (R (R Z6564 u28 28) u92 92) u116 116),Z2194,Z2194⟩,Z3517⟩,⟨⟨(R u71 Z332 71),(R (R Z4976 u78 78) u93 93),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1270 121),(R Z5660 u102 102),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2512 57),Z6855,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3827⟩,⟨⟨Z555,(R Z5230 u93 93),Z555,Z555⟩,⟨(R Z1654 u92 92),(R Z5818 u109 109),(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R u63 Z2840 63),(R (R Z7446 u28 28) u92 92),(R u63 Z2840 63),(R u63 Z2840 63)⟩,Z4291⟩,⟨⟨(R u1 Z823 1),(R Z5395 u109 109),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u104 Z1851 104),(R Z6220 u108 108),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u126 Z3197 126),Z7831,(R u126 Z3197 126),(R u126 Z3197 126)⟩,Z4674⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4885 u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1129,(R (R Z5564 u93 93) u109 109),Z1129,Z1129⟩,⟨(R Z2240 u108 108),Z6664,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3575⟩,⟨⟨(R u71 Z368 71),(R Z4996 u78 78),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1339 u122 122),Z5691,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R (R Z2607 u116 116) u122 122),(R Z6988 u108 108),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,Z3866⟩,⟨⟨Z603,Z5278,Z603,Z603⟩,⟨(R u65 Z1701 65),Z5854,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u104 Z2914 104),(R (R (R Z7595 u28 28) u92 92) u116 116),(R u104 Z2914 104),(R u104 Z2914 104)⟩,(R Z4371 u93 93)⟩,⟨⟨(R u84 Z892 84),Z5431,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R (R Z1923 u69 69) u109 109) u117 117),Z6308,(R (R (R Z1923 u69 69) u109 109) u117 117),(R (R (R Z1923 u69 69) u109 109) u117 117)⟩,(R u126 Z3306 126),(R Z4744 u78 78)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4934 u78 78),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u71 Z1169 71),Z5595,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u46 Z2304 46),(R Z6760 u108 108),(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3644⟩,⟨⟨Z446,(R Z5024 u78 78),Z446,Z446⟩,⟨Z1393,(R Z5722 u102 102),Z1393,Z1393⟩,⟨(R Z2662 u116 116),(R (R (R Z7133 u28 28) u92 92) u108 108),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z4002⟩,⟨⟨(R u7 Z707 7),(R Z5338 u93 93),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1773,Z5996,Z1773,Z1773⟩,⟨(R u121 Z2962 121),(R (R Z7694 u28 28) u92 92),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4486⟩,⟨⟨(R Z938 u20 20),(R Z5459 u102 102),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u71 Z2021 71),Z6400,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3351,(R Z4799 u93 93)⟩⟩,⟨⟨⟨Z267,(R Z4957 u78 78),Z267,Z267⟩,⟨Z1217,Z5632,Z1217,Z1217⟩,⟨Z2432,Z6818,Z2432,Z2432⟩,Z3763⟩,⟨⟨Z519,(R Z5044 u78 78),Z519,Z519⟩,⟨Z1584,(R (R Z5743 u102 102) u117 117),Z1584,Z1584⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7261 u108 108),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R Z4087 u78 78)⟩,⟨⟨Z779,Z5361,Z779,Z779⟩,⟨Z1817,Z6076,Z1817,Z1817⟩,⟨(R u121 Z3058 121),(R (R (R Z7763 u28 28) u92 92) u108 108),(R u121 Z3058 121),(R u121 Z3058 121)⟩,Z4610⟩,⟨⟨(R (R u84 Z1017 84) u92 92),(R Z5495 u117 117),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨Z2083,Z6472,Z2083,Z2083⟩,Z3427,Z4835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4843,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R (R u84 Z1022 84) u92 92) u116 116),(R (R Z5510 u93 93) u102 102),(R (R (R u84 Z1022 84) u92 92) u116 116),(R (R (R u84 Z1022 84) u92 92) u116 116)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R (R Z6496 u28 28) u92 92),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z3445⟩,⟨⟨(R (R Z296 u69 69) u102 102),(R (R Z4962 u78 78) u117 117),(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,⟨(R u84 Z1225 84),Z5640,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R (R Z2453 u79 79) u109 109) u127 127),Z6832,(R (R (R Z2453 u79 79) u109 109) u127 127),(R (R (R Z2453 u79 79) u109 109) u127 127)⟩,Z3783⟩,⟨⟨(R Z540 u79 79),(R Z5054 u78 78),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1606,(R Z5790 u109 109),Z1606,Z1606⟩,⟨(R u126 Z2813 126),(R (R Z7303 u77 77) u108 108),(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R Z4114 u78 78)⟩,⟨⟨Z801,(R Z5368 u102 102),Z801,Z801⟩,⟨Z1826,(R Z6108 u77 77),Z1826,Z1826⟩,⟨Z3079,(R Z7780 u116 116),Z3079,Z3079⟩,(R Z4630 u109 109)⟩⟩,⟨⟨⟨Z35,(R Z4872 u117 117),Z35,Z35⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R (R Z5538 u93 93) u102 102) u117 117),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2212,(R Z6588 u108 108),Z2212,Z2212⟩,Z3545⟩,⟨⟨(R u7 Z337 7),(R (R Z4983 u78 78) u109 109),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1288,Z5675,Z1288,Z1288⟩,⟨(R u121 Z2542 121),(R Z6867 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3833⟩,⟨⟨(R Z569 u28 28),(R Z5239 u109 109),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1659,(R (R Z5828 u109 109) u117 117),Z1659,Z1659⟩,⟨(R (R Z2873 u117 117) u127 127),Z7471,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,Z4318⟩,⟨⟨(R u65 Z847 65),Z5409,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1874,(R Z6244 u77 77),Z1874,Z1874⟩,(R u126 (R (R Z3210 u110 110) u122 122) 126),Z4702⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4894 u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1141 7),(R Z5575 u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2250,(R Z6704 u116 116),Z2250,Z2250⟩,Z3594⟩,⟨⟨(R u1 Z392 1),(R (R Z5003 u78 78) u102 102),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1364 u28 28),(R Z5698 u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2613,(R (R Z7032 u108 108) u116 116),Z2613,Z2613⟩,Z3882⟩,⟨⟨Z623,Z5300,Z623,Z623⟩,⟨(R Z1734 u42 42),(R Z5864 u117 117),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u57 Z2946 57),Z7604,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4411 u93 93)⟩,⟨⟨(R u84 Z901 84),(R Z5439 u117 117),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u7 Z1993 7),(R Z6336 u108 108),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3321,(R Z4749 u78 78)⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4943 u78 78),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1182,(R Z5602 u102 102),Z1182,Z1182⟩,⟨(R u62 (R u46 Z2358 46) 62),(R (R (R Z6769 u28 28) u77 77) u92 92),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3656⟩,⟨⟨(R u106 Z470 106),(R (R Z5031 u78 78) u109 109),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R (R Z5728 u102 102) u109 109) u117 117),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2668,(R (R Z7217 u28 28) u92 92),Z2668,Z2668⟩,Z4030⟩,⟨⟨(R u7 Z720 7),Z5345,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1793,(R Z6024 u116 116),Z1793,Z1793⟩,⟨(R u57 Z3020 57),(R (R Z7735 u28 28) u92 92),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4518 u102 102)⟩,⟨⟨(R u84 Z947 84),Z5478,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u104 Z2064 104),Z6424,(R u104 Z2064 104),(R u104 Z2064 104)⟩,Z3375,(R Z4809 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4850 u102 102),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1046,(R (R Z5517 u93 93) u117 117),Z1046,Z1046⟩,⟨(R u106 Z2171 106),Z6524,(R u106 Z2171 106),(R u106 Z2171 106)⟩,Z3471⟩,⟨⟨(R u7 Z316 7),(R (R Z4967 u78 78) u93 93),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1232,(R Z5648 u117 117),Z1232,Z1232⟩,⟨Z2461,(R (R Z6841 u28 28) u92 92),Z2461,Z2461⟩,Z3789⟩,⟨⟨(R Z545 u79 79),Z5209,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5796,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2826,(R (R (R (R Z7358 u28 28) u77 77) u92 92) u108 108),Z2826,Z2826⟩,(R Z4210 u102 102)⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z5382 u109 109),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z1833,Z6176,Z1833,Z1833⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z7793 u108 108),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,(R (R Z4635 u109 109) u117 117)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4877 u109 109),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1108,(R Z5552 u93 93),Z1108,Z1108⟩,⟨Z2232,Z6628,Z2232,Z2232⟩,Z3563⟩,⟨⟨(R u71 Z361 71),(R (R Z4987 u78 78) u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5681 u109 109),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2560,(R (R Z6907 u28 28) u92 92),Z2560,Z2560⟩,Z3858⟩,⟨⟨Z577,(R (R Z5260 u102 102) u109 109),Z577,Z577⟩,⟨Z1680,(R (R Z5833 u109 109) u117 117),Z1680,Z1680⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z7518 u108 108),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,Z4334⟩,⟨⟨Z859,(R (R Z5423 u93 93) u109 109),Z859,Z859⟩,⟨Z1888,(R Z6268 u77 77),Z1888,Z1888⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z4735 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4922 u78 78),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1148 7),(R (R Z5582 u93 93) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2260,(R Z6732 u77 77),Z2260,Z2260⟩,Z3615⟩,⟨⟨(R u65 Z421 65),(R (R Z5007 u78 78) u102 102),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1386,(R Z5703 u117 117),Z1386,Z1386⟩,⟨Z2629,(R Z7049 u108 108),Z2629,Z2629⟩,Z3886⟩,⟨⟨(R u46 Z656 46),(R Z5319 u109 109),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R u106 Z1752 106),Z5964,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u121 Z2955 121),(R (R (R Z7648 u28 28) u92 92) u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4450⟩,⟨⟨(R u84 Z905 84),Z5448,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6356,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,Z3327,Z4779⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z4947 u78 78),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R Z1203 u20 20),Z5618,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u46 (R Z2370 u42 42) 46),Z6790,(R u46 (R Z2370 u42 42) 46),(R u46 (R Z2370 u42 42) 46)⟩,Z3716⟩,⟨⟨(R u106 Z482 106),(R Z5036 u78 78),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R (R Z1547 u78 78) u93 93),(R Z5733 u102 102),(R (R Z1547 u78 78) u93 93),(R (R Z1547 u78 78) u93 93)⟩,⟨Z2674,(R Z7244 u108 108),Z2674,Z2674⟩,(R Z4062 u78 78)⟩,⟨⟨Z758,(R Z5352 u102 102),Z758,Z758⟩,⟨Z1799,Z6044,Z1799,Z1799⟩,⟨(R u63 (R u57 Z3030 57) 63),(R (R Z7740 u28 28) u92 92),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩,(R (R Z4539 u102 102) u117 117)⟩,⟨⟨Z958,(R Z5483 u109 109),Z958,Z958⟩,⟨(R u104 Z2076 104),(R Z6444 u116 116),(R u104 Z2076 104),(R u104 Z2076 104)⟩,Z3388,(R (R Z4818 u93 93) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4854 u102 102),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R (R Z1073 u69 69) u93 93) u117 117),(R Z5526 u93 93),(R (R (R Z1073 u69 69) u93 93) u117 117),(R (R (R Z1073 u69 69) u93 93) u117 117)⟩,⟨(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R (R Z6548 u28 28) u92 92),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122)⟩,Z3501⟩,⟨⟨(R u71 Z322 71),(R (R Z4973 u78 78) u93 93),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u57 Z1245 57),(R Z5657 u102 102),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2503 u108 108) u110 110),(R (R (R Z6846 u28 28) u92 92) u116 116),(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,Z3821⟩,⟨⟨Z550,Z5219,Z550,Z550⟩,⟨Z1641,Z5800,Z1641,Z1641⟩,⟨(R u63 Z2834 63),Z7420,(R u63 Z2834 63),(R u63 Z2834 63)⟩,Z4278⟩,⟨⟨Z811,(R Z5392 u109 109),Z811,Z811⟩,⟨(R Z1841 u40 40),Z6200,(R Z1841 u40 40),(R Z1841 u40 40)⟩,⟨(R (R (R (R Z3121 u92 92) u108 108) u116 116) u122 122),(R (R Z7813 u108 108) u116 116),(R (R (R (R Z3121 u92 92) u108 108) u116 116) u122 122),(R (R (R (R Z3121 u92 92) u108 108) u116 116) u122 122)⟩,(R Z4658 u117 117)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4881 u109 109),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1125,(R (R Z5561 u93 93) u109 109),Z1125,Z1125⟩,⟨(R Z2237 u108 108),(R Z6648 u116 116),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3569⟩,⟨⟨(R u71 Z365 71),(R Z4993 u78 78),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1336 u92 92) u122 122),Z5687,(R (R Z1336 u92 92) u122 122),(R (R Z1336 u92 92) u122 122)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6957 u116 116),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3862⟩,⟨⟨(R (R Z596 u92 92) u108 108),(R Z5265 u102 102),(R (R Z596 u92 92) u108 108),(R (R Z596 u92 92) u108 108)⟩,⟨(R u65 Z1695 65),Z5844,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2900 u54 54) u64 64),(R (R Z7590 u28 28) u92 92),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,Z4350⟩,⟨⟨Z882,(R (R Z5427 u93 93) u117 117),Z882,Z882⟩,⟨(R (R (R Z1919 u69 69) u102 102) u109 109),(R Z6292 u77 77),(R (R (R Z1919 u69 69) u102 102) u109 109),(R (R (R Z1919 u69 69) u102 102) u109 109)⟩,(R u126 Z3303 126),(R (R Z4740 u78 78) u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4928 u78 78),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1163 71),Z5592,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2265 u42 42),(R Z6748 u77 77),(R Z2265 u42 42),(R Z2265 u42 42)⟩,Z3629⟩,⟨⟨(R Z436 u77 77),(R (R Z5021 u78 78) u109 109),(R Z436 u77 77),(R Z436 u77 77)⟩,⟨(R Z1390 u92 92),(R Z5719 u102 102),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2658,(R Z7078 u108 108),Z2658,Z2658⟩,Z3990⟩,⟨⟨Z663,(R Z5334 u93 93),Z663,Z663⟩,⟨(R Z1761 u102 102),Z5984,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u121 Z2959 121),(R Z7687 u116 116),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4470 u102 102)⟩,⟨⟨Z910,(R (R Z5456 u102 102) u109 109),Z910,Z910⟩,⟨(R u71 Z2016 71),Z6376,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3337,(R Z4791 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4953 u78 78),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1212,(R Z5627 u109 109),Z1212,Z1212⟩,⟨(R u63 Z2413 63),Z6805,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3743⟩,⟨⟨Z503,(R Z5040 u78 78),Z503,Z503⟩,⟨(R u63 Z1560 63),(R Z5738 u102 102),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2683,(R (R Z7254 u28 28) u92 92),Z2683,Z2683⟩,(R Z4074 u78 78)⟩,⟨⟨Z772,Z5357,Z772,Z772⟩,⟨Z1814,Z6060,Z1814,Z1814⟩,⟨(R u121 Z3046 121),(R (R (R Z7752 u28 28) u92 92) u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4594⟩,⟨⟨(R u84 Z999 84),Z5488,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u104 (R Z2080 u102 102) 104),Z6460,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,Z3417,Z4832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4868 u109 109),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1077,(R (R (R Z5534 u93 93) u102 102) u109 109),Z1077,Z1077⟩,⟨Z2196,(R (R Z6568 u28 28) u92 92),Z2196,Z2196⟩,Z3519⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u79 79),(R (R Z4977 u78 78) u93 93),(R (R u71 (R Z333 u69 69) 71) u79 79),(R (R u71 (R Z333 u69 69) 71) u79 79)⟩,⟨(R u121 Z1271 121),(R Z5661 u102 102),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2518 57),Z6856,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3828⟩,⟨⟨Z557,(R (R Z5231 u93 93) u117 117),Z557,Z557⟩,⟨(R Z1655 u92 92),(R Z5820 u109 109),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨Z2848,(R (R (R Z7449 u28 28) u92 92) u108 108),Z2848,Z2848⟩,Z4294⟩,⟨⟨(R u1 Z825 1),Z5397,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u104 Z1857 104),Z6224,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u126 Z3199 126),(R (R Z7838 u108 108) u116 116),(R u126 Z3199 126),(R u126 Z3199 126)⟩,(R Z4679 u117 117)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4886,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1132 7),(R Z5566 u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2241,(R Z6668 u116 116),Z2241,Z2241⟩,Z3579⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z4997 u78 78),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R (R Z1340 u92 92) u122 122),Z5693,(R (R Z1340 u92 92) u122 122),(R (R Z1340 u92 92) u122 122)⟩,⟨(R (R Z2608 u116 116) u122 122),(R Z6990 u116 116),(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,Z3868⟩,⟨⟨Z609,Z5280,Z609,Z609⟩,⟨(R u65 Z1703 65),Z5855,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u104 Z2920 104),(R (R Z7596 u28 28) u92 92),(R u104 Z2920 104),(R u104 Z2920 104)⟩,(R Z4386 u93 93)⟩,⟨⟨(R u84 Z894 84),(R Z5432 u102 102),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u46 Z1933 46),(R (R Z6312 u28 28) u92 92),(R u46 Z1933 46),(R u46 Z1933 46)⟩,Z3317,(R Z4745 u78 78)⟩⟩,⟨⟨⟨Z163,(R Z4937 u78 78),Z163,Z163⟩,⟨(R u71 Z1171 71),Z5596,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2310,(R Z6762 u116 116),Z2310,Z2310⟩,Z3645⟩,⟨⟨Z452,(R (R Z5025 u78 78) u117 117),Z452,Z452⟩,⟨Z1461,(R Z5723 u102 102),Z1461,Z1461⟩,⟨(R Z2663 u116 116),Z7152,(R Z2663 u116 116),(R Z2663 u116 116)⟩,(R Z4006 u102 102)⟩,⟨⟨(R u7 Z710 7),Z5340,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1787,Z6004,Z1787,Z1787⟩,⟨(R u121 Z2963 121),(R (R (R Z7695 u28 28) u92 92) u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4487⟩,⟨⟨(R Z940 u20 20),(R (R Z5460 u102 102) u117 117),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u71 Z2022 71),Z6404,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3353,Z4800⟩⟩,⟨⟨⟨Z268,(R (R Z4958 u78 78) u109 109),Z268,Z268⟩,⟨(R u84 Z1219 84),Z5633,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R Z2449 u79 79) u109 109),Z6822,(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,Z3775⟩,⟨⟨Z522,(R Z5045 u78 78),Z522,Z522⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R Z5744 u102 102),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7262,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R (R Z4091 u78 78) u109 109)⟩,⟨⟨Z780,(R Z5364 u102 102),Z780,Z780⟩,⟨Z1818,Z6080,Z1818,Z1818⟩,⟨(R u121 Z3059 121),(R (R (R (R Z7764 u28 28) u92 92) u108 108) u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩,Z4614⟩,⟨⟨(R (R (R u84 Z1018 84) u92 92) u116 116),Z5496,(R (R (R u84 Z1018 84) u92 92) u116 116),(R (R (R u84 Z1018 84) u92 92) u116 116)⟩,⟨(R u57 Z2095 57),(R Z6480 u108 108),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3428,(R Z4838 u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23605 ok23605)
