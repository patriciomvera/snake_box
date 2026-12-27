import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s34568 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 94563771711499) (lf 6494019617145101828134) (lf 90117)) (node (lf 127005338443943) (lf 981877084455125032) (lf 127005338443943) (lf 127005338443943)) (node (lf 129207314784459) (lf 1035944469373681748) (lf 129207314784459) (lf 129207314784459)) (node (lf 2023635) (lf 8781442889593360089100) (lf 2023635) (lf 2023635))) (node (node (lf 1663115) (lf 1117004867103031372) (lf 7453340386469849055280) (lf 1663115)) (node (lf 96768634470564) (lf 8634112148975479734316) (lf 96768634470564) (lf 96768634470564)) (node (lf 14698569875) (lf 1071933684980760588) (lf 14698569875) (lf 14698569875)) (node (lf 3391773) (lf 7969885233938512265236) (lf 3391773) (lf 3391773))) (node (node (lf 12013756563) (lf 8855193845887406506012) (lf 8191291226307494019142) (lf 12013756563)) (node (lf 12550824083) (lf 8855491096656953032756) (lf 12550824083) (lf 12550824083)) (node (lf 53332690034775) (lf 7231862342004387381256) (lf 53332690034775) (lf 53332690034775)) (node (lf 3391821) (lf 1044953870872805398) (lf 3391821) (lf 3391821))) (node (node (lf 2214846491) (lf 6641602578033813061672) (lf 2214846491) (lf 2214846491)) (node (lf 12953567408) (lf 8855419045659984740416) (lf 12953567408) (lf 12953567408)) (node (lf 9076870067985174806694) (lf 1044953869933281288) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3449251) (lf 909823886718533664) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1597579) (lf 981883680853491723) (lf 7969849215037097885734) (lf 1597579)) (node (lf 3288670217) (lf 8855491090059883266088) (lf 3288670217) (lf 3288670217)) (node (lf 114912724082885) (lf 123152013983830) (lf 114912724082885) (lf 114912724082885)) (node (lf 16712122584) (lf 7674737324360576057356) (lf 16712122584) (lf 16712122584))) (node (node (lf 7527046286980775231620) (lf 123154362794070) (lf 8781560002974881234992) (lf 7527046286980775231620)) (node (lf 12819243183) (lf 8265006135112823734324) (lf 12819243183) (lf 12819243183)) (node (lf 52232641372183) (lf 630578716770140168) (lf 52232641372183) (lf 52232641372183)) (node (lf 3162407) (lf 882787994900365334) (lf 3162407) (lf 3162407))) (node (node (lf 14295670933) (lf 8633886960198017777692) (lf 1044957173836922968) (lf 14295670933)) (node (lf 1396149972701069334) (lf 954865382295502906) (lf 1396149972701069334) (lf 1396149972701069334)) (node (lf 53332690018385) (lf 8191102041038283653128) (lf 53332690018385) (lf 53332690018385)) (node (lf 3490135) (lf 7674593216869081333786) (lf 3490135) (lf 3490135))) (node (node (lf 999903581552459926) (lf 810740298614734888) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 14161633475) (lf 9150666030031676768320) (lf 14161633475) (lf 14161633475)) (node (lf 131407411962059) (lf 7674521151578461880332) (lf 131407411962059) (lf 131407411962059)) (node (lf 3506559) (lf 999906875724562464) (lf 3506559) (lf 3506559)))) (node (node (node (lf 9463472261) (lf 1116994971229945914) (lf 7674755353052736733222) (lf 9463472261)) (node (lf 1400875) (lf 9150449846254446313516) (lf 1400875) (lf 1400875)) (node (lf 6375989319) (lf 8855446081551400173658) (lf 6375989319) (lf 6375989319)) (node (lf 3383707) (lf 7231799298206673846292) (lf 3383707) (lf 3383707))) (node (node (lf 1302663) (lf 123154362826848) (lf 8781541996272953114686) (lf 1302663)) (node (lf 91882494582086001678942224) (lf 8043735278220454035508) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 15101272277) (lf 6272568599774962565128) (lf 15101272277) (lf 15101272277)) (node (lf 3211569) (lf 7231916392896497319958) (lf 3211569) (lf 3211569))) (node (node (lf 14496743560) (lf 8265096193911231774748) (lf 14496743560) (lf 14496743560)) (node (lf 1414164371814629402) (lf 1080966172667314234) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 7181492323) (lf 1044931879700398088) (lf 7181492323) (lf 7181492323)) (node (lf 3424613) (lf 7674701303260138422298) (lf 3424613) (lf 3424613))) (node (node (lf 12013854883) (lf 8043645199630836695080) (lf 12013854883) (lf 12013854883)) (node (lf 116561924366468) (lf 8634058123372137234508) (lf 116561924366468) (lf 116561924366468)) (node (lf 7449927727) (lf 855760899175350284) (lf 7449927727) (lf 7449927727)) (node (lf 1080949679992307723) (lf 7305658340891777351716) (lf 1080949679992307723) (lf 1080949679992307723)))) (node (node (node (lf 1368199) (lf 1080969472745799744) (lf 7674701312056231444522) (lf 1368199)) (node (lf 8633913991695816810634) (lf 1008900880974135340) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 101553901350691461298487312) (lf 9150639026026098540640) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3326223) (lf 7453223277486374420500) (lf 3326223) (lf 3326223))) (node (node (lf 11879456909) (lf 136348502524004) (lf 1044943978355015748) (lf 11879456909)) (node (lf 132503030800529) (lf 8486484157588052852788) (lf 132503030800529) (lf 132503030800529)) (node (lf 14698504347) (lf 8191047997842755108872) (lf 14698504347) (lf 14698504347)) (node (lf 3473723) (lf 1044942875756363798) (lf 3473723) (lf 3473723))) (node (node (lf 8043618172539877081226) (lf 9150566931048665137180) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 516127) (lf 954868680830386240) (lf 516127) (lf 516127)) (node (lf 1612349146650951718) (lf 7453376393276635529224) (lf 1612349146650951718) (lf 1612349146650951718)) (node (lf 3408241) (lf 8781650062872800903194) (lf 3408241) (lf 3408241))) (node (node (lf 99517413499043) (lf 954855485751328808) (lf 99517413499043) (lf 99517413499043)) (node (lf 5436399625) (lf 116554944135252) (lf 5436399625) (lf 5436399625)) (node (lf 132507192074449) (lf 7231871351402665394188) (lf 132507192074449) (lf 132507192074449)) (node (lf 92365687947271) (lf 1044939578160955428) (lf 92365687947271) (lf 92365687947271))))) (node (node (node (node (lf 286739) (lf 1053936877918584843) (lf 7010555472807673069606) (lf 286739)) (node (lf 1035920284480454790) (lf 1008898682219397160) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1053962173263995018) (lf 8634112170965712289876) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 135255098540210) (lf 7674701295563557027852) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 81000833945388945089052676) (lf 1008922873824018516) (lf 7305793455477668479024) (lf 81000833945388945089052676)) (node (lf 1433647) (lf 9150666019036560490540) (lf 1433647) (lf 1433647)) (node (lf 12544308436063486623812) (lf 855777395541000234) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3522845) (lf 7969930269934786052116) (lf 3522845) (lf 3522845))) (node (node (lf 10182836931262867980292) (lf 7822194192156302082076) (lf 1044953874094030918) (lf 10182836931262867980292)) (node (lf 99517816152213) (lf 864793388808405050) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510338135) (lf 7969732104954111623176) (lf 6510338135) (lf 6510338135)) (node (lf 3408207) (lf 909811792090497050) (lf 3408207) (lf 3408207))) (node (node (lf 2080595991) (lf 774711500656181288) (lf 2080595991) (lf 2080595991)) (node (lf 1597507) (lf 8634085138372831739968) (lf 1597507) (lf 1597507)) (node (lf 136905372803241) (lf 666609712812425228) (lf 136905372803241) (lf 136905372803241)) (node (lf 3375485) (lf 882809985133166624) (lf 3375485) (lf 3375485)))) (node (node (node (lf 7158066364012550996100) (lf 1080962874132037643) (lf 7305793449980110340134) (lf 7158066364012550996100)) (node (lf 97318121824393) (lf 810742496698466348) (lf 97318121824393) (lf 97318121824393)) (node (lf 14027432133) (lf 1117015860944044118) (lf 14027432133) (lf 14027432133)) (node (lf 7449862207) (lf 7674755338759085572108) (lf 7449862207) (lf 7449862207))) (node (node (lf 647185) (lf 126450683002891) (lf 7305793463174249873470) (lf 647185)) (node (lf 16040452267) (lf 8855301945472603127860) (lf 16040452267) (lf 16040452267)) (node (lf 12617996333166656798742) (lf 7305541231908302716936) (lf 12617996333166656798742) (lf 12617996333166656798742)) (node (lf 3326247) (lf 7453223278585886048278) (lf 3326247) (lf 3326247))) (node (node (lf 7822230220957683957892) (lf 837755299309240348) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 532521) (lf 9150539925943575281722) (lf 532521) (lf 532521)) (node (lf 1585320401457315920) (lf 7231889363602151653384) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3473755) (lf 7010528444612839030810) (lf 3473755) (lf 3473755))) (node (node (lf 87046201075363972919820304) (lf 9150395800859894513704) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 6778560579) (lf 954875277900152908) (lf 6778560579) (lf 6778560579)) (node (lf 130857656139946) (lf 6125012663782550487052) (lf 130857656139946) (lf 130857656139946)) (node (lf 810733698323546123) (lf 127556636950560) (lf 810733698323546123) (lf 810733698323546123)))) (node (node (node (lf 10000375941) (lf 954868679756480523) (lf 8781559997477323096102) (lf 10000375941)) (node (lf 90068884478223274941366282) (lf 8486421102795223040044) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1712209) (lf 1080983764853358682) (lf 1712209) (lf 1712209)) (node (lf 3260681) (lf 7453178241490100633620) (lf 3260681) (lf 3260681))) (node (node (lf 1187857) (lf 1053965467167572064) (lf 7969930293024530235454) (lf 1187857)) (node (lf 132503030849709) (lf 8634031088580233429044) (lf 132503030849709) (lf 132503030849709)) (node (lf 1794139) (lf 7305586267904576503816) (lf 1794139) (lf 1794139)) (node (lf 3424565) (lf 7231979443291280621590) (lf 3424565) (lf 3424565))) (node (node (lf 50031738724379) (lf 9150539909450900865052) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015911276699) (lf 9150666026733141884986) (lf 105015911276699) (lf 105015911276699)) (node (lf 15504007331) (lf 7453340364479616499720) (lf 15504007331) (lf 15504007331)) (node (lf 3359079) (lf 8781505947684724785178) (lf 3359079) (lf 3359079))) (node (node (lf 1351717) (lf 8633941009990616088616) (lf 1351717) (lf 1351717)) (node (lf 6912925767) (lf 8634085144969901506636) (lf 6912925767) (lf 6912925767)) (node (lf 132507192058031) (lf 972854491231813644) (lf 132507192058031) (lf 132507192058031)) (node (lf 774711497837576203) (lf 8191102056431446442020) (lf 774711497837576203) (lf 774711497837576203)))) (node (node (node (lf 9740061023700435124228) (lf 1116998269764829248) (lf 8781505956480817807402) (lf 9740061023700435124228)) (node (lf 26941055131685) (lf 8634058105779951190060) (lf 26941055131685) (lf 26941055131685)) (node (lf 123159329734800) (lf 1117019159478976612) (lf 123159329734800) (lf 123159329734800)) (node (lf 3293461) (lf 1044926382947483668) (lf 3293461) (lf 3293461))) (node (node (lf 14027202705) (lf 1117021359777448042) (lf 7969930296323065118788) (lf 14027202705)) (node (lf 8855234388183685070992) (lf 1008905279289163828) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1843419) (lf 747672307484590088) (lf 1843419) (lf 1843419)) (node (lf 3522881) (lf 8191246163922941165590) (lf 3522881) (lf 3522881))) (node (node (lf 15944730714125) (lf 8855446047466539712540) (lf 15944730714125) (lf 15944730714125)) (node (lf 105565935583406) (lf 9150539929242110165056) (lf 105565935583406) (lf 105565935583406)) (node (lf 135805324288199) (lf 1044943974328483848) (lf 135805324288199) (lf 135805324288199)) (node (lf 3506545) (lf 855775192826560544) (lf 3506545) (lf 3506545))) (node (node (lf 99517413499013) (lf 8486457129393218813992) (lf 99517413499013) (lf 99517413499013)) (node (lf 5973254153) (lf 1117009263874195540) (lf 5973254153) (lf 5973254153)) (node (lf 132507124957392) (lf 7969741114352389636108) (lf 132507124957392) (lf 132507124957392)) (node (lf 1035920282600914984) (lf 7969876235535350530084) (lf 1035920282600914984) (lf 1035920282600914984))))) (node (node (node (node (lf 1204357) (lf 837768490630152203) (lf 7674638259462424887334) (lf 1204357)) (node (lf 2751782949) (lf 9150593959243499175976) (lf 2751782949) (lf 2751782949)) (node (lf 44535388921869) (lf 9150639019429028773972) (lf 44535388921869) (lf 44535388921869)) (node (lf 958517) (lf 7305793435686459179020) (lf 958517) (lf 958517))) (node (node (lf 95118293082253) (lf 1035944469373550603) (lf 1044942877501194288) (lf 95118293082253)) (node (lf 3154468903) (lf 8264979113515059462196) (lf 3154468903) (lf 3154468903)) (node (lf 117112149942421) (lf 936853183950094398) (lf 117112149942421) (lf 117112149942421)) (node (lf 3277089) (lf 1071984264596013076) (lf 3277089) (lf 3277089))) (node (node (lf 12147925139) (lf 8633850931400998748188) (lf 7969930299621600002122) (lf 12147925139)) (node (lf 12148048020) (lf 8633941019886220738618) (lf 12148048020) (lf 12148048020)) (node (lf 6376087631) (lf 6272640657369000624136) (lf 6376087631) (lf 6376087631)) (node (lf 3424597) (lf 6125057707475405668378) (lf 3424597) (lf 3424597))) (node (node (lf 6375596055) (lf 8633850937998068514856) (lf 6375596055) (lf 6375596055)) (node (lf 97322144410151951708749891) (lf 1053947873035321408) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 136355549880488) (lf 7969660049559096819724) (lf 136355549880488) (lf 136355549880488)) (node (lf 3473789) (lf 972881979022753824) (lf 3473789) (lf 3473789)))) (node (node (node (lf 2483101701) (lf 864793392096739386) (lf 8191237165519779430438) (lf 2483101701)) (node (lf 128104984289445) (lf 8633886968994110799916) (lf 128104984289445) (lf 128104984289445)) (node (lf 936861435992506508) (lf 136347495727190) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 210014103650366) (lf 8781559983183671934988) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 647215) (lf 136347495612427) (lf 8191237178713918963774) (lf 647215)) (node (lf 1450033) (lf 8043699249423435006004) (lf 1450033) (lf 1450033)) (node (lf 66526426882133) (lf 1044912088490803208) (lf 66526426882133) (lf 66526426882133)) (node (lf 3260715) (lf 7305658333195195957270) (lf 3260715) (lf 3260715))) (node (node (lf 10134659209) (lf 8265006121918684200988) (lf 10134659209) (lf 10134659209)) (node (lf 8120705077) (lf 8634058113476532584506) (lf 8120705077) (lf 8120705077)) (node (lf 15101321433) (lf 1044928581165465608) (lf 15101321433) (lf 15101321433)) (node (lf 3342687) (lf 8781415875692177211418) (lf 3342687) (lf 3342687))) (node (node (lf 2885984291) (lf 8264979106917989695528) (lf 2885984291) (lf 2885984291)) (node (lf 6778691653) (lf 9150539935839179931724) (lf 6778691653) (lf 6778691653)) (node (lf 1957999) (lf 7453178237092054122508) (lf 1957999) (lf 1957999)) (node (lf 954848888546885643) (lf 1071967769371164704) (lf 954848888546885643) (lf 954848888546885643)))) (node (node (node (lf 13221666949) (lf 1008911876090232843) (lf 8781587019075087368230) (lf 13221666949)) (node (lf 102816082665643) (lf 8043735273822407524396) (lf 102816082665643) (lf 102816082665643)) (node (lf 6510223439) (lf 9150666044325327929434) (lf 6510223439) (lf 6510223439)) (node (lf 3244301) (lf 792714901499150356) (lf 3244301) (lf 3244301))) (node (node (lf 5435957261) (lf 1117015861950873696) (lf 8191327250706466537534) (lf 5435957261)) (node (lf 106114751766697) (lf 1008905279020646452) (lf 106114751766697) (lf 106114751766697)) (node (lf 50033349713947) (lf 1044917586049024008) (lf 50033349713947) (lf 50033349713947)) (node (lf 3408183) (lf 7969849206241004863510) (lf 3408183) (lf 3408183))) (node (node (lf 85232590957989897410068490) (lf 1035913683047989276) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 104466155454618) (lf 918839883811356736) (lf 104466155454618) (lf 104466155454618)) (node (lf 1603345245797105700) (lf 1044939576281907208) (lf 1603345245797105700) (lf 1603345245797105700)) (node (lf 3506535) (lf 8191246166121964421146) (lf 3506535) (lf 3506535))) (node (node (lf 55528894308389) (lf 918826688732299304) (lf 55528894308389) (lf 55528894308389)) (node (lf 13356253318) (lf 1080976068271964236) (lf 13356253318) (lf 13356253318)) (node (lf 131957436235950) (lf 6125057699778824273932) (lf 131957436235950) (lf 131957436235950)) (node (lf 864783496492089384) (lf 7453277329477995986980) (lf 864783496492089384) (lf 864783496492089384)))) (node (node (node (lf 1138699) (lf 112159246434380) (lf 1044943976610185258) (lf 1138699)) (node (lf 1351106279510458404) (lf 8486511174787770613804) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1728595) (lf 8855491124144743727206) (lf 1728595) (lf 1728595)) (node (lf 3326231) (lf 7453340371076686266388) (lf 3326231) (lf 3326231))) (node (node (lf 5570256915) (lf 6641584557038233780252) (lf 1044953873959813188) (lf 5570256915)) (node (lf 1466419) (lf 9150593965840568942644) (lf 1466419) (lf 1466419)) (node (lf 1843413) (lf 909801896485847048) (lf 1843413) (lf 1843413)) (node (lf 3211591) (lf 7969903249436533407766) (lf 3211591) (lf 3211591))) (node (node (lf 1279038238836817932) (lf 1080949679992897564) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 105015844126878) (lf 1035933474257289280) (lf 105015844126878) (lf 105015844126878)) (node (lf 135805726941383) (lf 8191264170624869285896) (lf 135805726941383) (lf 135805726941383)) (node (lf 3424627) (lf 936839987327189024) (lf 3424627) (lf 3424627))) (node (node (lf 810740302977712260) (lf 981877083784003624) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1477229061658427400) (lf 8634058127770183745620) (lf 1477229061658427400) (lf 1477229061658427400)) (node (lf 132506722107568) (lf 7010528436916257636364) (lf 132506722107568) (lf 132506722107568)) (node (lf 1116985074618007559) (lf 7453376408669798318116) (lf 1116985074618007559) (lf 1116985074618007559))))) (node (node (node (node (lf 1335431) (lf 954862082686615563) (lf 8781442903887011250214) (lf 1335431)) (node (lf 2751782921) (lf 1116985074618499112) (lf 2751782921) (lf 2751782921)) (node (lf 12248998395249496195084) (lf 1035947767908483158) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 206716307144792) (lf 8191237151226128269324) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 112711552966797) (lf 1117009263874179083) (lf 7674755358550294872112) (lf 112711552966797)) (node (lf 7449468967) (lf 7527136372163099492404) (lf 7449468967) (lf 7449468967)) (node (lf 972894631594852500) (lf 972891876573773904) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3195173) (lf 7453178242589612261398) (lf 3195173) (lf 3195173))) (node (node (lf 10537312389) (lf 8043591149838238384156) (lf 1044953874765119568) (lf 10537312389)) (node (lf 516119) (lf 918836584336949306) (lf 516119) (lf 516119)) (node (lf 123160269373598) (lf 7305658325498614562824) (lf 123160269373598) (lf 123160269373598)) (node (lf 3359063) (lf 7010510430214329516058) (lf 3359063) (lf 3359063))) (node (node (lf 14966579355) (lf 7822230227550390878248) (lf 14966579355) (lf 14966579355)) (node (lf 15235326147) (lf 8855473088855513284672) (lf 15235326147) (lf 15235326147)) (node (lf 1630363545429098570) (lf 6272568601973985820684) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3383707) (lf 891820483057057824) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4630618117) (lf 981886979388424203) (lf 7969885243834116915238) (lf 4630618117)) (node (lf 1044931881915957412) (lf 8043645201829859950636) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 7449747535) (lf 1117024657037197398) (lf 7449747535) (lf 7449747535)) (node (lf 3318163) (lf 8191327223218675843084) (lf 3318163) (lf 3318163))) (node (node (lf 1302673) (lf 1053962166686400523) (lf 7674737351848366751806) (lf 1302673)) (node (lf 62126769446957) (lf 8633995059783214399540) (lf 62126769446957) (lf 62126769446957)) (node (lf 6510288981) (lf 5682272789415183171592) (lf 6510288981) (lf 6510288981)) (node (lf 3457325) (lf 1044926383081701398) (lf 3457325) (lf 3457325))) (node (node (lf 10067542152) (lf 8265060165114212745244) (lf 10067542152) (lf 10067542152)) (node (lf 1531963) (lf 8855446063959214129210) (lf 1531963) (lf 1531963)) (node (lf 6913040483) (lf 7453277314084833198088) (lf 6913040483) (lf 6913040483)) (node (lf 3490145) (lf 1044931880908357658) (lf 3490145) (lf 3490145))) (node (node (lf 11476967587) (lf 9150422822457658785832) (lf 11476967587) (lf 11476967587)) (node (lf 954875284410613892) (lf 1053954470104973388) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 62129856897103) (lf 1044919785340747788) (lf 62129856897103) (lf 62129856897103)) (node (lf 1008892084880637963) (lf 127557845057568) (lf 1008892084880637963) (lf 1008892084880637963)))) (node (node (node (lf 319495) (lf 1053947873035026439) (lf 1071984265803972646) (lf 319495)) (node (lf 129205167055019) (lf 8634031084182186917932) (lf 129205167055019) (lf 129205167055019)) (node (lf 62128917192781) (lf 1117015860944076896) (lf 62128917192781) (lf 62128917192781)) (node (lf 3211535) (lf 909808493555613716) (lf 3211535) (lf 3211535))) (node (node (lf 3288604689) (lf 126450683117579) (lf 1071984267414585406) (lf 3288604689)) (node (lf 132504104607917) (lf 1080962874132316212) (lf 132504104607917) (lf 132504104607917)) (node (lf 1558295504352788506) (lf 6125012661583527231496) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3227961) (lf 7305793441184017317910) (lf 3227961) (lf 3227961))) (node (node (lf 120409073901723) (lf 8265123215508996046876) (lf 120409073901723) (lf 120409073901723)) (node (lf 4362592315) (lf 9150503900445091135552) (lf 4362592315) (lf 4362592315)) (node (lf 61029808136231) (lf 7969876220142187741192) (lf 61029808136231) (lf 61029808136231)) (node (lf 3457387) (lf 7969930273233320935450) (lf 3457387) (lf 3457387))) (node (node (lf 88255274378863047984037892) (lf 8486421100596199784488) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5436399685) (lf 9150639015030982262860) (lf 5436399685) (lf 5436399685)) (node (lf 202317723713616) (lf 7674584201973245181964) (lf 202317723713616) (lf 202317723713616)) (node (lf 954855485616750603) (lf 7231979450987862016036) (lf 954855485616750603) (lf 954855485616750603)))) (node (node (node (lf 614411) (lf 112159246549068) (lf 8781559999676346351658) (lf 614411)) (node (lf 97318390292645) (lf 1035922479141126188) (lf 97318390292645) (lf 97318390292645)) (node (lf 6107619411) (lf 855758703843328008) (lf 6107619411) (lf 6107619411)) (node (lf 3277083) (lf 7969876226739257507860) (lf 3277083) (lf 3277083))) (node (node (lf 14161191059) (lf 8043537106642709839900) (lf 7969903275824812474438) (lf 14161191059)) (node (lf 12550840499) (lf 1116991671688265780) (lf 12550840499) (lf 12550840499)) (node (lf 1745053) (lf 1071931485487104008) (lf 1745053) (lf 1745053)) (node (lf 3490121) (lf 7969930271034297679894) (lf 3490121) (lf 3490121))) (node (node (lf 10537361549) (lf 9150620974244193681436) (lf 10537361549) (lf 10537361549)) (node (lf 35738356162593) (lf 8265123235300205346880) (lf 35738356162593) (lf 35738356162593)) (node (lf 9076870068535266394278) (lf 8191291192222633558024) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3252619) (lf 855777391849848864) (lf 3252619) (lf 3252619))) (node (node (lf 3154452519) (lf 1053934678895673384) (lf 3154452519) (lf 3154452519)) (node (lf 99739700883462732043010058) (lf 8486511196778003169364) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 811059) (lf 8191120057635816423436) (lf 811059) (lf 811059)) (node (lf 810742494416699403) (lf 8781559996377811468324) (lf 810742494416699403) (lf 810742494416699403)))))) (node (node (node (node (node (lf 155653) (lf 981879282806915083) (lf 7305676356389798494246) (lf 155653)) (node (lf 127005338427555) (lf 8634058103580927934504) (lf 127005338427555) (lf 127005338427555)) (node (lf 129207314768067) (lf 1053958868151599188) (lf 129207314768067) (lf 129207314768067)) (node (lf 2023603) (lf 7231979437793722482700) (lf 2023603) (lf 2023603))) (node (node (lf 1155085) (lf 116557292945492) (lf 7969849220534656024624) (lf 1155085)) (node (lf 96768634470540) (lf 8855473077860397006892) (lf 96768634470540) (lf 96768634470540)) (node (lf 1744981) (lf 909811794976522266) (lf 1744981) (lf 1744981)) (node (lf 3440925) (lf 7674755343157132083220) (lf 3440925) (lf 3440925))) (node (node (lf 14161240211) (lf 9150341751067296202780) (lf 1044949476047454278) (lf 14161240211)) (node (lf 1482805) (lf 9150639001836842729524) (lf 1482805) (lf 1482805)) (node (lf 53332690034767) (lf 7305649318299359805448) (lf 53332690034767) (lf 53332690034767)) (node (lf 3440973) (lf 747682203089240090) (lf 3440973) (lf 3440973))) (node (node (lf 2214846487) (lf 7084324435803647606824) (lf 2214846487) (lf 2214846487)) (node (lf 1581246) (lf 9150566950839874437184) (lf 1581246) (lf 1581246)) (node (lf 136905372803303) (lf 1044957168468213768) (lf 136905372803303) (lf 136905372803303)) (node (lf 3506553) (lf 972874282441244704) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1335443) (lf 1008905281637974068) (lf 8191210143922015158310) (lf 1335443)) (node (lf 97318121824421) (lf 9150638995239772962856) (lf 97318121824421) (lf 97318121824421)) (node (lf 14027432139) (lf 1035951066443415638) (lf 14027432139) (lf 14027432139)) (node (lf 136905708339416) (lf 7969885229540465754124) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 139275) (lf 123151745466379) (lf 1044953872617635888) (lf 139275)) (node (lf 16040468655) (lf 864790091213045812) (lf 16040468655) (lf 16040468655)) (node (lf 12617996333166656897094) (lf 6051162634893771505672) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 3211559) (lf 891795194289324054) (lf 3211559) (lf 3211559))) (node (node (lf 99516339626117) (lf 9150395794262824747036) (lf 1071984269159415896) (lf 99516339626117)) (node (lf 532533) (lf 8486457139288823463994) (lf 532533) (lf 532533)) (node (lf 53332690018337) (lf 1044926382142177288) (lf 53332690018337) (lf 53332690018337)) (node (lf 3359067) (lf 7969741122048971030554) (lf 3359067) (lf 3359067))) (node (node (lf 53330676293661) (lf 8486313014205142695976) (lf 53330676293661) (lf 53330676293661)) (node (lf 15235375299) (lf 954875276960628812) (lf 15235375299) (lf 15235375299)) (node (lf 131407411765419) (lf 8191029985643268849676) (lf 131407411765419) (lf 131407411765419)) (node (lf 3539327) (lf 127556502716448) (lf 3539327) (lf 3539327)))) (node (node (node (lf 10000343173) (lf 1116994971498381370) (lf 7969903258232626429990) (lf 10000343173)) (node (lf 32438747504683) (lf 7822338316140471222316) (lf 32438747504683) (lf 32438747504683)) (node (lf 7449731143) (lf 9150593986731289870426) (lf 7449731143) (lf 7449731143)) (node (lf 3178761) (lf 7453160227091591118868) (lf 3178761) (lf 3178761))) (node (node (lf 1433735) (lf 123152013983755) (lf 7674755366246876266558) (lf 1433735)) (node (lf 91882494649641645491159056) (lf 8265096207105371308084) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 16711885013) (lf 6493929528659879837704) (lf 16711885013) (lf 16711885013)) (node (lf 3244337) (lf 7305703369191469744150) (lf 3244337) (lf 3244337))) (node (node (lf 14496727176) (lf 954848889621086236) (lf 14496727176) (lf 14496727176)) (node (lf 1414164371814563866) (lf 1116994970223149114) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 6913024067) (lf 8781442887394336833544) (lf 6913024067) (lf 6913024067)) (node (lf 3457381) (lf 7969849208440028119066) (lf 3457381) (lf 3457381))) (node (node (lf 15235080355) (lf 8265006128515753967656) (lf 15235080355) (lf 15235080355)) (node (lf 1630279) (lf 9150566957436944203852) (lf 1630279) (lf 1630279)) (node (lf 110620845065368920025317422) (lf 891789696731185164) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 1116978478555529244) (lf 7453232293481722200100) (lf 1116978478555529244) (lf 1116978478555529244)))) (node (node (node (lf 1630343) (lf 1080969471201902603) (lf 7969849217236121141290) (lf 1630343)) (node (lf 8633913990596238000266) (lf 1035922479141011500) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 132506252353741) (lf 9150666047623862812768) (lf 132506252353741) (lf 132506252353741)) (node (lf 3178773) (lf 1044925283435839508) (lf 3178773) (lf 3178773))) (node (node (lf 14026940557) (lf 136347495727115) (lf 7674755369545411149892) (lf 14026940557)) (node (lf 132504104607889) (lf 8634058110177997701172) (lf 132504104607889) (lf 132504104607889)) (node (lf 122610245066907) (lf 1044919785072312328) (lf 122610245066907) (lf 122610245066907)) (node (lf 3506491) (lf 7453376400973216923670) (lf 3506491) (lf 3506491))) (node (node (lf 1286173) (lf 1008892085149630492) (lf 1286173) (lf 1286173)) (node (lf 106115691405487) (lf 8486457142587358347328) (lf 106115691405487) (lf 106115691405487)) (node (lf 13208364209366475784230) (lf 7674737322161552801800) (lf 13208364209366475784230) (lf 13208364209366475784230)) (node (lf 3441009) (lf 909817289648668704) (lf 3441009) (lf 3441009))) (node (node (lf 99517413531813) (lf 8043735271623384268840) (lf 99517413531813) (lf 99517413531813)) (node (lf 5973270537) (lf 1035944469373567060) (lf 5973270537) (lf 5973270537)) (node (lf 132507192074417) (lf 7305658327697637818380) (lf 132507192074417) (lf 132507192074417)) (node (lf 92368037249064) (lf 7305793448880598712356) (lf 92368037249064) (lf 92368037249064))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080958476085461003) (lf 7231916401692590342182) (lf 77978150488493595035746308)) (node (lf 1035923583082487942) (lf 8486511172588747358248) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1053962173196812426) (lf 8855473099850629562452) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 991349) (lf 7969849200743446724620) (lf 991349) (lf 991349))) (node (node (lf 81000834017446539126980612) (lf 116557293060180) (lf 7453367408067613327408) (lf 81000834017446539126980612)) (node (lf 3288719403) (lf 7084387492795500675124) (lf 3288719403) (lf 3288719403)) (node (lf 12544308436063486623764) (lf 909820591069544490) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3178785) (lf 8191291198819703324692) (lf 3178785) (lf 3178785))) (node (node (lf 10182981046450943836164) (lf 8043555121041219354652) (lf 8781623065464292442182) (lf 10182981046450943836164)) (node (lf 12148162724) (lf 8265006138411358617658) (lf 12148162724) (lf 12148162724)) (node (lf 53332690001951) (lf 8191093033839028895752) (lf 53332690001951) (lf 53332690001951)) (node (lf 3342673) (lf 936833390257373210) (lf 3342673) (lf 3342673))) (node (node (lf 4228112411) (lf 8043555127638289121320) (lf 4228112411) (lf 4228112411)) (node (lf 4765294659) (lf 8855446067257749012544) (lf 4765294659) (lf 4765294659)) (node (lf 136355549880550) (lf 6124985642184786214924) (lf 136355549880550) (lf 136355549880550)) (node (lf 3391869) (lf 891817184522125344) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1089541) (lf 1116991672695062580) (lf 7453367402570055188518) (lf 1089541)) (node (lf 128104984289447) (lf 8264952087519248678956) (lf 128104984289447) (lf 128104984289447)) (node (lf 114912724033677) (lf 126450683117654) (lf 114912724033677) (lf 114912724033677)) (node (lf 25636487262) (lf 7969903243938975268876) (lf 25636487262) (lf 25636487262))) (node (node (lf 253963) (lf 131950455947350) (lf 7453367415764194721854) (lf 253963)) (node (lf 12819226791) (lf 9150449850652492824628) (lf 12819226791) (lf 12819226791)) (node (lf 1777753) (lf 7453115184498247565320) (lf 1777753) (lf 1777753)) (node (lf 3162411) (lf 1044925283570057238) (lf 3162411) (lf 3162411))) (node (node (lf 1237015) (lf 8633913981795782049820) (lf 1237015) (lf 1237015)) (node (lf 991297) (lf 1008908577555529786) (lf 991297) (lf 991297)) (node (lf 1585320401457315872) (lf 7305676339897124077576) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3490139) (lf 7453250302382673575962) (lf 3490139) (lf 3490139))) (node (node (lf 10625756967207516225552) (lf 7084387486198430908456) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 55531042021443) (lf 8486457149184428113996) (lf 55531042021443) (lf 55531042021443)) (node (lf 130857655943338) (lf 6272586616372495335436) (lf 130857655943338) (lf 130857655943338)) (node (lf 837755296490422283) (lf 936859778536783904) (lf 837755296490422283) (lf 837755296490422283)))) (node (node (node (lf 11074117765) (lf 105562176667712) (lf 7969930279830390702118) (lf 11074117765)) (node (lf 90068884532267570048622602) (lf 8633995055385167888428) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 5436465229) (lf 1117012562409193562) (lf 5436465229) (lf 5436465229)) (node (lf 3293449) (lf 7969687075554907602964) (lf 3293449) (lf 3293449))) (node (node (lf 1140957193) (lf 1053965465221333003) (lf 8191291221909447508030) (lf 1140957193)) (node (lf 106114751783081) (lf 8855392017465150701620) (lf 106114751783081) (lf 106114751783081)) (node (lf 52232909905995) (lf 7453160220494521352200) (lf 52232909905995) (lf 52232909905995)) (node (lf 3473717) (lf 7305766419586253045782) (lf 3473717) (lf 3473717))) (node (node (lf 85231410240267290920763402) (lf 981870486714236956) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015911211163) (lf 7822338327135587500096) (lf 105015911211163) (lf 105015911211163)) (node (lf 15772442819) (lf 7674701293364533772296) (lf 15772442819) (lf 15772442819)) (node (lf 3408231) (lf 7453367395972985421850) (lf 3408231) (lf 3408231))) (node (node (lf 55528894275619) (lf 8855301938875533361192) (lf 55528894275619) (lf 55528894275619)) (node (lf 56630151012419) (lf 9150593979034708475980) (lf 56630151012419) (lf 56630151012419)) (node (lf 131407411994799) (lf 999876089398689804) (lf 131407411994799) (lf 131407411994799)) (node (lf 810740300963545128) (lf 1044926384021225508) (lf 810740300963545128) (lf 810740300963545128)))) (node (node (node (lf 9731907717) (lf 1116998268757737483) (lf 7453367404769078444074) (lf 9731907717)) (node (lf 26941055131661) (lf 8855419034664868462636) (lf 26941055131661) (lf 26941055131661)) (node (lf 131955422757008) (lf 1080992560946430052) (lf 131955422757008) (lf 131955422757008)) (node (lf 3162391) (lf 7453250299084138692628) (lf 3162391) (lf 3162391))) (node (node (lf 1543675923) (lf 1117024658043895920) (lf 8191291225207982391364) (lf 1543675923)) (node (lf 8855301943827497320592) (lf 8486511179185817124916) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1794261) (lf 855758700152094728) (lf 1794261) (lf 1794261)) (node (lf 3547567) (lf 1044943975268007958) (lf 3547567) (lf 3547567))) (node (node (lf 18143888187405) (lf 9150593952646429409308) (lf 18143888187405) (lf 18143888187405)) (node (lf 105565935583390) (lf 981890277923536960) (lf 105565935583390) (lf 105565935583390)) (node (lf 128108608413863) (lf 8781541966586139164680) (lf 128108608413863) (lf 128108608413863)) (node (lf 3539313) (lf 882796790993436704) (lf 3539313) (lf 3539313))) (node (node (lf 6641602578041397330052) (lf 8634031081983163662376) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5973352457) (lf 8265123246295321624660) (lf 5973352457) (lf 5973352457)) (node (lf 132507124957360) (lf 8191102043237306908684) (lf 132507124957360) (lf 132507124957360)) (node (lf 1053934680841994280) (lf 8191237164420267802660) (lf 1053934680841994280) (lf 1053934680841994280))))) (node (node (node (node (lf 1335429) (lf 864790093561856052) (lf 7969786164642314584102) (lf 1335429)) (node (lf 22542605918217) (lf 1035920280117870632) (lf 22542605918217) (lf 22542605918217)) (node (lf 42336231399437) (lf 9150666041026793046100) (lf 42336231399437) (lf 42336231399437)) (node (lf 16712130791) (lf 7453367388276404027404) (lf 16712130791) (lf 16712130791))) (node (node (lf 112711552868493) (lf 1053958868151468043) (lf 7453376415266868084784) (lf 112711552868493)) (node (lf 4228243499) (lf 837768493448773684) (lf 4228243499) (lf 4228243499)) (node (lf 14564368581) (lf 972881980969123902) (lf 14564368581) (lf 14564368581)) (node (lf 3293473) (lf 693636808134836246) (lf 3293473) (lf 3293473))) (node (node (lf 14295408787) (lf 9150359765465805717532) (lf 8191291228506517274698) (lf 14295408787)) (node (lf 417831) (lf 8855301948771138011194) (lf 417831) (lf 417831)) (node (lf 105784551419033653416149022) (lf 6494001586253917896712) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3473749) (lf 7453223280784909303834) (lf 3473749) (lf 3473749))) (node (node (lf 6375858207) (lf 9150359772062875484200) (lf 6375858207) (lf 6375858207)) (node (lf 13356277955) (lf 1080969471202197568) (lf 13356277955) (lf 13356277955)) (node (lf 1925227) (lf 8191020978444014092300) (lf 1925227) (lf 1925227)) (node (lf 3506557) (lf 999903577189629984) (lf 3506557) (lf 3506557)))) (node (node (node (lf 4630585349) (lf 864793387331960843) (lf 1044942876830105638) (lf 4630585349)) (node (lf 128104447385737) (lf 9150395803058917769260) (lf 128104447385737) (lf 128104447385737)) (node (lf 5436465227) (lf 1053968763756265558) (lf 5436465227) (lf 5436465227)) (node (lf 3162371) (lf 8191291194421656813580) (lf 3162371) (lf 3162371))) (node (node (lf 81605370723245044590002182) (lf 1008926169741606923) (lf 1044942878440718398) (lf 81605370723245044590002182)) (node (lf 62125695688745) (lf 8265060178308352278580) (lf 62125695688745) (lf 62125695688745)) (node (lf 6510288983) (lf 8781280757807751200776) (lf 6510288983) (lf 6510288983)) (node (lf 3309867) (lf 7453232285785140805654) (lf 3309867) (lf 3309867))) (node (node (lf 14563860629) (lf 864776897073512476) (lf 14563860629) (lf 14563860629)) (node (lf 8120606761) (lf 1008908577824047162) (lf 8120606761) (lf 8120606761)) (node (lf 15101272273) (lf 8781415865796572561416) (lf 15101272273) (lf 15101272273)) (node (lf 3375457) (lf 7453277323980437848090) (lf 3375457) (lf 3375457))) (node (node (lf 2886000675) (lf 8486340035802906968104) (lf 2886000675) (lf 2886000675)) (node (lf 6778560517) (lf 981896874993303628) (lf 6778560517) (lf 6778560517)) (node (lf 62129856929895) (lf 7674539165976971395084) (lf 62129856929895) (lf 62129856929895)) (node (lf 85767678558219) (lf 999913472794427424) (lf 85767678558219) (lf 85767678558219)))) (node (node (node (lf 13221798021) (lf 105562176782400) (lf 8191327237512327004198) (lf 13221798021)) (node (lf 129204361732267) (lf 8265096202707324796972) (lf 129204361732267) (lf 129204361732267)) (node (lf 62128917192783) (lf 1035951066443448416) (lf 62128917192783) (lf 62128917192783)) (node (lf 3260685) (lf 855765297221861396) (lf 3260685) (lf 3260685))) (node (node (lf 2214731785) (lf 1117015860944044043) (lf 1044953873557159998) (lf 2214731785)) (node (lf 97318390276241) (lf 98962758090804) (lf 97318390276241) (lf 97318390276241)) (node (lf 1558297154224275530) (lf 8781325793804024987656) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3424567) (lf 8191210135125922136086) (lf 3424567) (lf 3424567))) (node (node (lf 102815008792731) (lf 1053928081825906716) (lf 102815008792731) (lf 102815008792731)) (node (lf 104466155389082) (lf 8486421113790339317824) (lf 104466155389082) (lf 104466155389082)) (node (lf 13134604253569890156580) (lf 7305793433487435923464) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3359083) (lf 7674755346455666966554) (lf 3359083) (lf 3359083))) (node (node (lf 55528894341157) (lf 8043699242826365239336) (lf 55528894341157) (lf 55528894341157)) (node (lf 126457193447558) (lf 1117004865827799116) (lf 126457193447558) (lf 126457193447558)) (node (lf 131407344877742) (lf 7231862344203410636812) (lf 131407344877742) (lf 131407344877742)) (node (lf 864783491727163403) (lf 7969786163542802956324) (lf 864783491727163403) (lf 864783491727163403)))) (node (node (node (lf 106507) (lf 112155958018059) (lf 7674755355251759988778) (lf 106507)) (node (lf 1351106279510458380) (lf 8634085127377715462188) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 5839167571) (lf 9150639029324633423974) (lf 5839167571) (lf 5839167571)) (node (lf 3162395) (lf 8191210134026410508308) (lf 3162395) (lf 3162395))) (node (node (lf 10134659219) (lf 7084306414808068325404) (lf 1044957172494745668) (lf 10134659219)) (node (lf 434227) (lf 1035926877187637300) (lf 434227) (lf 434227)) (node (lf 1843405) (lf 936823494652723208) (lf 1843405) (lf 1843405)) (node (lf 3342663) (lf 8191264178321450680342) (lf 3342663) (lf 3342663))) (node (node (lf 1279039888305586188) (lf 1116978477548732444) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1581121) (lf 1053947873035206720) (lf 1581121) (lf 1581121)) (node (lf 131407143297191) (lf 1044946173351772168) (lf 131407143297191) (lf 131407143297191)) (node (lf 3473779) (lf 972868784883023904) (lf 3473779) (lf 3473779))) (node (node (lf 810742502000967812) (lf 1008898681950879784) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1477229061658411016) (lf 8855419056655101018196) (lf 1477229061658411016) (lf 1477229061658411016)) (node (lf 958563) (lf 7231889365801174908940) (lf 958563) (lf 958563)) (node (lf 1116985075625295912) (lf 7969885242734605287460) (lf 1116985075625295912) (lf 1116985075625295912))))) (node (node (node (node (lf 1597575) (lf 98965106901044) (lf 7231979452087373643814) (lf 1597575)) (node (lf 3288670245) (lf 8634112146776456478760) (lf 3288670245) (lf 3288670245)) (node (lf 1495239061920104460) (lf 1053962166686400598) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 136905775456473) (lf 1044942875085275148) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 6346382602072256233604) (lf 1117009265149542484) (lf 7969903263730184568880) (lf 6346382602072256233604)) (node (lf 7449600047) (lf 7822284277342989189172) (lf 7449600047) (lf 7449600047)) (node (lf 52232775721031) (lf 127557308424272) (lf 52232775721031) (lf 52232775721031)) (node (lf 3227941) (lf 8191048005539336503318) (lf 3227941) (lf 3227941))) (node (node (lf 12147990677) (lf 8264952078723155656732) (lf 8781623070961850581072) (lf 12147990677)) (node (lf 319511) (lf 918836585276473402) (lf 319511) (lf 319511)) (node (lf 15034212510) (lf 7453232278088559411208) (lf 15034212510) (lf 15034212510)) (node (lf 3408215) (lf 7231871359099246788634) (lf 3408215) (lf 3408215))) (node (node (lf 12819095703) (lf 810740297675210792) (lf 12819095703) (lf 12819095703)) (node (lf 13624729795) (lf 9150620994035402981440) (lf 13624729795) (lf 13624729795)) (node (lf 1630363545429098538) (lf 7010438364923710062604) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3408255) (lf 909834881834975264) (lf 3408255) (lf 3408255)))) (node (node (node (lf 2483200005) (lf 102261292744715) (lf 8191246172719034187814) (lf 2483200005)) (node (lf 1044928033423917192) (lf 8486367059599694495788) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 5302214727) (lf 1008926170010091610) (lf 5302214727) (lf 5302214727)) (node (lf 3350935) (lf 1044953870201716748) (lf 3350935) (lf 3350935))) (node (node (lf 1433745) (lf 1117012563415990362) (lf 7969885257028256448574) (lf 1433745)) (node (lf 62126769446953) (lf 8855355988668131672116) (lf 62126769446953) (lf 62126769446953)) (node (lf 66526963769429) (lf 675614713043927048) (lf 66526963769429) (lf 66526963769429)) (node (lf 3506477) (lf 8781397859094644441110) (lf 3506477) (lf 3506477))) (node (node (lf 118757323341960) (lf 8633995046589074866204) (lf 118757323341960) (lf 118757323341960)) (node (lf 34638576050203) (lf 9150593969139103825978) (lf 34638576050203) (lf 34638576050203)) (node (lf 7181475939) (lf 7674638242969750470664) (lf 7181475939) (lf 7181475939)) (node (lf 3514795) (lf 7231979445490303877146) (lf 3514795) (lf 3514795))) (node (node (lf 12013838499) (lf 7527136365566029725736) (lf 12013838499) (lf 12013838499)) (node (lf 112163408068740) (lf 1080976068271849548) (lf 112163408068740) (lf 112163408068740)) (node (lf 7584211023) (lf 8781343810401557757964) (lf 7584211023) (lf 7584211023)) (node (lf 1008892087766876188) (lf 6272640672762163413028) (lf 1008892087766876188) (lf 1008892087766876188)))) (node (node (node (lf 581639) (lf 1053947874981527616) (lf 7453277332776530870314) (lf 581639)) (node (lf 129205167022243) (lf 8855392013067104190508) (lf 129205167022243) (lf 129205167022243)) (node (lf 7584096337) (lf 8634112177562782056544) (lf 7584096337) (lf 7584096337)) (node (lf 3244303) (lf 936830091722489876) (lf 3244303) (lf 3244303))) (node (node (lf 5436088337) (lf 131948912345095) (lf 7674737355146901635140) (lf 5436088337)) (node (lf 132503030833297) (lf 1116991671688151092) (lf 132503030833297) (lf 132503030833297)) (node (lf 12765570287405265141786) (lf 7305604282303086018568) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3277113) (lf 7453367393773962166294) (lf 3277113) (lf 3277113))) (node (node (lf 6862900449933387776138) (lf 981870487385358364) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 4362592315) (lf 954868679890862144) (lf 4362592315) (lf 4362592315)) (node (lf 1612349146651181126) (lf 8191237149027105013768) (lf 1612349146651181126) (lf 1612349146651181126)) (node (lf 3162479) (lf 8191291202118238208026) (lf 3162479) (lf 3162479))) (node (node (lf 88255274414891845003001860) (lf 8633995053186144632872) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5973270597) (lf 9150666036628746534988) (lf 5973270597) (lf 5973270597)) (node (lf 202317723713584) (lf 8191093036038052151308) (lf 202317723713584) (lf 202317723713584)) (node (lf 92368037134376) (lf 7453340379872779288612) (lf 92368037134376) (lf 92368037134376)))) (node (node (node (lf 1155211) (lf 1035940071326973963) (lf 7969930282029413957674) (lf 1155211)) (node (lf 97318390292621) (lf 1053936877919043628) (lf 97318390292621) (lf 97318390292621)) (node (lf 6107586627) (lf 909801899371872264) (lf 6107586627) (lf 6107586627)) (node (lf 3293467) (lf 8191237155624174780436) (lf 3293467) (lf 3293467))) (node (node (lf 10403111059) (lf 8264898035527627112476) (lf 8191264204709729747014) (lf 10403111059)) (node (lf 12148170915) (lf 8634112153373526245428) (lf 12148170915) (lf 12148170915)) (node (lf 1679517) (lf 6125057697579801018376) (lf 1679517) (lf 1679517)) (node (lf 3195211) (lf 8191291199919214952470) (lf 3195211) (lf 3195211))) (node (node (lf 10537312397) (lf 8855491083462813499420) (lf 10537312397) (lf 10537312397)) (node (lf 4362477601) (lf 981890278594658368) (lf 4362477601) (lf 4362477601)) (node (lf 8781695141208057757862) (lf 1044949471886704648) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3375481) (lf 909820588183601184) (lf 3375481) (lf 3375481))) (node (node (lf 6912548903) (lf 1080956277062549544) (lf 6912548903) (lf 6912548903)) (node (lf 99740291233317385788735498) (lf 8634085149367948017748) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 679987) (lf 8781415867995595816972) (lf 679987) (lf 679987)) (node (lf 837764092583575563) (lf 8781587017975575740452) (lf 837764092583575563) (lf 837764092583575563)))))) (node (node (node (node (node (lf 286725) (lf 1008900880973791243) (lf 7453250308979743342630) (lf 286725)) (node (lf 783718705347707014) (lf 8855419032465845207080) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 981896882577490058) (lf 1080980466318475348) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1859763) (lf 7305766414088694906892) (lf 1859763) (lf 1859763))) (node (node (lf 42334217805837) (lf 116554004594699) (lf 8191210149419573297200) (lf 42334217805837)) (node (lf 95119165653132) (lf 9150620983040286703660) (lf 95119165653132) (lf 95119165653132)) (node (lf 46734814781461) (lf 111058526748704) (lf 46734814781461) (lf 46734814781461)) (node (lf 3473693) (lf 8191264177221939052564) (lf 3473693) (lf 3473693))) (node (node (lf 1220629) (lf 6641602571436743295004) (lf 8781587036667273412678) (lf 1220629)) (node (lf 3557072917) (lf 9150666023434607001652) (lf 3557072917) (lf 3557072917)) (node (lf 6510338139) (lf 7453223270889304653832) (lf 6510338139) (lf 6510338139)) (node (lf 3457357) (lf 765696601867157530) (lf 3457357) (lf 3457357))) (node (node (lf 4228128799) (lf 7527046293573482151976) (lf 4228128799) (lf 4228128799)) (node (lf 12953567408) (lf 1008911876358930496) (lf 12953567408) (lf 12953567408)) (node (lf 132506789404841) (lf 8781650052977196253192) (lf 132506789404841) (lf 132506789404841)) (node (lf 3187075) (lf 999895880608120864) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1597587) (lf 98962757812235) (lf 1044939578295173158) (lf 1597587)) (node (lf 92919941079177) (lf 9150666016837537234984) (lf 92919941079177) (lf 92919941079177)) (node (lf 114912724082829) (lf 1053965465221333078) (lf 114912724082829) (lf 114912724082829)) (node (lf 16712007896) (lf 8191246158425383026700) (lf 16712007896) (lf 16712007896))) (node (node (lf 253969) (lf 9060515926) (lf 1044957171152568368) (lf 253969)) (node (lf 11745452199) (lf 8486367063997741006900) (lf 11745452199) (lf 11745452199)) (node (lf 12617996333166656897046) (lf 6124949611188743929864) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 3227943) (lf 909809593067241494) (lf 3227943) (lf 3227943))) (node (node (lf 117110136348821) (lf 7084387479601361141788) (lf 1071984269562069086) (lf 117110136348821)) (node (lf 434217) (lf 8634031091878768312378) (lf 434217) (lf 434217)) (node (lf 53332689952801) (lf 8781397851398063046664) (lf 53332689952801) (lf 53332689952801)) (node (lf 3391835) (lf 8191102050933888303130) (lf 3391835) (lf 3391835))) (node (node (lf 10625612834976808796176) (lf 8633886966795087544360) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 8338874188302428700867) (lf 8043735291414593568844) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 129207851638955) (lf 8781325796003048243212) (lf 129207851638955) (lf 129207851638955)) (node (lf 756690501989793803) (lf 909835981346619424) (lf 756690501989793803) (lf 756690501989793803)))) (node (node (node (lf 11074084997) (lf 918839882200645643) (lf 8191264187117543702566) (lf 11074084997)) (node (lf 58827831877675) (lf 918828887755554860) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449862223) (lf 1035947767908565082) (lf 7449862223) (lf 7449862223)) (node (lf 3211529) (lf 6125012668180596998164) (lf 3211529) (lf 3211529))) (node (node (lf 1433759) (lf 1035951068658057312) (lf 7969903271426765963326) (lf 1433759)) (node (lf 97318524526761) (lf 954862083760619572) (lf 97318524526761) (lf 97318524526761)) (node (lf 16711950553) (lf 7010438362724686807048) (lf 16711950553) (lf 16711950553)) (node (lf 3309873) (lf 7453277321781414592534) (lf 3309873) (lf 3309873))) (node (node (lf 1269787) (lf 8634031075386093895708) (lf 1269787) (lf 1269787)) (node (lf 1414162721943142426) (lf 8634112156672061128762) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15772475619) (lf 7231979435594699227144) (lf 15772475619) (lf 15772475619)) (node (lf 3506533) (lf 8191210137324945391642) (lf 3506533) (lf 3506533))) (node (node (lf 12013887651) (lf 864783494143279144) (lf 12013887651) (lf 12013887651)) (node (lf 6912794691) (lf 1008918473428697164) (lf 6912794691) (lf 6912794691)) (node (lf 132507192090855) (lf 909804095509102604) (lf 132507192090855) (lf 132507192090855)) (node (lf 1116978477548142603) (lf 7674593222366639472676) (lf 1116978477548142603) (lf 1116978477548142603)))) (node (node (node (lf 1122313) (lf 1080969473014235200) (lf 8191210146121038413866) (lf 1122313)) (node (lf 8633913991695749628042) (lf 1053936877918928940) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 132506252353681) (lf 1053968763756265572) (lf 132506252353681) (lf 132506252353681)) (node (lf 3195157) (lf 7305658332095684329492) (lf 3195157) (lf 3195157))) (node (node (lf 11879456905) (lf 136348770959460) (lf 7969903274725300846660) (lf 11879456905)) (node (lf 7084346957107568115856) (lf 8855419039062914973748) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 120410684874907) (lf 8781343808202534502408) (lf 120410684874907) (lf 120410684874907)) (node (lf 3522875) (lf 7674737329858134196246) (lf 3522875) (lf 3522875))) (node (node (lf 18143888236565) (lf 8486511165991677591580) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691405471) (lf 8634031095177303195712) (lf 106115691405471) (lf 106115691405471)) (node (lf 135805726957799) (lf 7969885227341442498568) (lf 135805726957799) (lf 135805726957799)) (node (lf 3457393) (lf 936838887815544864) (lf 3457393) (lf 3457393))) (node (node (lf 95119098552453) (lf 8265096200508301541416) (lf 95119098552453) (lf 95119098552453)) (node (lf 5973352517) (lf 1053958868151484500) (lf 5973352517) (lf 5973352517)) (node (lf 132507191877809) (lf 7453232280287582666764) (lf 132507191877809) (lf 132507191877809)) (node (lf 92365687947275) (lf 7453367401470543560740) (lf 92365687947275) (lf 92365687947275))))) (node (node (node (node (lf 1106053) (lf 1116987274648551468) (lf 7305703377987562766374) (lf 1106053)) (node (lf 1035923583015338118) (lf 8634085125178692206632) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1679437) (lf 9150621005030519259220) (lf 1679437) (lf 1679437)) (node (lf 958565) (lf 8191210129628363997196) (lf 958565) (lf 958565))) (node (node (lf 81000834017453136398098442) (lf 116554944118795) (lf 7674728336952530599984) (lf 81000834017453136398098442)) (node (lf 3288719399) (lf 837768492509249588) (lf 3288719399) (lf 3288719399)) (node (lf 12544308434414017740820) (lf 882809988421550142) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3211553) (lf 8781587009179482718228) (lf 3211553) (lf 3211553))) (node (node (lf 10182981059645083369476) (lf 774704904525938716) (lf 1044957172628963398) (lf 10182981059645083369476)) (node (lf 12148162708) (lf 864793389747929146) (lf 12148162708) (lf 12148162708)) (node (lf 6510338127) (lf 1044925282630533128) (lf 6510338127) (lf 6510338127)) (node (lf 3375445) (lf 972862187813208090) (lf 3375445) (lf 3375445))) (node (node (lf 6375596059) (lf 8264916056523206393896) (lf 6375596059) (lf 6375596059)) (node (lf 5033746499) (lf 9150593972437638709312) (lf 5033746499) (lf 5033746499)) (node (lf 131957033582760) (lf 7010429357724455305228) (lf 131957033582760) (lf 131957033582760)) (node (lf 3416479) (lf 909831583300042784) (lf 3416479) (lf 3416479)))) (node (node (node (lf 872488965) (lf 1116991671687872523) (lf 7674728331454972461094) (lf 872488965)) (node (lf 128104447402121) (lf 810742497637990444) (lf 128104447402121) (lf 128104447402121)) (node (lf 14027432077) (lf 128649974808662) (lf 14027432077) (lf 14027432077)) (node (lf 25636487230) (lf 8191264172823892541452) (lf 25636487230) (lf 25636487230))) (node (node (lf 385055) (lf 131948912230411) (lf 7674728344649111994430) (lf 385055)) (node (lf 16040452263) (lf 7822338320538517733428) (lf 16040452263) (lf 16040452263)) (node (lf 53332287348821) (lf 7674476113383164837896) (lf 53332287348821) (lf 53332287348821)) (node (lf 3195179) (lf 7010510428015306260502) (lf 3195179) (lf 3195179))) (node (node (lf 10256777031044682629126) (lf 7822284264148849655836) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 991273) (lf 1116994970223034426) (lf 991273) (lf 991273)) (node (lf 1585320401457250336) (lf 7453250292487068925960) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3539291) (lf 7674611231267590848538) (lf 3539291) (lf 3539291))) (node (node (lf 1335331) (lf 837761895439482920) (lf 1335331) (lf 1335331)) (node (lf 5704884293) (lf 8634031101774372962380) (lf 5704884293) (lf 5704884293)) (node (lf 129207784521898) (lf 6493947545257412608012) (lf 129207784521898) (lf 129207784521898)) (node (lf 864776894657298443) (lf 999910174259494944) (lf 864776894657298443) (lf 864776894657298443)))) (node (node (node (lf 13221601413) (lf 105558888153099) (lf 8191291208715307974694) (lf 13221601413)) (node (lf 90068884532266470469812234) (lf 9150503889449974857772) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 53331750412365) (lf 8855491117547673960538) (lf 53331750412365) (lf 53331750412365)) (node (lf 3178765) (lf 738671705165398036) (lf 3178765) (lf 3178765))) (node (node (lf 2214731789) (lf 1080987064931844192) (lf 1044949475510583358) (lf 2214731789)) (node (lf 132503030849705) (lf 9150539922645040398388) (lf 132503030849705) (lf 132503030849705)) (node (lf 52232909905947) (lf 7674521149379438624776) (lf 52232909905947) (lf 52232909905947)) (node (lf 3506485) (lf 7453340372176197894166) (lf 3506485) (lf 3506485))) (node (node (lf 85232590831888008332066826) (lf 1008892084881113116) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 102816351084699) (lf 918839882871832640) (lf 102816351084699) (lf 102816351084699)) (node (lf 15772442787) (lf 7969849198544423469064) (lf 15772442787) (lf 15772442787)) (node (lf 3424615) (lf 1044942876024799258) (lf 3424615) (lf 3424615))) (node (node (lf 29140078370853) (lf 9150449844055423057960) (lf 29140078370853) (lf 29140078370853)) (node (lf 56630687948871) (lf 1035940071327170636) (lf 56630687948871) (lf 56630687948871)) (node (lf 131957436268774) (lf 127552744325132) (lf 131957436268774) (lf 131957436268774)) (node (lf 810740295393411083) (lf 8781397866791225835556) (lf 810740295393411083) (lf 810740295393411083)))) (node (node (node (lf 11342585993) (lf 954875280248963148) (lf 1044942877098541098) (lf 11342585993)) (node (lf 24741897609229) (lf 9150566939844758159404) (lf 24741897609229) (lf 24741897609229)) (node (lf 1080987069898653840) (lf 1117021358502264932) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 3211543) (lf 7453277320681902964756) (lf 3211543) (lf 3211543))) (node (node (lf 1812111379) (lf 1117024658312331376) (lf 1044949475913236548) (lf 1812111379)) (node (lf 8855301943827497287824) (lf 8634085131775761973300) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 1794253) (lf 882780298318970888) (lf 1794253) (lf 1794253)) (node (lf 3457347) (lf 8781541974282720559126) (lf 3457347) (lf 3457347))) (node (node (lf 1279039888305635348) (lf 1035913683048103964) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 864796144299262110) (lf 1008911876090413120) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 131407143526599) (lf 7674755336560062316552) (lf 131407143526599) (lf 131407143526599)) (node (lf 3359091) (lf 891803990382395424) (lf 3359091) (lf 3359091))) (node (node (lf 810742502202319010) (lf 8855392010868080934952) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 1477229061658427460) (lf 981901273710936148) (lf 1477229061658427460) (lf 1477229061658427460)) (node (lf 132507124760752) (lf 1044926382410612748) (lf 132507124760752) (lf 132507124760752)) (node (lf 1080956278606266408) (lf 1044942876695887908) (lf 1080956278606266408) (lf 1080956278606266408))))) (node (node (node (node (lf 1597573) (lf 864790088797028363) (lf 8191147093527231856678) (lf 1597573)) (node (lf 3288670247) (lf 1053934678895788072) (lf 3288670247) (lf 3288670247)) (node (lf 44535388872717) (lf 1008926169741606998) (lf 44535388872717) (lf 44535388872717)) (node (lf 16645021926) (lf 7674728317161321299980) (lf 16645021926) (lf 16645021926))) (node (node (lf 95118293049477) (lf 1080980467862077524) (lf 7674737344151785357360) (lf 95118293049477)) (node (lf 7449468971) (lf 8633913994989921583156) (lf 7449468971) (lf 7449468971)) (node (lf 119311307415701) (lf 999903578733396030) (lf 119311307415701) (lf 119311307415701)) (node (lf 3326241) (lf 6125012669280108625942) (lf 3326241) (lf 3326241))) (node (node (lf 99516339626131) (lf 7527082315773431414812) (lf 1044953874362466378) (lf 99516339626131)) (node (lf 417815) (lf 9150449853951027707962) (lf 417815) (lf 417815)) (node (lf 15034212570) (lf 7010510420318724866056) (lf 15034212570) (lf 15034212570)) (node (lf 3490133) (lf 1044925283838492698) (lf 3490133) (lf 3490133))) (node (node (lf 10671579287) (lf 7084360464600666636328) (lf 10671579287) (lf 10671579287)) (node (lf 13624713411) (lf 1116998268758032448) (lf 13624713411) (lf 13624713411)) (node (lf 61030076801099) (lf 675616912067182604) (lf 61030076801099) (lf 61030076801099)) (node (lf 3539325) (lf 127556100014112) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1409392645) (lf 918836583665713163) (lf 7453376409769309945894) (lf 1409392645)) (node (lf 128104984289417) (lf 7822284272944942678060) (lf 128104984289417) (lf 128104984289417)) (node (lf 5436465223) (lf 1080992560946430038) (lf 5436465223) (lf 5436465223)) (node (lf 3195139) (lf 1044949472155140108) (lf 3195139) (lf 3195139))) (node (node (lf 1187979) (lf 119853479051275) (lf 8781532989073698357310) (lf 1187979)) (node (lf 35737416605737) (lf 918833286741590068) (lf 35737416605737) (lf 35737416605737)) (node (lf 66526963769431) (lf 7453151213295266594824) (lf 66526963769431) (lf 66526963769431)) (node (lf 3375405) (lf 7969741119849947774998) (lf 3375405) (lf 3375405))) (node (node (lf 14563860617) (lf 8633941003393546321948) (lf 14563860617) (lf 14563860617)) (node (lf 8120705065) (lf 8486511182484352008250) (lf 8120705065) (lf 8120705065)) (node (lf 123709958062288) (lf 7231916385199915925512) (lf 123709958062288) (lf 123709958062288)) (node (lf 3408225) (lf 7674638252865355120666) (lf 3408225) (lf 3408225))) (node (node (lf 6644129827) (lf 8633913988392851816488) (lf 6644129827) (lf 6644129827)) (node (lf 55531042086981) (lf 1008918473160179788) (lf 55531042086981) (lf 55531042086981)) (node (lf 7584211051) (lf 7969687071156861091852) (lf 7584211051) (lf 7584211051)) (node (lf 981870486713761799) (lf 127557308121120) (lf 981870486713761799) (lf 981870486713761799)))) (node (node (node (lf 73735) (lf 105559827677195) (lf 1044953871946547238) (lf 73735)) (node (lf 102815948431523) (lf 954857685714108460) (lf 102815948431523) (lf 102815948431523)) (node (lf 6510223437) (lf 1053965465221365856) (lf 6510223437) (lf 6510223437)) (node (lf 3293453) (lf 882786895388737556) (lf 3293453) (lf 3293453))) (node (node (lf 3288473609) (lf 1117015862219309152) (lf 8781623061066245931070) (lf 3288473609)) (node (lf 132503030833321) (lf 1035926877187522612) (lf 132503030833321) (lf 132503030833321)) (node (lf 1558297154224275482) (lf 693629111553441800) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3178809) (lf 1044939577221431318) (lf 3178809) (lf 3178809))) (node (node (lf 102814874558611) (lf 1080949679992782876) (lf 102814874558611) (lf 102814874558611)) (node (lf 102816283967642) (lf 8633995066380284166208) (lf 102816283967642) (lf 102816283967642)) (node (lf 1603345245796859940) (lf 7453367386077380771848) (lf 1603345245796859940) (lf 1603345245796859940)) (node (lf 3391851) (lf 7969903251635556663322) (lf 3391851) (lf 3391851))) (node (node (lf 55528894275589) (lf 8265060171711282511912) (lf 55528894275589) (lf 55528894275589)) (node (lf 15436669062) (lf 8634112166567665778764) (lf 15436669062) (lf 15436669062)) (node (lf 1974385) (lf 7305649320498383061004) (lf 1974385) (lf 1974385)) (node (lf 918826692020633640) (lf 8191147092427720228900) (lf 918826692020633640) (lf 918826692020633640)))) (node (node (node (lf 221195) (lf 981896874993221643) (lf 7969903260431649685546) (lf 221195)) (node (lf 1351104630041640972) (lf 8855446056262632734764) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 6107603027) (lf 9150666050922397696102) (lf 6107603027) (lf 6107603027)) (node (lf 3195163) (lf 7305793440084505690132) (lf 3195163) (lf 3195163))) (node (node (lf 10403094675) (lf 7822176177757792567324) (lf 1071984267817238596) (lf 10403094675)) (node (lf 3959857203) (lf 1053941275965554740) (lf 3959857203) (lf 3959857203)) (node (lf 1843357) (lf 972852292208558088) (lf 1843357) (lf 1843357)) (node (lf 3408201) (lf 1044946174291296278) (lf 3408201) (lf 3408201))) (node (node (lf 86322065875085) (lf 8634112140179386712092) (lf 86322065875085) (lf 86322065875085)) (node (lf 4362592305) (lf 1080969471202082880) (lf 4362592305) (lf 4362592305)) (node (lf 135805189808295) (lf 8781559980984648679432) (lf 135805189808295) (lf 135805189808295)) (node (lf 3506547) (lf 127554489204768) (lf 3506547) (lf 3506547))) (node (node (lf 810742502202318980) (lf 92365688324136) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1663051) (lf 9150566961834990714964) (lf 1663051) (lf 1663051)) (node (lf 958547) (lf 7305676342096147333132) (lf 958547) (lf 958547)) (node (lf 1116985074618007563) (lf 7674755351953225105444) (lf 1116985074618007563) (lf 1116985074618007563))))) (node (node (node (node (lf 1204363) (lf 98961818288139) (lf 7305766428382346068006) (lf 1204363)) (node (lf 26940786647049) (lf 8855473075661373751336) (lf 26940786647049) (lf 26940786647049)) (node (lf 1495237412451287052) (lf 1080983764853276758) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 136905708339416) (lf 8781532961585907662860) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 7526974222789667537028) (lf 119855827861590) (lf 8191264192615101841456) (lf 7526974222789667537028)) (node (lf 11879702699) (lf 864790090273521716) (lf 11879702699) (lf 11879702699)) (node (lf 52232775720983) (lf 5534653800828964536328) (lf 52232775720983) (lf 52232775720983)) (node (lf 3260709) (lf 747680004065984534) (lf 3260709) (lf 3260709))) (node (node (lf 12147925125) (lf 810733701544968220) (lf 1044957173300052048) (lf 12147925125)) (node (lf 4228276247) (lf 954865381355978810) (lf 4228276247) (lf 4228276247)) (node (lf 14967062686) (lf 7674593206973476683784) (lf 14967062686) (lf 14967062686)) (node (lf 3424599) (lf 7305658335394219212826) (lf 3424599) (lf 3424599))) (node (node (lf 14966579351) (lf 8043591156435308150824) (lf 14966579351) (lf 14966579351)) (node (lf 14161600707) (lf 8855491103254022799424) (lf 14161600707) (lf 14161600707)) (node (lf 1630363545428901930) (lf 7231799293808627335180) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3441023) (lf 936856480001851424) (lf 3441023) (lf 3441023)))) (node (node (node (lf 4630683653) (lf 1053944574500093963) (lf 1044943976341749798) (lf 4630683653)) (node (lf 1044931881915957384) (lf 8633941012189639344172) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 6375989323) (lf 8486511200076538052698) (lf 6375989323) (lf 6375989323)) (node (lf 3416479) (lf 8781650055176219508748) (lf 3416479) (lf 3416479))) (node (node (lf 1302667) (lf 1117012562409111563) (lf 8191246185913173721150) (lf 1302667)) (node (lf 62125695639569) (lf 9150503893848021368884) (lf 62125695639569) (lf 62125695639569)) (node (lf 8120901717) (lf 6051207670890045292552) (lf 8120901717) (lf 8120901717)) (node (lf 3522861) (lf 7453250300183650320406) (lf 3522861) (lf 3522861))) (node (node (lf 14496743572) (lf 9150503880653881835548) (lf 14496743572) (lf 14496743572)) (node (lf 32439015923739) (lf 1035930175722520634) (lf 32439015923739) (lf 32439015923739)) (node (lf 6778806339) (lf 7969786148149640167432) (lf 6778806339) (lf 6778806339)) (node (lf 3375461) (lf 7305766421785276301338) (lf 3375461) (lf 3375461))) (node (node (lf 15235063971) (lf 7822284270745919422504) (lf 15235063971) (lf 15235063971)) (node (lf 116561454579844) (lf 1117004865827684428) (lf 116561454579844) (lf 116561454579844)) (node (lf 7584210991) (lf 747674506507845644) (lf 7584210991) (lf 7584210991)) (node (lf 85768618082315) (lf 6494001601647080685604) (lf 85768618082315) (lf 85768618082315)))) (node (node (node (lf 1122439) (lf 1053947873035026443) (lf 7231979454286396899370) (lf 1122439)) (node (lf 6862972516324592599178) (lf 9150539918246993887276) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6510223377) (lf 9150621011627589025888) (lf 6510223377) (lf 6510223377)) (node (lf 3260687) (lf 972858889278324756) (lf 3260687) (lf 3260687))) (node (node (lf 5436219409) (lf 131950455947364) (lf 7969885260326791331908) (lf 5436219409)) (node (lf 106114751733905) (lf 8265123228703135580212) (lf 106114751733905) (lf 106114751733905)) (node (lf 14967070875) (lf 7453178234893030866952) (lf 14967070875) (lf 14967070875)) (node (lf 3359035) (lf 7674728322658879438870) (lf 3359035) (lf 3359035))) (node (node (lf 8043492070650799079562) (lf 8486484144393913319452) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 532543) (lf 8043735284817523802176) (lf 532543) (lf 532543)) (node (lf 1612349146651181094) (lf 1044942874816839688) (lf 1612349146651181094) (lf 1612349146651181094)) (node (lf 3285391) (lf 8191327230915257237530) (lf 3285391) (lf 3285391))) (node (node (lf 95119098552483) (lf 8855355982071061905448) (lf 95119098552483) (lf 95119098552483)) (node (lf 4765294601) (lf 981901273039814740) (lf 4765294601) (lf 4765294601)) (node (lf 1657386792661942320) (lf 1044925282898968588) (lf 1657386792661942320) (lf 1657386792661942320)) (node (lf 1008898684568207400) (lf 7674701308757696561188) (lf 1008898684568207400) (lf 1008898684568207400)))) (node (node (node (lf 1269899) (lf 1053954470104891403) (lf 7231979457584931782704) (lf 1269899)) (node (lf 95119232770189) (lf 1080958476085919788) (lf 95119232770189) (lf 95119232770189)) (node (lf 14295916739) (lf 693631316280950796) (lf 14295916739) (lf 14295916739)) (node (lf 3326235) (lf 8781532965983954173972) (lf 3326235) (lf 3326235))) (node (node (lf 12013723795) (lf 756690506016423964) (lf 1044946177512521798) (lf 12013723795)) (node (lf 12148170899) (lf 8855473082258443518004) (lf 12148170899) (lf 12148170899)) (node (lf 1008926177527169180) (lf 6272631650169745866760) (lf 1008926177527169180) (lf 1008926177527169180)) (node (lf 3342667) (lf 1044949472826228758) (lf 3342667) (lf 3342667))) (node (node (lf 86321998758028) (lf 9150638988642703196188) (lf 86321998758028) (lf 86321998758028)) (node (lf 1441187619047604256) (lf 8486484164185122619456) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 9076843046387410583718) (lf 8781587002582412951560) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3408249) (lf 855780690384781344) (lf 3408249) (lf 3408249))) (node (node (lf 88859811084653856798556166) (lf 1116985074618384424) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 120410282221763) (lf 8855446078252865290324) (lf 120410282221763) (lf 120410282221763)) (node (lf 1666395640378834994) (lf 7453277316283856453644) (lf 1666395640378834994) (lf 1666395640378834994)) (node (lf 864785690750451723) (lf 1044957170347261988) (lf 864785690750451723) (lf 864785690750451723)))))) (node (node (node (node (node (lf 548869) (lf 1035922481355735084) (lf 1044928583178731558) (lf 548869)) (node (lf 8486285992611741450374) (lf 9150566937645734903848) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1053954476615417994) (lf 1117009263874310228) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1728691) (lf 7453340366678639755276) (lf 1728691) (lf 1728691))) (node (node (lf 80999653353768227677749252) (lf 981901273039798283) (lf 1044939578966261808) (lf 80999653353768227677749252)) (node (lf 96768634421388) (lf 9150638997438796218412) (lf 96768634421388) (lf 96768634421388)) (node (lf 48933972254741) (lf 909818392046288934) (lf 48933972254741) (lf 48933972254741)) (node (lf 3490077) (lf 8781559987581718446100) (lf 3490077) (lf 3490077))) (node (node (lf 46732801187861) (lf 7527046286976412385308) (lf 8191327255104513048646) (lf 46732801187861)) (node (lf 11363716796102272647188) (lf 7822284280641524072506) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 53332690001999) (lf 7674584199774221926408) (lf 53332690001999) (lf 53332690001999)) (node (lf 3490125) (lf 855768595756744730) (lf 3490125) (lf 3490125))) (node (node (lf 6375612447) (lf 7822194198753371848744) (lf 6375612447) (lf 6375612447)) (node (lf 1581232) (lf 8486511185782886891584) (lf 1581232) (lf 1581232)) (node (lf 136904835915945) (lf 1071984263790706696) (lf 136904835915945) (lf 136904835915945)) (node (lf 3219847) (lf 127555160375328) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1597603) (lf 1035926879402246196) (lf 8781505954281794551846) (lf 1597603)) (node (lf 128104447402149) (lf 7822230229749414133804) (lf 128104447402149) (lf 128104447402149)) (node (lf 13758980237) (lf 1080987063388209238) (lf 13758980237) (lf 13758980237)) (node (lf 3113076) (lf 8781541968785162420236) (lf 3113076) (lf 3113076))) (node (node (lf 385041) (lf 126452897726550) (lf 1071984266475061296) (lf 385041)) (node (lf 12819226795) (lf 8633941016587685855284) (lf 12819226795) (lf 12819226795)) (node (lf 12617969311018801217558) (lf 7231754255613330292744) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 3309863) (lf 7231862349700968775702) (lf 3309863) (lf 3309863))) (node (node (lf 117110136283269) (lf 8264979100320919928860) (lf 117110136283269) (lf 117110136283269)) (node (lf 991285) (lf 8855392020763685584954) (lf 991285) (lf 991285)) (node (lf 53332287299617) (lf 6494019600652427411464) (lf 53332287299617) (lf 53332287299617)) (node (lf 3440987) (lf 1044926383350136858) (lf 3440987) (lf 3440987))) (node (node (lf 10625756950164884652048) (lf 8855247895680004816936) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1613893) (lf 8265096220299510841420) (lf 1613893) (lf 1613893)) (node (lf 130857656139978) (lf 693631310576697356) (lf 130857656139978) (lf 130857656139978)) (node (lf 756690508633669660) (lf 972886377069330464) (lf 756690508633669660) (lf 756690508633669660)))) (node (node (node (lf 13221568645) (lf 954868683179196480) (lf 1044946175365038118) (lf 13221568645)) (node (lf 90067113590792198824411146) (lf 918828888695078956) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 100949364644900102929465414) (lf 1053962166686482522) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 3227913) (lf 7010456383720266088468) (lf 3227913) (lf 3227913))) (node (node (lf 783713206245867654) (lf 1035951066443415563) (lf 1044946176975650878) (lf 783713206245867654)) (node (lf 106114751783085) (lf 8486457135990288580660) (lf 106114751783085) (lf 106114751783085)) (node (lf 136354476007636) (lf 7231799291609604079624) (lf 136354476007636) (lf 136354476007636)) (node (lf 3375413) (lf 1044931880639922198) (lf 3375413) (lf 3375413))) (node (node (lf 32437539397651) (lf 8855392004271011168284) (lf 32437539397651) (lf 32437539397651)) (node (lf 105015911276715) (lf 9150639005135377612858) (lf 105015911276715) (lf 105015911276715)) (node (lf 15504007363) (lf 7305766411889671651336) (lf 15504007363) (lf 15504007363)) (node (lf 3539301) (lf 1044939577489866778) (lf 3539301) (lf 3539301))) (node (node (lf 15235113123) (lf 8486367057400671240232) (lf 15235113123) (lf 15235113123)) (node (lf 6912860231) (lf 8486511192379956658252) (lf 6912860231) (lf 6912860231)) (node (lf 132507192090799) (lf 936825693675978764) (lf 132507192090799) (lf 132507192090799)) (node (lf 1116978478823964700) (lf 7969741127546529169444) (lf 1116978478823964700) (lf 1116978478823964700)))) (node (node (node (lf 2751602697) (lf 1116998268757737479) (lf 1044939578563608618) (lf 2751602697)) (node (lf 1417261) (lf 1116987273641639980) (lf 1417261) (lf 1417261)) (node (lf 131956429430988) (lf 1080990361923141732) (lf 131956429430988) (lf 131956429430988)) (node (lf 3227925) (lf 7453232284685629177876) (lf 3227925) (lf 3227925))) (node (node (lf 14026940553) (lf 1080990363466727526) (lf 1044946177378304068) (lf 14026940553)) (node (lf 8855301943827497320616) (lf 9150566944242804670516) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 999919527894007962) (lf 738665108095631368) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3350935) (lf 7969885235038023893014) (lf 3350935) (lf 3350935))) (node (node (lf 18143888236557) (lf 8634085118581622439964) (lf 18143888236557) (lf 18143888236557)) (node (lf 864796144299262110) (lf 8855392024062220468288) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 131407277777095) (lf 8191246156226359771144) (lf 131407277777095) (lf 131407277777095)) (node (lf 3482023) (lf 127554354970656) (lf 3482023) (lf 3482023))) (node (node (lf 99517145063557) (lf 954855486690852904) (lf 99517145063557) (lf 99517145063557)) (node (lf 5436383241) (lf 1080980466318360660) (lf 5436383241) (lf 5436383241)) (node (lf 132506789224625) (lf 7674593209172499939340) (lf 132506789224625) (lf 132506789224625)) (node (lf 1035920282332479528) (lf 7674728330355460833316) (lf 1035920282332479528) (lf 1035920282332479528))))) (node (node (node (node (lf 1138821) (lf 1116987274916986924) (lf 7453277330577507614758) (lf 1138821)) (node (lf 1384489) (lf 8855446054063609479208) (lf 1384489) (lf 1384489)) (node (lf 44535388921925) (lf 8855491114249139077204) (lf 44535388921925) (lf 44535388921925)) (node (lf 958549) (lf 1044939576550342668) (lf 958549) (lf 958549))) (node (node (lf 95117487743109) (lf 1035944471588290644) (lf 7969876242132420296752) (lf 95117487743109)) (node (lf 4228259887) (lf 8043618184630142189620) (lf 4228259887) (lf 4228259887)) (node (lf 12544308436063486509076) (lf 909831586185822270) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3244321) (lf 8781650059574266019860) (lf 3244321) (lf 3244321))) (node (node (lf 10537312403) (lf 8486276978811053899804) (lf 1071984267951456326) (lf 10537312403)) (node (lf 99517749035156) (lf 8486367067296275890234) (lf 99517749035156) (lf 99517749035156)) (node (lf 6376087639) (lf 8781388844198808289288) (lf 6376087639) (lf 6376087639)) (node (lf 3391829) (lf 999883785980084250) (lf 3391829) (lf 3391829))) (node (node (lf 4228112407) (lf 8486276985408123666472) (lf 4228112407) (lf 4228112407)) (node (lf 6644359235) (lf 1035933474257403968) (lf 6644359235) (lf 6644359235)) (node (lf 136355080093864) (lf 7453151215494289850380) (lf 136355080093864) (lf 136355080093864)) (node (lf 3441021) (lf 936853181466918944) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1409359877) (lf 1116991672963498036) (lf 7969876236634862157862) (lf 1409359877)) (node (lf 97318121808009) (lf 8486313016404165951532) (lf 97318121808009) (lf 97318121808009)) (node (lf 13758931085) (lf 131948912345174) (lf 13758931085) (lf 13758931085)) (node (lf 25636356158) (lf 1044946173620207628) (lf 25636356158) (lf 25636356158))) (node (node (lf 647199) (lf 136348502523990) (lf 7969876249829001691198) (lf 647199)) (node (lf 16040583343) (lf 918833285802065972) (lf 16040583343) (lf 16040583343)) (node (lf 5973401685) (lf 8190984947447971807240) (lf 5973401685) (lf 5973401685)) (node (lf 3244331) (lf 7231871356900223533078) (lf 3244331) (lf 3244331))) (node (node (lf 86871553228934) (lf 864776896133988380) (lf 86871553228934) (lf 86871553228934)) (node (lf 4362510377) (lf 981886980059775034) (lf 4362510377) (lf 4362510377)) (node (lf 1585320401054597152) (lf 7674611221371986198536) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3318163) (lf 8191120065332397817882) (lf 3318163) (lf 3318163))) (node (node (lf 2617548835) (lf 8043618178033072422952) (lf 2617548835) (lf 2617548835)) (node (lf 6778626117) (lf 8855392030659290234956) (lf 6778626117) (lf 6778626117)) (node (lf 1071985919098699946) (lf 7010456379322219577356) (lf 1071985919098699946) (lf 1071985919098699946)) (node (lf 918820090991050763) (lf 127556905418784) (lf 918820090991050763) (lf 918820090991050763)))) (node (node (node (lf 11074183301) (lf 981890277923356683) (lf 1044949473899970598) (lf 11074183301)) (node (lf 90068884532267569981440010) (lf 954857684774584364) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 62127843434573) (lf 9150639022727563657306) (lf 62127843434573) (lf 62127843434573)) (node (lf 3195149) (lf 747678904554356756) (lf 3195149) (lf 3195149))) (node (node (lf 3288473613) (lf 1080987063388209163) (lf 8781587032269226901566) (lf 3288473613)) (node (lf 132504104607919) (lf 981883680853770292) (lf 132504104607919) (lf 132504104607919)) (node (lf 52232909840411) (lf 8191029983444245594120) (lf 52232909840411) (lf 52232909840411)) (node (lf 3522869) (lf 7674701301061115166742) (lf 3522869) (lf 3522869))) (node (node (lf 85232590957989897477251082) (lf 85768618557468) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 104466155454634) (lf 8043699256020504772672) (lf 104466155454634) (lf 104466155454634)) (node (lf 1603345245797105732) (lf 8191210127429340741640) (lf 1603345245797105732) (lf 1603345245797105732)) (node (lf 3457383) (lf 7453376403172240179226) (lf 3457383) (lf 3457383))) (node (node (lf 55528357437477) (lf 7822338313941447966760) (lf 55528357437477) (lf 55528357437477)) (node (lf 98531217821735768159698950) (lf 1053954470105088076) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131957436268718) (lf 1071933684510359564) (lf 131957436268718) (lf 131957436268718)) (node (lf 837761893560287243) (lf 7453250307880231714852) (lf 837761893560287243) (lf 837761893560287243)))) (node (node (node (lf 756683911430455428) (lf 954875276826345483) (lf 7453376411968333201450) (lf 756683911430455428)) (node (lf 26941055082509) (lf 1008900881242652716) (lf 26941055082509) (lf 26941055082509)) (node (lf 131956429430928) (lf 1117024657037197412) (lf 131956429430928) (lf 131956429430928)) (node (lf 3227927) (lf 1044931880505704468) (lf 3227927) (lf 3227927))) (node (node (lf 1812127763) (lf 6346436651858344083484) (lf 8191327254005001420868) (lf 1812127763)) (node (lf 8855301943827363070096) (lf 8855446060660679245876) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 1794205) (lf 891787497707929608) (lf 1794205) (lf 1794205)) (node (lf 3162439) (lf 7674755344256643710998) (lf 3162439) (lf 3162439))) (node (node (lf 1279039888305635340) (lf 1053928081826021404) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 105565935485086) (lf 105559827857472) (lf 105565935485086) (lf 105565935485086)) (node (lf 127008828350631) (lf 7969903241739952013320) (lf 127008828350631) (lf 127008828350631)) (node (lf 3391859) (lf 909818389160312864) (lf 3391859) (lf 3391859))) (node (node (lf 774711505958748292) (lf 9150539916047970631720) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1477229060987322376) (lf 8486484175180238897236) (lf 1477229060987322376) (lf 1477229060987322376)) (node (lf 1085498367650955440) (lf 8781397853597086302220) (lf 1085498367650955440) (lf 1085498367650955440)) (node (lf 1080956278874701864) (lf 8781532974780047196196) (lf 1080956278874701864) (lf 1080956278874701864))))) (node (node (node (node (lf 1204359) (lf 918833285130780683) (lf 1044931881713664038) (lf 1204359)) (node (lf 26940786663433) (lf 1080956277062664232) (lf 26940786663433) (lf 26940786663433)) (node (lf 1495239061920104516) (lf 119853479051350) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 2039929) (lf 7969876222341210996748) (lf 2039929) (lf 2039929))) (node (node (lf 112711552835717) (lf 1117009264881107028) (lf 7969885249331675054128) (lf 112711552835717)) (node (lf 4228243495) (lf 9150422829054728552500) (lf 4228243495) (lf 4228243495)) (node (lf 14295802005) (lf 999910175803162698) (lf 14295802005) (lf 14295802005)) (node (lf 3178789) (lf 7010456384819777716246) (lf 3178789) (lf 3178789))) (node (node (lf 117110136283283) (lf 7822230220953321111580) (lf 8191327260602071187536) (lf 117110136283283)) (node (lf 516135) (lf 7822338323837052616762) (lf 516135) (lf 516135)) (node (lf 123160269373598) (lf 7231871349203642138632) (lf 123160269373598) (lf 123160269373598)) (node (lf 3539285) (lf 6272640667264605274138) (lf 3539285) (lf 3539285))) (node (node (lf 12819095707) (lf 7527082322370501181480) (lf 12819095707) (lf 12819095707)) (node (lf 14161584323) (lf 8634112159970596012096) (lf 14161584323) (lf 14161584323)) (node (lf 61030076604459) (lf 6051207673089068548108) (lf 61030076604459) (lf 61030076604459)) (node (lf 3359103) (lf 1071961172301299744) (lf 3359103) (lf 3359103)))) (node (node (node (lf 2483134469) (lf 102260353220619) (lf 7674737338654227218470) (lf 2483134469)) (node (lf 792726454291169416) (lf 864785692227010604) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 6376005711) (lf 1117021358502264918) (lf 6376005711) (lf 6376005711)) (node (lf 3227907) (lf 8781587004781436207116) (lf 3227907) (lf 3227907))) (node (node (lf 1187975) (lf 1035947767908483083) (lf 7453376422963449479230) (lf 1187975)) (node (lf 62125695672361) (lf 8486421107193269551156) (lf 62125695672361) (lf 62125695672361)) (node (lf 8120901719) (lf 1044916486537379848) (lf 8120901719) (lf 8120901719)) (node (lf 3391789) (lf 8191102048734865047574) (lf 3391789) (lf 3391789))) (node (node (lf 14563844233) (lf 9150449837458353291292) (lf 14563844233) (lf 14563844233)) (node (lf 1405189058732654632) (lf 8634085135074296856634) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 1859683) (lf 7305703361494888349704) (lf 1859683) (lf 1859683)) (node (lf 3440993) (lf 8191147086930162090010) (lf 3440993) (lf 3440993))) (node (node (lf 11208532131) (lf 8855274917277769089064) (lf 11208532131) (lf 11208532131)) (node (lf 116561924366530) (lf 1035940071327055948) (lf 116561924366530) (lf 116561924366530)) (node (lf 7584211047) (lf 8191048000041778364428) (lf 7584211047) (lf 7584211047)) (node (lf 981870486713761803) (lf 999917870841004064) (lf 981870486713761803) (lf 981870486713761803)))) (node (node (node (lf 188423) (lf 1035933476472012864) (lf 1044957170481479718) (lf 188423)) (node (lf 129205167038635) (lf 8486457131592242069548) (lf 129205167038635) (lf 129205167038635)) (node (lf 7583965261) (lf 1080987063388242016) (lf 7583965261) (lf 7583965261)) (node (lf 3162383) (lf 891794094777696276) (lf 3162383) (lf 3162383))) (node (node (lf 5435957257) (lf 126452897726564) (lf 1044957172092092478) (lf 5435957257)) (node (lf 106114751766673) (lf 1053941275965440052) (lf 106114751766673) (lf 106114751766673)) (node (lf 1558297154224209946) (lf 6051225685288554807304) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3211577) (lf 8781505945485701529622) (lf 3211577) (lf 3211577))) (node (node (lf 120409073885339) (lf 1116978477548617756) (lf 120409073885339) (lf 120409073885339)) (node (lf 1564735) (lf 8855355995265201438784) (lf 1564735) (lf 1564735)) (node (lf 1892455) (lf 7674728314962298044424) (lf 1892455) (lf 1892455)) (node (lf 3441003) (lf 8781559990880253329434) (lf 3441003) (lf 3441003))) (node (node (lf 88253503491431971867082756) (lf 918826689671823400) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 126457193447558) (lf 9150621000632472748108) (lf 126457193447558) (lf 126457193447558)) (node (lf 62129856716849) (lf 7453223273088327909388) (lf 62129856716849) (lf 62129856716849)) (node (lf 954855489039663144) (lf 1044931881579446308) (lf 954855489039663144) (lf 954855489039663144)))) (node (node (node (lf 352267) (lf 1008918473160097803) (lf 1044946175633473578) (lf 352267)) (node (lf 1351106279510409228) (lf 9150593961442522431532) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 5704933443) (lf 9150666053121420951658) (lf 5704933443) (lf 5704933443)) (node (lf 3244315) (lf 7453367392674450538516) (lf 3244315) (lf 3244315))) (node (node (lf 12013707411) (lf 756690505076899868) (lf 7674755370644922777670) (lf 12013707411)) (node (lf 483379) (lf 1080962874132430900) (lf 483379) (lf 483379)) (node (lf 1745101) (lf 127552475889672) (lf 1745101) (lf 1745101)) (node (lf 3457353) (lf 8781559988681230073878) (lf 3457353) (lf 3457353))) (node (node (lf 10537361557) (lf 8855473069064303984668) (lf 10537361557) (lf 10537361557)) (node (lf 4362592289) (lf 1116998268757917760) (lf 4362592289) (lf 4362592289)) (node (lf 9076870068535266394310) (lf 7969930263337716285448) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3539315) (lf 1071947978161569824) (lf 3539315) (lf 3539315))) (node (node (lf 1368103) (lf 1035920280117755944) (lf 1368103) (lf 1368103)) (node (lf 58829979623499) (lf 1008922871475208276) (lf 58829979623499) (lf 58829979623499)) (node (lf 811091) (lf 7453250294686092181516) (lf 811091) (lf 811091)) (node (lf 1116985075893731368) (lf 1044946175230820388) (lf 1116985075893731368) (lf 1116985075893731368))))) (node (node (node (node (lf 1335435) (lf 98965375336500) (lf 7453340380972290916390) (lf 1335435)) (node (lf 2751766537) (lf 9150620980841263448104) (lf 2751766537) (lf 2751766537)) (node (lf 1495239061920055308) (lf 1117012562409111638) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 16712122600) (lf 7453376395475658784780) (lf 16712122600) (lf 16712122600))) (node (node (lf 7527046280383705464964) (lf 119852807929867) (lf 1044946176036126768) (lf 7527046280383705464964)) (node (lf 11879702695) (lf 8043645206227906461748) (lf 11879702695) (lf 11879702695)) (node (lf 48934106488855) (lf 5682227753418909384712) (lf 48934106488855) (lf 48934106488855)) (node (lf 3309861) (lf 855766396733489174) (lf 3309861) (lf 3309861))) (node (node (lf 14295408773) (lf 8486313007608072929308) (lf 8781650092559614853200) (lf 14295408773)) (node (lf 4228177943) (lf 8043735281518988918842) (lf 4228177943) (lf 4228177943)) (node (lf 1843297) (lf 7969741112153366380552) (lf 1843297) (lf 1843297)) (node (lf 3473751) (lf 7453232287984164061210) (lf 3473751) (lf 3473751))) (node (node (lf 14966841503) (lf 8264952085320225423400) (lf 14966841503) (lf 14966841503)) (node (lf 15235342531) (lf 9150639008433912496192) (lf 15235342531) (lf 15235342531)) (node (lf 1630361895557480490) (lf 7453160222693544607756) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3473791) (lf 972885277557686304) (lf 3473791) (lf 3473791)))) (node (node (node (lf 4630814725) (lf 1080966172666970123) (lf 8781541983078813581350) (lf 4630814725)) (node (lf 1044931881915941000) (lf 8855301941074556616748) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 7449731147) (lf 8634085152666482901082) (lf 7449731147) (lf 7449731147)) (node (lf 3482023) (lf 1071984264059142156) (lf 3482023) (lf 3482023))) (node (node (lf 1433739) (lf 1117012563684425818) (lf 1044943977952362558) (lf 1433739)) (node (lf 91880723694654925561987088) (lf 954862082821095476) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 8120967257) (lf 6124994647185017716744) (lf 8120967257) (lf 8120967257)) (node (lf 3178801) (lf 7010555464011580047382) (lf 3178801) (lf 3178801))) (node (node (lf 118757323341960) (lf 954848888681562140) (lf 118757323341960) (lf 118757323341960)) (node (lf 1414164371814629418) (lf 1053944574500438074) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 6778806307) (lf 8191147077034557440008) (lf 6778806307) (lf 6778806307)) (node (lf 3391845) (lf 7453340374375221149722) (lf 3391845) (lf 3391845))) (node (node (lf 11476983971) (lf 864783493203755048) (lf 11476983971) (lf 11476983971)) (node (lf 954875284410613892) (lf 981896875664425036) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7449960551) (lf 792710503452639244) (lf 7449960551) (lf 7449960551)) (node (lf 1053928081825431563) (lf 7231871364596804927524) (lf 1053928081825431563) (lf 1053928081825431563)))) (node (node (node (lf 1237127) (lf 1080969471201902599) (lf 7453340383171314171946) (lf 1237127)) (node (lf 8633859947400709554314) (lf 981879282807259180) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7583965201) (lf 8855491120846208843872) (lf 7583965201) (lf 7583965201)) (node (lf 3293455) (lf 999880487445200916) (lf 3293455) (lf 3293455))) (node (node (lf 9731940489) (lf 131948912345099) (lf 8191246189211708604484) (lf 9731940489)) (node (lf 132504104607913) (lf 981883681524891700) (lf 132504104607913) (lf 132504104607913)) (node (lf 14698569883) (lf 7674539163777948139528) (lf 14698569883) (lf 14698569883)) (node (lf 3391803) (lf 8191237156723686408214) (lf 3391803) (lf 3391803))) (node (node (lf 8043618171440365453450) (lf 8634058096983858167836) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 516155) (lf 8265096213702441074752) (lf 516155) (lf 516155)) (node (lf 1612345298024710182) (lf 8781532959386884407304) (lf 1612345298024710182) (lf 1612345298024710182)) (node (lf 3375473) (lf 1044953871141240858) (lf 3375473) (lf 3375473))) (node (node (lf 99517145063587) (lf 9150503887250951602216) (lf 99517145063587) (lf 99517145063587)) (node (lf 5973352519) (lf 1008922871206690900) (lf 5973352519) (lf 5973352519)) (node (lf 202317723467824) (lf 6272640659568023879692) (lf 202317723467824) (lf 202317723467824)) (node (lf 1008898681950502923) (lf 7969849213937586257956) (lf 1008898681950502923) (lf 1008898681950502923)))) (node (node (node (lf 1400971) (lf 1117004866834595916) (lf 7305766433879904206896) (lf 1400971)) (node (lf 97318390243469) (lf 1116987273641754668) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698569923) (lf 909804098395127820) (lf 14698569923) (lf 14698569923)) (node (lf 3375389) (lf 7453376399873705295892) (lf 3375389) (lf 3375389))) (node (node (lf 14161207443) (lf 8633832917002489233436) (lf 7969930297422576746566) (lf 14161207443)) (node (lf 12550824099) (lf 9150620987438333214772) (lf 12550824099) (lf 12550824099)) (node (lf 1826911) (lf 6493992579054663139336) (lf 1826911) (lf 1826911)) (node (lf 3375437) (lf 8191327228716233981974) (lf 3375437) (lf 3375437))) (node (node (lf 1302559) (lf 9150666010240467468316) (lf 1302559) (lf 1302559)) (node (lf 12953567408) (lf 8634058116775067467840) (lf 12953567408) (lf 12953567408)) (node (lf 9076870068535266164902) (lf 8191327221019652587528) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3424633) (lf 891809487940616224) (lf 3424633) (lf 3424633))) (node (node (lf 96218610196643) (lf 8265123222106065813544) (lf 96218610196643) (lf 96218610196643)) (node (lf 129206375243971) (lf 9150593983432754987092) (lf 129206375243971) (lf 129206375243971)) (node (lf 2023651) (lf 1044931879968833548) (lf 2023651) (lf 2023651)) (node (lf 918828887084204043) (lf 1071984265669754916) (lf 918828887084204043) (lf 918828887084204043)))))))
set_option maxRecDepth 524288 in
private def p34568 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cbc32a867b25594abe1bc80d90676062c14780df255e099c487816324f7069433ac0770d221a343ae87870d6219d493d52af851e0cec06c8379031601dc12586ad0f0e1a3409881a502ca399a901d2030d594936926824aa55b021c001814aa55701dc06f868f0d5e0694124816304ce243a953d2a1254d0f4606a8069006642ac03d8267013e10ac86183e1216e018c034803307a242aa954c0752551487e03b807b049e092c0d88267243e3f0a1ebc06307ad4aa60a89251849e19e69288678a547085495152a7a03e4a9618d8ecca547086469c52a1862e0c64759529f8a12297a37ec6e70df94a763c28672a537009400883bca5330394037c05d00dd458e0229162877f009c1df5297836e07ba94ac0b90a394a36072822900c24a34923514d80fe4532949cb8106563142948c2a90ba51346268914e8cbb1974059528f82ce24ea946c01300dd4a2e07480c6a4234844045492586ba2492944c2350bce1632943c37903494a1661f850918351bc637886fb8f0e1bea941c07f053a031a204c08108114a0616d80c68cb702cc32d812ca4fb038493e527f943a16fc510527d80c20a7c063527b849e00240a552798b2a453a93bc055025949d619e914ea4e7195c05946a78d4e07f23b7c78d0ede17f2938c055042600c4034526fa4521b0a1e8c39307a149b61bc82c2a4d70dcc176526984fe179c17451ed816647b40d5526786be20ca8fac00b016647d431a52658e5e1aca931c2a30ba51bce37386f2a423484405952618cb202ca92fc2a30bd1497607082e4a45748ac0d2525b81720b9292cd2290ca1495e23c850109a9474603091d0848f01dc12352558f361b7e3c686dea4a719bc34752518eba1ac2927c19705560db2926c08724971acc3978654a49301ec070827f243d18ee31d870aa48f0a7c102524586ae0e0a8e8c29f23a1490e26a92418f361c963c687248eff1e043bf465f8cbe02ca8bfc7210e761e82387c78d0e1d1aae355917f057d48fe0cd8370a47b1424317523b864e2e7a91cc2f7068148de17b835f068148d637286eb0e5a135236ec3410c83190436e47978f321e5c317523388ea453a918c0df121d476605c80bd23b148be3c286aaa45b0dcc16146a58ef21a92915c68f24531de432351fb80b2085c8fd52278f321b72160c6ad24060b02327c7870c9d453e2fe8627229e1db2912c60b2429488e89e873ca3d317f48f4873ca44345dc2a8478f8f1e189a90fc04b0135487603b80590366483412486a324371e1c356521980b2483290bc3af22f1485631792138c821e5a908c6570f0a1932907c0cf04de0b02487c07b0082026a330c90f123e074c4b6463b816618ec330520d836607f2905c02d0196476a904c04522c1481e04382bf240b193c901c7870d811b1604080c68cdf1de4337465b8cde1de432d46398c721b12335c7850cd5476e03480b323b6190a900c75d0cf147fe1538370a3fb0dcc1b451fb805e01a28fcc7850d4147de3c386748ddf1e1437751f58f0e19628f9c07705160dec06c91f1834a47be05991eda3b61a2a8f5c1a502121a34332c7870cc947a63cc876c83eb01fc0fa440b8102102a8f3c53b0b3247963208752a3c71e6c3aac78d0ea9478606d81a4a3bf0a841b846a78d4e02cc31c865e83eb0a9c13041ed83da004c0fa416180fa03ec0b051dd857e02cc35f91db8f0a195a8ecc0490135475e05c91d581760dc28e9c061055647460db82048ecb1e7c2ed863f8c7e1d928e7c62d227f44fc30c51cd808e45628e5c0e505d1472603e816086d71e6c316436986d603141b4518d897e116c8c651c78382070c30451c5898618828e1c4bf0c31470630c860b237f18f43be46418c821e263c486268f171e2c29451bd8792128a8ddc52b0f171cd431ec63d0f16189a8dcd173005146de02581eea36b046c8d9c2f9061946c629491758e1e1e3439a46c98c4e45d436451af889217a28d6c2f92357048418651a9833e146a882c5b7079244123b8c7710bf9469e34187118f021c428d2c5832347184c30f51a18e561cec371519f8e1a1c8e3cc8722a33b1c8c3cc877a8c3b160c30e519b8946466638687198f321c628cbc7810d91465617182cf018d464e152825ea32318ac2ec918f8f2e1e643af518d8c3214a43bf87810e6d462e30784af08e612228c4ce1704de423a0ddc1bb03720d528c3c35106aa461603f81b9054e097a8c1c39b08094606040839b081545fe3c286be8a2f067428b517d87be35a28bdc2f9061545e6306855522ef189c3a091758f021e3a8b9c1bb037a18228b8c06307a145be3098622a2db10cc230516b804a0e5c1cc812906121822296c5050a5945a62c891678b1a45963098620a2c70174072822f00dd458602e823300dd457e08881e10051457615185d0880b0204202515b817214621e9c06307260f4a8acc05d01ce01ba8abc05d07a545561fb915389a645463138723229f1e643c4514d855209828a5c1bf04b945263be873f8f1a1cfa8a3c271228b189c35c87670f21450e1fb84d8a28315cc899513f8ef644f63cc8796a277040c0ae5139a2722ff42588c26a27312d425d8be6a26f0bdc89ac359067d44ce0df82a5041944c6280847909a544be2598455224d44b625b84bf16d944ae195832d137e12d44e146198c161862894c45708b62f2a893c3c907d9) (ReplayFast.packedGroup 6 0x21a160c399058233c47d6c13125750b061cc81b3016633c406f80411f5a487414582c104913eb602080df242239648b08f63036603b402080df00b20a2c03b82670eb6092435086af24ca199c95e8fad013a058c19181091f5e00f48998f9a9f5b037c02e807b257e197c0c681891f5a3a9427984ed0a2d4afe2dc80c7055e3ec295ec19b25770c6c75252b9855e0dba95bd1770aa54ab618d8e428b770abc1b343999ede16ec9568398a56b1c8438452ad841e086c7e1804506f603640c0828b24ee37940b381a50d1a193c90d826b010e0014124527781be01ba3c0c0ef03021934329929d0d22052c0d2833906e60d9a32cc7230a06134a2ddcf6f01b2196468d878101b206041bd91fb1f86012c93a8e6724ee099c9568033205616ec0b1809b01c649b482052b38c861924325873b0d2218e4958c1ab08a60b0a2ddc37b01b20a2c0d286930c720b0c2ea804b24da16ea956c05501b20a2c03b80690d5a190c324864b02c61cec3488639013606ac16180e308a6410293bc28b00ee0afc35086c3000a45aa93ac18102ca00bc35652738856027a936c3eb07c2410c81a924d892a492e1c983bc8b77410407185baa48f06c4018917c8cb33dbc06c86590f0337940b3837b04d60a2c03b8781000a1a82915c0370362487e043924b049119667b780d901be01041bd91fb0cb148761339211a462483627d809ea40f099c0b19230a3f701dc13481b10d410e661108d1a872f0e641cb8608a3270354145803104d206c48bec2490d5e45ae9148068a2c30a2c134803b22bf06c4182824903ae1a6c3574799a42618aa3cac1690f091e4e39c85288f23105c3c6c7070ee51e1e266914e8f0b03b433d46a185161a823c0c073240d1de603992108d4f0164353477780a245aa3bac11d22bd19ee149867a8ee30a3c936476780c64a2a3aec18324ed1d6e148921c8eb30fac8be406980aa01a22a9c60d0aa5052e03a814a811701cc045424d80ee0932124c0770491053603a814c810f01cc04343cf80b60f3a0a7c075029d07f602c81fc825b015c09643f980f20fe2044c07301110236039808c860f1844183448f8c1e123a246c60f0919122e307848a849f01dc12743fb80f20fea244c60f0911155630685548a9f18342a745518c1a15423a9c7810ee11d363c0874c8e3b1e0438e46d38f021b4a3a0c7810e811c063c687008d6f1e3435b46818f1a1a02005c77900151b663bc86d88d371de434d46678ef2199a39dc78524e518ce3c286328dd71e143ad46e98dd61ba2372c6eb0dc91b3e37586ce8d7b1bac35e46898dd61a2239cc73b0e711cae39d872a8e431cec39047158e761c52383c73b0e0d1be639d86f88d0f1cec34343918ece0e423a7c7670eb11d263b3874e8e0b1d9c38246f78ece1bda3a1c7670e8518de3cc86368e631e643a9472f8f321d22373c6e70e611c2e373870a8d3f1cbc34f46db8eba1b6a348c75d0d2118d63c386348d331e1c34c46278f2a189a3b9c7930c4d1db63c886268bfb1ddc2fe47098eea17f2376c7730bf918de3b685fc888f1c2422343918dda0e42005c637001518d631a800a8c6718cc00546ad81a60154356514b80aa060406a8217005e05943564511830214428a0c061248d44ee03f9192a267014c8b0508181ce11ba050c07b0141027e03d809e991f01848a0420580c20812203c081080d0836030820c84130184104420780c2081a105c0610415099603f826484bb01fc12e425f80fe097a130c07f04c1243e03f914a84c701fc131412f80be04ba04ec07b0139026e03d809a8d8301f489d415d80fa05720adc07d02b5057e03e815e87ab018c1ea461d8c26187235cc39b22e11ace07392088d57018489946599f8645848234647855e031a1e8c323021102ce95380b3203e420479f905f051a01d40d98f8d01b20f44703826b042a0dec35043d1a1023e3406c8f3f0302417c0d98075051a0164647807b0cb2352410b86731ce2012409990c506f61a8413383eb2186038c1e8809b0c8e058c3bc868f03491a8635582488ce7085c06c8181036601d4146805901da059401791fb0c861e1431986730d42002c288814d241a150c23d92748cb301ec8408f8d01b23cfc0c0905f036601d414680df008204c4738837b02ca0694348875d0d620924133890f09f6027a125c10b08ee453a059c24b01664ab414786591e3e33746d88f2b1e12085c039826b0366092490186b28cb30c5c32c46ada45601a232cc075051e401468d8f6f1bca0cec06a8167005a09ac92640b381664ab2288c07501da05940a540b38166144232bc54b005116ee215846a8a230c5c80241518ece1ae2059c24b254e0c5c1478d1b1e3e3dbc06a818b06760de49588e670266410c05980b9033a411429181ab0d2219d43ae81630d62487a059c221051e03540c5833b06f2015403b85bb049e002400280690c86191c3c287790cae19cc34780b302a206ac26485110a3e146482245bb84420de406a805500ee0a3c35687870cb21b0495980b324da0fac2dd9190a567015432c868d016614340d552b182ca49ea957c0d523f5092e12592ad862e403a125d2a7062e092a928d25102ce05946c752519b8a05a472c46b3851e03641bc82be8cf701dc0c5833b24a2052a125c28f200a3c7c03b818b06763dbc06c92af1bca09ac0b3824b0d66)) (q (ReplayFast.packedGroup 6 0x3b147c08181036601d414881311cda03b40b28679067200f46fe922b1fa235bc1cc86a69adf04d484d80e721320f941ef908b25aa424a353c06f0466427a01ec19b00ba01ec06f86a7212606cc148805907aa155c8b8921907120e4c3518635007a422a353c1b305220164221873b0d4e1a2c2ac81a521420dcc2dd444388864b42350c1a701121a4e327868c8ce7011403745b984da457a1ccc043008a39b47e8816924550b0601d83050211085e1cb83bc821b0e6410b82151e5602cc7bd818106f6043469682c11bee124601681670d590b06146821501b206041bd831b1d7a452c735844f20e6111c160444f87d604cc83a42c181b2038c2278163034a1ab434980330c7241ac15f842b0581113e071809b013a099c21582bf20d61b0c019916a821b3dec7958357021a3cac7bd80d9051a08541bd831b1d7a06040b381a50d1e199c346864f23ee016403a868b0e761a4c31c82c302ce04c409a8e6b20ea03b401a92dd0112042c370844f090e1c1420b44778c820cfa086cdf701be01ec146821506f60c6c75e819b00ba060406c807519160d5c18981311cd603b40b281a50d1e1a3434986a523ee18e428882bf067e031c37082af02a241e413a803b02190e46012812e821b0c4c34c866500b206bc18281db03fa18d408685390756156423b83910dd9111e03a805900560124025804d00d239ac7e7906b0c8a03b40d783050cca1a6431a810d0756076a1e5c0870212199c328424b86363af210bc3990366085c13580cf00ee092c10a86a106f63c22125c39903660a3410b826b04921ac434880cf049606040b3837b0349085e1cc8217042a36c40d980770166111c06c837b23f61a847898267009612440c18e990b7233743398e8501c63d4c09983ca8ce712440bf82150366036403b837b0d42099c8fd8f13051a39249578643245e093c19c91d500964b022dcc0770d42099c91891fb1e26012c06f920c8923036410a837b23f63c4c02581b300ee1a84133849119ba16e47248fad017602e40718f531cee0fac0348f5500660f847a5924d1e9d16e606c828d00b200bc95786ad0c86192432581630e761a4431c809b03560b0c07184531ea5124610a81b301b201dc1bd86a104ce01ec146805900ba037c91892ab02c61a948f981a524320c6c3498e990c72066c16180c70b720abc7ab4447842e3c221e5c3eb1ea9085e1cc80b30496085c10a81b301b201dc1bd86a104ce4af463f8181257e066c7718cab0ce6363c6b781331c560f2c0198e13009e0f8c7178e1f07a6492c2b48491024244ca1e5c0d903020fac0d98077051a016403486430c8a192432591f9245e1cec34886392432093c0d582c3028e148c2dc86350c7a0f2c2234ee3a57e066c0c08d6f1c8704c49284d6f842a03641bd828d00b247cc0d2868f0d261a2c352863924320b0c2dc8e31055e0e1c964421784960e6405992cd1ade085c0c080d9036601dc721804906360dec35082671f5a02ec05c80e321c60fac73b806900660f84771813321ca4b5487c4ee39db63b8c9268ef0a1c73bbc87181332221438e10b80d9256201a401983e321c64b5487b52b183660a34916c643245e464e127833906e13eb60248e8582f6026a73bc0d900ee0a3402c92b09c87085c8c9818101b206cc03b828d00b20dec18d914b0d42390c730826700be012c73b80e31d064acc7d64e7786f601ec04d809f02c647cc3568e85006610ac73b4d6f81b208541bd91fb1a0a012c0d980770d42099c0c0828d0636332c96f816302ca026c65a80e31ada04cc6b7852703561a3c91686a50baa175c90c8d750aae4b3a96fc37b042a0364146805923e6069434786930d4a18e490c82c30aae16e42ea92cf1ae94b3606f8399042a4b32915c26d2455487e01680cb243d4b7607685110212458617a833e879b06cc02c80690c8619ac8fc873b0c661d7490c8389079a458296dc41501110e6678f839920094b660718291036601640158033211610ac04f826704921d6c90d855724c20f4c1e39092a13b00bc069818100ea0a4493a806906e6190c84e80bb2591427606b829100b201a432192c90e76030c84e52d781c605ec216809ca563190c324864b0e764b24348863906e64ac27d6cfad07c239fc96ac39322e14b4e1c983b8a4a7148c24e81a724a604b284ec43725a6067c84e52d388724b4606382af214117f637285fca59f0abc2e852cd84960e640d98041259a099c96052cd81b201dc1bd86a09d0b3a0c21b84391d0a3a1c965c19f0c8d48b605c80bb05161a4c3458639245a4b22125c399042a092a8becdd70d6638ba160c267013d092e1cc81b305160b0406a824b22fa3712964c1b3245e4b1e12792c586720d9a8bec26b005a45f2961c495077945862ab83d71c3d092e1cc80b304960c6c75280f3190b066c0974679829619e4127424b8582464c7b1804b190a0e640d98059051601dc0598e5901da4abc01786430c8a47e491786330cca4864124824f0a86099c19e916104954b06906809aa2c30ce40b191d7013544ce8b981f29f5b03549578069006639da160c2c101ba0e646788fab1f5a3ebe7b186b31f5d3eb618d91611d4a04c472c465586363bba160c39903660a2c1608dc519e209ac12492650caa3eb46e292512266396295fc31b1b3d4af603b91fb0d4209ac6eb5133806a) (ReplayFast.packedGroup 6 0x6b47038d6f1b8906b6004803d089601040d6806e889706cc33d831f01da090e12181311ade3962121cd6f1d4906b611a90c68297083c0374109807a002414881b300ee0164084812d02963524655833b00f6093c90d9261063e332c02f80c7033a35c421b84451ada35d42f2867682970c5c7c681651ce2051e09892a48213058c004803d054604246a48cab067649240858d05058a0d4c2d58211136904260848e0724a20c7c0988d9e8213058c084412d831606047c6410b82c648c404d8cf10092059465a4109a4620104162806e815f0c5c6a44009807a3c7c80280af1a3604b46f281090542051c7b7844b00120a54824810b01d241041f383e1208e40ac81a83930ace0f5a085c29520920604065802d190e1a9c32186450c924a743278691010e069c133824305d6052c0a787890bca03c439190410a4a134a004c03d1e3e40140578d1b025a37940848f6f089606040a382a1019648ac7e18009017203a482080cb005a042c1f383e11cce40ac81a80ed00a60e4c0d683bb0c9a10340444009a00a00f478f80af1a3604b46f28109028e032c7b78181005a015403a80090c861914324873b0c9e1a4404481a7081a147c2268469208100262258181028e0a84065802d00aa01d403486a7041e41241728267243e021c004864d0ca64a7439d8691029a11140d384c9208a147c0cf85170f023aca225c181028e0a84065802d00aa01d41b986ad034a083c3468691043e193c8fb90471f86021c04482670896197414a8243209214442f18e6705d2042c074904088971034225904101d2179c23546a780d2083c69c466b8a72154a0d6d29d1cd904260578d1b025a3794065802d200a3c7c01e901f05260cec0c5866b2456076400286751f86193410780870112099c20681091cce042c82080e91ede069c28f84688217013c1f3926d205504260ec866301da1e54084810b035a0c0c1d681eb00a640aa335c12d1e3e37940a3c1671edd04b60578d1b007a03840a3821f1f864924025812c8757179c2374147807a038403d80af1a363c7c8028f6f01a6051c002901f05420eac018802f1f86399c0bd92488757034c0c086ad00d20dcc32186490cd64a7434881a7049a3acc077875d029605342808339208a067c1b3424d80be066c063400583b2190c0348003000a19ea0ecc33b05264a7491786a70012093a0a3c0d301c2015403a816302ca49247338fc3009206c4018809b013a01a413386430c8a491c9178699052609340ec901f067205240a3863306d20b4427b84ed085e278c1d5902a8d4f0cec0c5814a815f00f480280e5015e1b9c6f28f1f1ede06040b380cd1ade407c1508e770d4d194632886530cce1a44084832f034939de066820f006e09b49158087208e0a5432990490d22178c93581a49adf0a4c19d83771add39b6962814a8dcf02bc107803d0d370394020806e8ce30d9406341bd8b5a18140de80b1861a07c2057cf1f200a3dbc0578de5007a02c43534669803e1e9c08d81f0816303340b38181036200dc13680870ca2194c34d869103ae0c8c0d240af807a3c7c8028f6f015e407c02080b1014e036c82092d70cde3f0c02080e51cce144e01d921d22bd02ce150819f251502c63378fc300f60604072805d016202cc14a90490cd2399c09881371d66410c07792530a2519a60d880ed00760c1416086630cd24a7434f85110486075a337c04101ca19b6924812d84fe4832059c0b100f60a840c080e500ba04b47338131026e3acc82180ef24a602ca096c1b103020394076803b0582457c333826725560dcc1728235208d02c603d82a10302039402e816302ca48c49248e6704ce3f0c098813703623acc82180ef0cde02c414a9049025a144e9659044825b03bc0c0849d0a4604b4336867124361b9c12681490a2519be12486af0cde04b424e80b38166031a33bc5d10b9e04362a285ac815f0a4c19d8377015e37940b380cd1add02be73b8e6d00820cec0768511021a19ec33b8fc3035a0014333822f015d39de0b28e6d9cce38ae09892a09adf060493d45b9806a16e269cc2ed0bc6411a353d1631f85110e03d80c6821b06c414980ed007619ec903915e8167067c82240af821209fc18181ea807b0434799807520b6403c1488059016600f469c92a306363b140cd8f810302034c0578dfd005a059c03486ad0c86191432483730e76193c34892c90112069c05d840d0a3e11342349098815f066c03d80af01c61a9c84c40af80f6034c0c0819b00be01d41488059015e424c221873b0c8601a496c83e1213102be03d80d3030201d414880591ade426496c80690c8602bc39d4d6f83361a9e84e8e6d0c8f03cc09740af852202bc96c806907aa190c2ab91f924310e660cd805f0c8d00f6086900f20b60a447998f81007a083c108909f1fa20114359909900de02ec06f8dfd02ce1a9c21a839921251a9e06d818100ea016439d868b034e0c6c2938ec5026a426a1ccc4392142159c2e983d7073e16b201ec10d1f02403c82d81b31e6601d4148805901660c6c762803d0192033406d8dfd213201040988e6d01da05941cc90930d4e00ec8af82c104ce198c04f863308560e2c84543999e663e04736816501da416c03a83990d4f3f44359909e873306cc148805900760b0433191f90c6648641c4855707ad00f68078f330636))) (q (q (ReplayFast.packedGroup 6 0x6b21e6c04105a201ba160c0412421092e02080a701923a0c33785131fe906b674385591cfd051e0208e590cde144c7b1412d808203240378235035902be11a806e8043002401080af1c56051a010c0090366000c05180a7019200f4010812d04960c5c7388f8d01da036c86191631fb6084402081b300b200ec8af82c104ce198c04f91f90c6610ac90c83892156155c8ab838b216d092e0a780ed0cf6381c0668f8c829f39640668d8e825b35243c28cb480430c5c01040f1996a059467840219ce205947c64003801200f41588003191603c4096821904960f446fb802d00d219143278087004207248a34021800600f400480f1025a053c7358f2b04320f446fb802d00d20c6c75e824b0c8a193c043826700ca3dec0c0849106e60084074844f20e5008632186eb05420f3417582e50042175411d85850bc6179c1eb907920e641bc14c84390ab2170a1e8c2a100f603841e6c31b049a3af2125cf2b02c6092c2218df68497053c73582191e5603842239249013602747e78267035e00c493886450d320c6c0eb8ebd060603cc27b8128837b11d4269414f9e56086418d8ebd03360a847bd927506e60dba078c003001200f4696812d01e20a8469680e5079a053c1e882e5050a06f4098824a837b01147958df7088606f40be88fe8887059c7bd43d19e5637dc15080e506e63dec0c08167034a1a3c333831b1d7a066c09886691cd600147e743cd879a1a6c69643cd9a5a053e11a907681e30844078412d8006417c18b800881e3458c7e7400581da0b02001c009007a000c00280f1025a36c410c802d19060d5c14881b300d2190c917824f05ee1b72096c0f101c201ec150831b049a3a62078c21901e206040bf82a1052206cc0968dc5005a48b4034412d81e2038403d82a1049a112a078c219025a0a840a780b901e10f1e21b873a81e306cc14880f12325053e0d9829101e209241278339054248fc0a742438d920c1a0a7c267257e4aec0a784910a2e0dcc1728231035b0c6c77a414f852201dc018826d1b3e371407783cc825b0864150807b01c20a440968643049a06cc917824904ce093c19c86490d224aec0d6814f255906b615080e10092026c0b181a506e60d9c0bd91d8825b086493880e1054201a4015866d00f6093428b4005800a090c00440058006002401e800501c203a40968f8d2186086418d814f07d63b347388133218904b6096829103660cec127821901e100160018009043204b401e800900060a440d9807700b20014078824f0676381c01680690c861914324873b0c9e1a447c681670112069c206851f089a430c23685e7218d03c6148807700b21abc90d92290d4a49840349219006600b41e385571c260f4c70f4005807a00240018291000a03c47c6814f1f5a39c20a7c0ed24ea00bc0b280690c8a19941e84005852206cc03b80590676001412781630d5e486c92492290d4a49849388069243200cc1e385571fca0f4c7f840f184ce09fc9238fda8007002401e800301e233740d6831b029e3a620ecc2a106dd053e072819b00ba0a8414880c700f636c40a78f13045e04c47248f0900f636c40be816b0f4d053e2dc814e835b08448b18f1281e30a8414881b300ee016407880b901ca03840748cab19e235b40b38181088635cc0ec8439086a35d46b085670359110e07280e91ada33c4148807700b20dcc17181a50d161cec6b98439086a35d46b0856722b903c61508291036601dc02c80f10636332c02f819b19e20604326820f1ae6110c65581670a0606941b982e505da099c2f185e7049235d46b6921b08724982281c0770d1a1a2c90d85030e7519360788cf105220c6c665819b00be0a842218cab02ce48ac0638d05001e19341188d728ca3066c1b745038492099c17485e30bce35d421c8d6c81e30a8414880f10106140c32c922b0cbe04c4328818122c63d8a328c2912456458c107829100ee01647b18e6101da00d47fb8651010e099c17482e50bc6179c1b98ff91fea069421c91ee8cbf066c150865f0cd3017411780450c9a031a32fc19b00ba0a84063813102fa1e9c11a8ff68cb3020c72145038522140c91591630a2d19363d3866902f9145e18d8ea88a07059c95d40f181e2145c2818517033601741508e43018e04c40be87a7046a38ba28bc19b00ba0a8422140f181e24afa281c21122c6375a078c07b089601741508291036601dc02c80f106363a9406385030cbe19749328691049e069419c91fc8a07067c7798445086e3bdc32a85e52102042e279846a81e3010422582a1052206cc03b805902c6042c04e80f104ce067c124921b24c20c6c7798437085a1952225c18103123a920ecc65f24ca4b1a078c05d0885000e0048291036601dc02c803d01e2039407080e919ba35246788cab025a35b419d81670cea19e412781d9034e000c90d864d24c2113404440f1801203c4121c3171e7d06b62f1915c829f04c472441098db61a72078c009052206cc03b8059007a042409681ad048631ec6a48cf1067619ec33a824f01e2069c358921b240249843c48659029d090e148922b0486458c7ed424383661e5418f8242835b020c0b3925119e23e3418f81311d4904260048291036601dc02c8109025a06b46a48cf106760c7c33a824f1996069c358921b0a3e4804930814f0992140c28b8d70835b) (ReplayFast.packedGroup 6 0x3cae3b68f138e86153a784c1cf11b13bde33b85aa9deb16c41b54ef38eda18fc2ee4ef18a761542771c1e305093b3627f92249d0736347414dc18a0a45526c6cd8d1ca605a46e04e839d063c1a762c6e5246d3ad68b183869d67141426a4ea99e863e440b38e0a9d4b007405e812e9d371d4c3ce4e998c7e1db2743c56d0f1d3a1623d84889d07391c0b58dae9b1b05940b38d8c9b9305a46e44e7f854a06fc1034e77853e06dc11182069ce3279c1d789ce9cdb16fc1b5c63d06d511de12284768de307140e3860887f71cd4295438d88760e341e786f107f5196e077865a9cd73c7c2098f1a8427084c0d781d69ccf04741884e619cc214842938fa09cc343bc2928f9e9a830a7413c81b904b91e5e3cb8d410432405a3cbc2150442348a3bdc7970ef539661d891789c9314ec2a94e4380a6085a6ebcdd7018e01f41aa4879875a0ec443c4e2f899e0fe2715c5730419021e92c80869baf01fc15380c69b1f04048e44d7599a6165c665465b80ae196a6b8c0bb0b9d35be16b80930505091e14582bf2406091a6b0c19501f604ba28bc1970696145a6a4c59b1a730d5c120834e9a5b1cac3d08cf18b6a18aa177c0e1013d0b9e17780bb05cd337612285b520d132d689e862a9917116c8c84c87898a1892085c10b0a69320e28491bc98ff49143d34c7b86323ad246cc5390aa1231e23984ad091522de29c85b70aa21574454c72f0e791e9e23987a691231e6c29c873f0aa121ee39c87a08f4f12b491e848b0f2b1c443ce4785875a105a3c1c11b06191e0630191aa8ecf180c186475d81ea056a3adc5b50c591c0e3a786568dff0a9c1b746f38c1a1db2354c39b07ad106603a807900e61bcc4638419112213dc275887b0d5222da379c4f108322242376c7410ead1bae30783c188f6123a1dbc3b7002a0f02373c42508cd1b7622d86b18eda18fc2ef46af81c6027a23dc7150ee5106620c88c708f613cc393887b0e220eb4358441980ea01e403986af03d622dc276887b08aa0eb420c87030e221ac68c588a88d5f01e403987290e0a1abc45b84ed10f611541d684188d5f1c9c38884b908ea12241d888d88d53115431987290e0a106a353c70508391a96282852a8d47055c34ec2f906a91a6e387873f0a9e17dc2444693876a107226dc50f09b51a36239867b8e1e122233cc35b068519d617c830e8cdf1e24398859c8cdb0b7c2f54669a28a09d2333c76d0ccb1d3c2cf466384ae0d5232fc48b0cb31c543c186188caf16d42ce46558e621bfa326c70f0a1218d639a85288c67141426b45fd83d6170e23a85b98e4e15b6388848a8a870b7c1c34517854e0db2289c6890c4d1446164928084e70ae4139450382a21b82271c10702e111ee03a807909d213c423d44cd85b20e1a23dc8b703d622421c2c2d90709113e12b85a8889b1e2417a92270689112e8df8618888f095c1a7444384ae0f4617c834e879b0b642f643c585ea0d121ccc1b904bd0e3e03c807305810e2e03c807704910cf63bf875686770b441c042c188b2106a127c07500e6092e0d1816e849314ec2cf41eb88ea13620d9c7050d0906b600881ea834f15743a486ec832306943498086829f013404e414b89e61022096c14b031204b20a5c14b1d2e06447a2414b831e062c0c98e9a825b06340c58ed281e315142d340b380820272057c19501f6056a054c4e30d8102960438693034d028e08082f902b500f60728047015d00ee0f681ef05f60c32017c051258500862a686568017002c21b844121ed002e889843521f500262b685710c1100161cf839d0c11000e001800b000a34b40698f7a800b002c00180a3014a029c004803d1ef6001406d9073019a37dc02092d6800b3dec7958c8b00b239ac8b180ed02ca3f3c0d7803b000a198c94e91f90c6614440a6847b042206bc0fe854305ee0c5c2fe833e8017000c01080d31e12000c01080cb01a63714001802101ae034c005804925ae3eaa005c0030042002401e800b04320a8403d80d701a606cc05180a70192016472c8fab01da00bc95d819b07321d9c7d88fa50ab248643ad86a304ce18d41c58f9b009a49ca005c0030042034c00481b3014602940538059007a3e3472c833b01da00bc12786790d5e058c352800b24920e247b1821324320f142ab83d71f490086001803d004233740548db1019a3c22054c04101523c2406d92d71ea502a6020814b0cde3c4c724803b014e03248af8267058100860018009007a008405480f1025a04c405940f1815203c40248cf101b64b5c6b640f1826203c20a5c0c9029503c602492bb01b64b5c32a40a9815203c4096ccab019a33c2078c2a10366028c05280a701920164928814f01da19e419e80f10166066c334812d019a31fc6eb803b000a198c94e91f90c66053490c847b0a86453a096cdc50b723d8a078c0f1025a0334108917c825b08447d740f181e2033406d8e2881e337140688faa81674afc06692ba81530a840d980a9014a029c064807b025a31ec65a80ed01e233c433c80db067a35b40d6831b1996017c0cd839901661d9c6ba8d711ac2156490c86a30d5247dc379814d0a1e13341e7838f229d06b610782111a0a49a46b941478ea61c9c269412d819201040a580c9014e01ec15081b3025a066c0a380db04960e643b382c104ce09243ad86b124020f341b383390a22)) (q (ReplayFast.packedGroup 6 0x4bd62c391a2a5e714ec88852f18ec2176a977c29f04154bb6011801103e14bae0db8208a5d318142be52e785f20d428e8c22323a14b9632381429eaf013c09444a788e6129c2588f56a5771c3c2454f0d876a3922253c4b108e6129a6e4d2bb1b923c32971c0e90a694ace1f092b2a5c308bc939c0e505d91d661aa8279230d15fe2bf8d7b0eb236022bfd2730afd4b7e08387a6a5bb30341da8bd6810f00b404352d98aaa44fe84e85da8167037c0594907920e24341da89088a9306e40f741918a9200a2056d13f0c55029e05680a702ce09b401b8190a5a30d541b8513b837e44ea043c0cb010e01a2081c10309ca4722482c0d300d123c62a583ff0b4d23be47788f1120a074448648f1839a073c48e48ef91de23f40e988f0a59b06dc10652cb84ae0a028fac07501de06248fa52c9a592222425a8882a59312ec25888a0a58f0bcc8a752c1816e003496052ad80be4ab41ee83e11db94b161ec8d78a58711d424452bf82d64af60668190a57705ac0b28db4a56b0ec425790dca56743841f391028927006c00684ed09260ee2445c01b001a13c44454cef99da33cc1ec8ceea563018c02e92af9ad235741ec8d7aa55b017c02e8cc725570f6466652a5802e003426081288c7709bc04544618c761182950c245226d4a762db855aa51716dc940c35d0c5949ee87083e9221149d61ee83e321e149ce1f183e1223107f62ac81fca4330a4490c488b89e60ee243ccd6907b63572209cd6d082632b2436c87910da0ebc445457fa2060fac884457b8afe17fc2bd527183063c0a936c4010b4d196e0c4865aa4d7030400b84fb02b923760e98554912b006c00683bd00c6018402f889511ba239c45583b107923b6418d9028a3330ec42399199237947ce463810502710eae8f984c30755499629c854ea4c311cc8de43ab8756498493283ab00c60184934c3e107ce494c814526580c6017c00d800d06360ef41f083e71db1498693080c100ba006c006851b077a356a930c3ab0182018c02e83d90a36359a92cc8ab0b12160c80a5253803600341de524d87c2360a8f9d1f30756018c02e924d1afe0f84883525188e612228f9c3ab249a0f7c774504d897212bc45050158fb607ec45347e3918a07ec3ee43ab80c2017c02e924d0756333c18d8d2087571f8c31087e3249a02dc3098625075640542c4846f23e540563ed87e707923ba21d5c0b700c20864110904d07564052926c0c10a35491e05b912589da11a281dd057221a156489247e3a49a491c060806300c2017428d92510b121f8c8268d212076179c80a822124391f8e923924d0182146c92885890aae12ac92990410bce130c3f1525380c601746bc910104324872928c557018602dc031806108de174482691010ab2447a926d2470182130c28d80b700c2017c00d800d23e611bc2c1888f11ae0ef41d8903106363b7a8f9c06100be47ca923d1a30182146c25580c300c2017c774924706de3b4c92883c9249949461ae8856a48f030428d8ee90956187c309924707054936060851b00c2228445385290e6644f4315855920ad491e1ab9247079248fc4505247a47e2312774c06300c2017c774831b207548fe31787938f261e82917c3c9199148b613c82e4a3334664244522b85b207ba912c06300c2487e1e4903ca43b0f243ed521b879248461d89028a41b345c110900a8fc7006c00683bd00ba1f8c44788d70fce0ec410a82191a691f8e02e87e30ab20f243ed82150432350a3f1d20d0fb61f5c3f18473076246f41f686f70e3d4836031805d042a086469b5207a1f218d2901d2b5237947f623991bd0a5247ee38c8732a3ef018c030805d0036003481b8d1d07ba0ef481651f3a09a0c6c77d5041816e41028f8c4e1080907f60d7829903f947be05d85d2a3ab0e5420251c3830a0ddc8f851bfa38e081207fc0ff025d464e2d0917d8746101a8b5c24107ea16ba8afc74f0e51452e02f805d0275451e29d8541179945161d891338a76153a888c3af0a9d43ee28290fb0bee16648f1862aa1f7141469690b6a1f312e487bc3b10d3512162fb84850aa543963b085dea1c714e42a784170e0e1d12861c085083f1db4382841ea16f141426950ab81320a0a026c04d01410436040807f021942861c082b10bb5427e2df855ca13b1d043b1509ba2ee236284cc53b2441424e3a08550a11712f48e050818c0e0c2a80cc597203141e676b83171d7541de76b90278636409a83ac08100fe17fc2d650738a82453a837c60f1fb70bdc7ed506ba05a0c6c76e50699d4e0c6c7df505f839e15520d3c1fb034d416e1da9178a093115c2ec50458a7218348a75023a04636842078d9ca04710442098edc892306042484ed39da60c6c811504388b63d2a820c5e108dd40d622a8528a03f02f4040807d0c02146c273500588f6231a7fcc4c50c413fde0e983069feb1e241af8ff1a27a18b27f2c35f19b93f6e1af84769fa317dc188810509193f3e1da854e9f6307248bc47098e121c542444faf8e2a1c227d6c60b1f4b18f43be91c29f4316c43164f9b876212227c6c0bf017a0dc41c14f8182923b1676286268d971d0c3654f7b80f601fc16c82829edf189c34481709ec711d42454f57a332122a75ec24507ee417c75e831f20093d561fb859e8e2f1b3c38b4f4f805a01a27a5c76d0c7e1762799c74f0dc1) (q (ReplayFast.packedGroup 6 0x259c62f85b7020e3a422fed3890bfa4cc461985091ca244144ba4e51820e068c72f4d89847a09e411d497b8c2615da36ec40b004a005409483951d1609041fa8587189a447c4bd82b10dba316c62a8bfb12ce317c1d885b7020e39f236ec6110dba17f24bdc3f504823a2c2058025002a04a42c38c4d050e07244bd4c4da66a1844381861126424dc48f28c4918ce25c428285bf020e3a3a4bdc40b004a00540948e8b223e3134205839512f64e22626cc551cb22fea4bdc6111d1609041fa897b128a4cec8ce938292f730cc25c850912f618449c1497b9cb225ba2fecc6b181e31344bd9386825b4acc2058025002a04a41ca83a31d160954128918104820fd413381f1050e0bb48cf80b91cfe05746c48347025e04b472893350c2217f49b85335a64a183c9af4e51881600540128129072a4d64728532b8b6e30224bdc97b020e303a98cc323064a272a959c40b00360e1c16b928324770d941c1519f8c2645042c0519d8a0a14245ee511f96022bec5718aed0b6e141422d911e9e1f11d485b4e6188ea42dc25d919c9cb712242518e5787b214a272ac35d0f4d393623a8e4d03d5394e85b8e4da33e1222723c53b26fa153a6c4c36f06a119ee2878c22866b0f2488341a780a60ef209dc4ed270a09041fa813b0cf60b540a58423034e0cd46c483232669363698c8c609b134acc91d43358816009400a8129072a09041fa8334834f0b540d3840b004a0054094839526b209041fa83230c224c8419289c48bfb18442fe93211b12258c083835d1b1a391a6c4cd89065e23f26c4c1070346394c7268e551b12397c72d8e571c9e00fc068843700b64caa2fec611272a1844730932112662dec2fe81070a0a397c0b38d92834f102c1d182d505b6009400a812904a24604120808107ea4c9472881a7049a01bc09c41a784aa0944120835105e2180c10281a70bd215f494841a78b064e4c30789a115be2bcc23a85410b7e069a728c3f504824c945718aa715da11d428290b71b971cac3d093128cf713b409d939704fa052c205801504aa07c499b802502520e549c2824107ea19ec308935927324c849a783f504821844990840b004a00540948e5112862fb40d185051b963c3c0b48e5e9ca30fd41208611264239441ab934ca733090499a535986464e2298cc505189d19ee205814b04aa005499b93850cf60fd4120938526a64c649a983f504824d6233dcac915c624845538aed15ea2c0c23a81a3097619ec2f685f10b0a4a4233dc4490a5e1cd41d8867aa72f109c1435383834646ea99ac61126424cd29acd32126b14c669908aa2a5670cbc1988a229ca3394498f4335a6a64c6499292b326422be419a89a0a5672a8473092b2a66f4e3421381f1050d04ee276840b004a0054094834d02ba02e40ca938305aa052c99b806f098e04ea8ced19d0c314cde2058025002a04a41d183a10c12108c30992910bd2186c99b538fa71e2d929cad32117094e4e29d859f0eae4e463a09144a70713b49c1538fa6422d822fec611020e4c842fe8b7aa71b162421185f0a7171c8c3995389926a2e245c88b6516fe041c9c3c505076239ea9c1c34d08160e8c1d084230bda4e0c2f846658a761994394538585b2102c1d083a3084617b42f88385068e4e0e304856525214e061988b10a6332a9c98c8b02a5cb4b940a0537f8032030c132537d8dda167a9aad355262d4dbe9b78c06a6f70f242ad535fa6424d7c3375379820e231a746c3b1231530ce4a98c35184a30cc08385b708b63a329bbd1710b014dd689e9350a6e74c848f28c6ea6e34c848f28c04a6df0cc45b0536d8c224dae0838e86a6d30c8c5ca5367866224d29b2c323173d4d369a692df26ca0cac4995365820e1e9c1988b6ea5bf25cc96f8c30a6c725f496f8c36a6c312c430c535f8b6a2bda9aec74f0f3e18b29adc05d02714d661958af8a68b4d145b2535792fe041c60953558ea61d5a9a9c60b0c1e2b329a8c5b70c591c0e990876d0e06315a9a7c33118b14d3662c833117094d2e3089320a6930c9c63053478662301a9a2c33118210d16313876d0dca1d3c1a2534393ce0ccc60353418762392299fc1a302d94cf61938c06a6774ce499084b317c14ce62598be4a66f01bc09d5335864e2e52999c1bf054a0992728c107034639441ba8e52a66330248828be4a65f068c5d0532d95520cac582510588b64412995c2970ef14ca61d88552a64f4954316444d8c2211345925325958a2b24991c60d264314ec333531f866225ca98ec33112f93dbe30781071edd3a2e15485ce9cc312ac74585210a4e39842438e5e9d173a2c87585231f390d162cf85f90a760d14549531b90260cac4155319866a26928f2d1e50cad4ace5558aa715460cf630c853b067a167a745c4871d16148c72d40a5819a0292871c3af21c549ee22492b28c7700dc31d5275a4ea49ea87dc5b521f5084e0188212a5b7034496d44db88f2136a3b8c0d90ee138ae1568e2aa6270d743175277808249da054c19901514b5e02492d6921f0a94487530fa61e4c4a98bc5410b3d4c562fb84d8a627027c988c015080d4c3e05d825f004e101a986c2a9018d4c2e2a08666a6134c1442a41b3871e06cc12753078c221db2982c1d304e94c0e1da93018f1a107297fc1d10aa14bf62ef92fb85620e1a97cc707075e107297bc5392221) (ReplayFast.packedGroup 6 0xed488fc7730e0e10740418fb1050d40163078ab515ea1e1633787730b621c1c1e684490f092ee657a930b15e5254e5e984bb17890f069cd8611048213b49b184ef07ea0f049c78953264625145f28bb909d24cec5fd4bb98c2213a49cc8bfa92a71844601930b1802199c33785370b624d1c2b6c58312f50f069cd8611048213b427783f525be13a41e084ab0c3a15b49918bb9076a2f244b384ad12a52f263088107223e12e46124bb9977212b45e4456d87f64c2c61684ad18a90fee62984ad18550f0630882410ada4c8c1fd810707822dcc8028b8887f7254c9cf893a87834c8c308810707822ee41fd8bc88adb15b45c88c2d18aa25bc1fdc1a30a124e541fd456d8c2215b45b78933170a041c802456d8c2209042b689630c7a253c284879b262515b630881070ad94b7e9cd8611048213b427783f525be4c8c98e84bd12fa2f6461b8107076a447e239911ea63b4c8c308931d16e64dac49a531da646184498e810706622f641e0c3b507814b7e9cd84ef07ea13a496f536b88e64daa98fc4731d0d4b7e96f931ea74731642568c30a63f2e441988c6ca5bf1844120931f020e4b7c5b7900517094b7e120833106ba4b7a9cdc24109de0fd499284e927354e861da9250a737183c9cd8aed12422a9c56b81a3095a4e5a9cdc60f26422a8c5748ad3095a4e6a723c915123a0ed4723539f88e60ed4742539d8c1e4c849b0c63d15a61df49b0539ba64224745748ad32733068c9cbc50923754d8e1cd8406a68b432485d83d9215d4b7e96f8c0726464d1296fd2df26c6318296fc61126424b7c62c53958c2218f299ac329135104b609684ed26e6109c141828505920b5499a836f032e102c0dd8b30a66b0d3c17f933503e14e4e1798479229d4e2629d914ea70f11cc60b5383896225329c0c5b123cd4df62829214a6e70b642138282a6e30d3c0cb815ca6cf0a0c14282d503e14d6e02f935aa6bf025c14153598b0a07c29aac6130b014d3e28784d2a69b1d0472453438a1e485299bc509182d4cd600a840a8eaf1d5c3a09132a637182c3068af8a3cb4c6c191919f864e21a2747c60b0c2220aa5a2c02508150cf6062833c967f0a9c0cb836c8c6b1c9431a4b378b7e3112598c01503e12cbe01191c8964b11cc3a94a95891e12241828484925311cc5b5412d89f604b2332c32b154916e6566844d86562a6a210c32b15450f161958aa0868b143c568433395f21994578412d89da04b412083f5068a0ccc1e284210c224c848f28c0512e24cdc5a044218c2209041fa932123ca31221e2c12d068a0fd421083c5128a11d430887890e46134c2878952878b09041fa83c50c222c948cf8b3e878b05241e286e30e5607ac226442189da04b41a282411662257c5f88107188e0bd4308878f0f12465c913830722c207441ab835b14060cec5bf43338c221c0c999918104820fd42109321152a0ccc590894302920f14370874f262e30042bd85850b064d0a199c42107ea09043089321152a1c0c999918108ea16e449482f5165e25b42bd85850b0623f41998972965f15049aa45b987ea09043089321020e4cdc23a870307ea2cbc5a185b91666118c1e6833116192cbe12083f5266a160c59e85410b7e3a3c98b4a9597da256c0838a9518960cc42668b7a952b2cbc17a824107ea4cd42c48583140231142a085bf262e1d5c8cb874d060e24ae108855c884309041fa8a9508422c944a28149078a1b8c39584db17c9108654a870304820fd4495842112fa2cdc1e69366966f118c730896688430fd40839337168e2cfc9c083cd08c610842058b37004a005428283b1025239ea495c4750c2209041fa93350b12160c5a288ff12de24ac4ba81d107620bd429c91e90aa52d1623a8107168a4cde0a481eb23420f125a2cb45167d4cd638185eb053a0cf25a2c5890b0626d45a281d10a720ec42a99315891a394638a8744952b4ccc1208b3112be2fc46238107152a313c19884cd16fd2a5617a8a950d8e489c8b0835706b60e145bf4a95860e07240e88a0305aa162411c470385520cf21a2c12d09da0d122e1c5c30be617d42cf915f09b1170e3c486670e464c521a2c24107ea4c9430787890e46170c990834515262b7c0a4891c8b872a545718921029207aa19ec265004e102a09dc5b7239d04b6096813b09da0fd412084f3067915b6333856d0f1d0cf67288611266e4dc430887030b864cd49a684bb21f60cf44ad534da1f6258299ac611020e4dcc333878f097615b62fb856c8b874cd4308810726e64c8425d85c318914cde308933717f6304422584b517c94cde308933718c2112c2588c24a66f184499b84bb08954cde8828c4e8b733c3c23a84bb0b71394699b8e51269a2ba4578833d09622b429a6d34d269e12ec19e90fb15bd4d3e87d8ae6a69b2b9457b86658cca3c3a99bcb0315c62bb47308ac8a63f1844990931f12654cd6308932112e14cc60a28350a65714e479552b38972170e2e18f0ea33f0ec40838475223f11ec2465105a2a23c3a748c2f106a13a3e3ab87110e9a123424583db0ab539fe8af8f0e9cfb116c2ec4e5f8b6e18aa728cac1159643ec5614c4d88ea4b1a619c2d1070d1b769958c0e8bfb03a4176412d89da102c012801502520e541d1813b1d16460412083f5081a13cc2138423256604b436e897b189a447c2fe8c5b17f6))))) (q (q (q (ReplayFast.packedGroup 6 0x241e4838713091125be178834e87f71cc41fd81730c1e4d1c083896f09e64acc9c783f518894ace62a8c4707ea4aca9a3c60f07ea2b8c9a384f30f122bb49c6c7231e1d311653492b314e51cc60b9812d081119a616f938c87f7422c9cd939502e613cc083860f0cd2183c8c083f5273a102c1d1878f0f121c443988249188a16c42cc85f7091612ac30e83fa988b15b462292b318a54e7e5368f0f14ed4e763078c59220a312a9cdc17308114e661788354a72b183c334860f02e60fd43c4872315be11d4269850f15a54e461b78352a6f71d0446c53638eda1e3c3a19197060e17e42a8511fa23e1d1298bc4b1262d4d86284862aa6970bcc31b534183f63f2a992c5410b7e4dea990d1a30ba505ce2768172a62312dc5f2530f85be0e0292fd25f0be1498e93185f09cb71ce4390871508e6142472d53018e324be618c84a489cb1394304491f8492166448f85b10b0617a2742c60f1d0946be29d85830aa2259439e8731049145f6307876d0e864d0282dc3b1091d29660e99340928b46541c342e185c20b3406349098956112a483c74322650f0622485b10bd105ce27783c102e6241c48b89091286251449dc6111c8d245629d81d30aa1241e1e08173120e29645d6808515920fd4601861112234be43b9490782e60f04483490d80960282483c3f5120e2434308876d0e9e09244888e47180e46946004911a6c60fd452a8a5d14ae479c30985830b6245f42bb490d944e2ab45628acd010a18348f387730b6216fc3838ac70836160c8d74907864e182c9a547858f0a1e3a0b9c4ef078205cc48a8911078213bc0b98915064e245430783f5120e1db43a79301146225cc12491a512d9241e307890d120e364a48ac921122a24ec48e4a4b8c06187a518c3b50c1e1dcc3c793210e0e1d0420e826d1e1905ce1e08173146225be083860f07ea292c4b7905a94f711cc2454a658c1e4c0a525c60f149629ec1da87730e2a12342398a64a0b74e545e74a318c1e0fd4518496f810a25ba4a9c76d0e9e09220b9c1730782183c1fa87730e0e0c9c82d9301010a254a985c5890c3d4c06307876d0e9e0fd41248e4717a646945e6505b8c1e1db43a783f520b624ec53f8249234a29e282dc76d0e9e4d8c1fa8a47149a479c12485b1149245f42b64e6d8c1e391e0e99098849315042df859882e705cc9b1824909c20d4c1aa83570c0a183c3378af91cda18f4579879b1f4215b26c9c53b1e552f26042841c977303a4172496f8ee61c1c4a9c3ad083924ee1da853b0c1e3caa376c7410a9d0926124866f8c1e19a69c8878e8493183c9b0417382e6092433484ef128919a612083f509de4c8c4a1424982e60f04120866f0c2219a4308913b04824d8c1fa82488cdf0fd41208173264919a652c8bad0cd2300a124d32317522954042930b0cde189c3b98c010b621af4383857b04ea10742c281cd1ce105ce1e0824126c60fd40b984ef12a624ec27786ed0492183c99186670cde4c2c29b85b10ada25b2124c93d12e60924489495389de05cc1e0895312772484488c911127625bc0e9905a92a70fd4193824109de391a0b9c3c126024c44987824126c6058c0948d931772254c083860f07ea05cc2749395076a1dcc38a8bc9091d4e56525938f83a64d9e179824292a709041fa8952a28f0bcc1834953820e183c99087730cce19bc38a85f70b62123424584e9075a14dc4a9856d228d2ee61fa93470c1e4d8c1fa866f0cce4c842d88537177215b457c4d9384820fd4193936682e729ec5e780850c4e1dcc6c986890e0e05cc20d84e90a4a31529b5c1d31e194d9e9ce93468ddb183c99084ef1239092629d83b50492074c37685528cd3074c0428668a68f183c5185301804a101a518ca3115ea2ae41da808526010f36025809c878313b427783c109c20d4c1aa82ff26ce4d1c1e6836ea6cf02e42038015013a4d9a9acc44d26b22b32226c32708994d661918b68a6972ab43b6874325e62b12365c6cb060d4cf699e8306a68f02ec16484070506005404e43cd85b20a0414184070096009c04e80bb01c60f342f893590ba51ba62df8aa486fb1a2437481a306aa0d3c0a2835704960df404182b105054cf62fd848ca677038c04e53178a9e4b7e8a48618a23f1c54247500581060a124edc5bf23cd265619689948d9b08fc05982868783090427683f5200a1b341e089db09d246949a58bad17f6438c60449db87821b3480289db142b0c9c60849db8c2209041fa93208f0b1d0488843c18d9a0f0480282d9048213b41fa8785234a4d2c96f8589142a276a871c45521c528561da8611223d276e19289da8f0b1b34802824109de0fd49a58785064e25f23c2c6cd09da0f0416c900507ea09049a58785076a184408386c905e61dcc1838707268d1e161938bd88d9b0f0480282d909da13bc3c28c0312de041c1938c6d234a13a43558c55142a1b3438a88c718592856179830703920c941438a15016616246c44785a00a184412084ed26c60fd43c286670cde4c2c29b85b1180215b499e47858782401416c824109da0fd499d91a50f0a4c5c5e6533b8782401412084ed26761e1630883f50f094cee1938bd2a62f09042df93170e9e1e7c99d50058782090427683f520094d1e20e81c901060a1a99dc62d263b0d5c1c052dfa52217aa802c2d9264a183c80293231572) (ReplayFast.packedGroup 6 0x13bc9d78bc0992f46945704bc18c1a2dfe922921494d313fc90a4a3d8972481a51dc6f90e8924265698af522620fdc27d8ab490bb488c7784859895a4e82318d40d23c618c214dc4ef09f60a6c28a8859121246d47d2885d1c8e184457a83f721f6325c0968af690bb217455a49099f4a46d456f885d8c22391a42ccb9116a22dec1fb8fa5275a102464b429b89f629a48da8b7f17820a6a268c7890e4618f43cd923d24ae3a44268429b8a0a4a7c14d8a37147e28f41fb8249226228ec392861d0e6a12ac81a429b8a0a18340b193ad0c7a189c3c48aa710ba2dcc42c87350f361af439181d3247a18ac8988909053610fc120827104ea033c20891c30a594a7e282860d16aa2d3429d8479242a4e748a78e9186ae05147484b7fa36a183427d84ef16fe4a7ca01860d0c7a1db43cd8743262614249d78c1b03a63c3427c8bdca8070c8c5584b7f8c1a2a7c5a78b7f1472074c3b687431e1a500aa09c3b11d094fce027929694d313ec27793f3178229a273ec5051c8d2f06282860d1c8d242692b8909247929a627784fb27e618345e08e7d14d12f0630682b928262f0422c86b0a827183473ec63d0ec216d473e53f38c1a4e04a0985d50c1a505c5b993f30c7a1cd42598528a83314143078798a82f183431e879b0a0a33c215dc2bb0bb54a7e94f8e46a827484ca0954158a0a142460e541399e22dfa6c9c60d1b254a7e282929ea8231e6ca07c60d0c794e062829380a6bb4d74a06c53b0b35502e25c83b12585502684e85dea40f116c903540789720ec423a8906a7c3055c9f0515f83f615722ccd15f0b3150162468e512265500e1d78e4903a613e451a54018972256a9ffc3b5276d4ff63069098a7f739442aa53f98c1e45dc786441788ae105a353c6a70e514fde19189c2a7eb0ab48df53f3973a11645aa53f182ae4f8a9f7c7690a514fb612083d0a7d71d8c2ed4ef385723bca1e0c7350f360f029f4c2b9056e27029f3c2b70bb54f6e282847505f212ec9ed87270f3a3acc317814506ae4b9a9edc71127b54f961bb9214a7b74f6c24553e385f24f868c3917aa78f45449e353df8e4613529eec4b90c9b19348c553db820a0c328d8d1b125850f0628483c0a7b30c944f853d7864a278a9eac32513a51da639c8768a7a70aec4c553d1875a3a1237fc3550dfe0d429e7c2b90bb54f36397875ea79718f43cd8630a7930eb48c5539b83724e6a9ccc24127314f1e23a84d49d6711d47594995865626529e2c2ff069d4f0e25f8b5ea7834f0457884b915994f0625f84bd15854efe191832513994ede2398e84a76b4edc25c84bf27694ef688c8fb90a4a44829ddd3a5069d4ede9dd84bd276d4eee5ef84b717fd4ee68b8857aa76f12bc61453b589662fa29d9c05d00c208f231ad2570a0218d29c5c5292716135a100c57d0aee08042e753b185f20496092830ca70b0fdc9c253af8a1214145675335a66a2aaa9b7c3f726dd4eb61fb8730a7570a7407082e8a753358409c4f8f80fa01fc1a945279f1e432c2938f929f1f148c2908f8ea74f3e44864852521a14e9617f830100514e763c4872324ae13645a683f716e54e6e14e825ea72b0c944e150fb87ee43ea9c7c5010c6a44c26a4c5410b7e3524316538d8a121e629c2c45522254e062848b6aa6e70c9c7cd47318f121c8c3b6874f0a0a18cc85b81450bee167c90a82410e614dbe23c850f1a5a134a9a7c50f0c554d1e1ae875aa66f11e49a753218b0e187a959c58722dd394e23a8e529d4f3f8c2508ea6a4bf0f2494e51af8f1216dc2848cb4a303128c38e8726a20b43ac88083dd1af13e962829336931b0d7491e456d83a607444c6412d8ada04b42044f9b86462e32787c04901c2026a73fc50f0a0a30a2730c3231705391e1ae9214942b12fc96f855093b709043334909828a1cc61ab8352825b13dc09646698a1e30822dcc605069d15b6275812c866704140b841738c162422096d39b066604b4564856d02e619a419289ea8adb0ccc0968a15159105ce1918b64825b05cc398812d066646942dc4173866604b40b98ac50c1a46041fa840b0746276c9c0856c93b70ccc5628ac70c1a0fd44ed49158b120b7c11c45b987ea18444a986111802391c52b412d825a0ccc0b9939b0b72184448a8327180e391c52e4915a70a4dca2dcd39b06664d4c56684f31f4a2b0a096ce7f066616e4730812d09e62d2c29d86110f0904b673081730b723c3c204861106661db40968743122a2972787c3310b7139fe19985b902e639fc1938b689cff18441fa833117ea2ffc3b9872b22622fa2730c33326de16e619985b8849309248f1896e92bf11cc4adc3b1120d247e23a8473183d0fee0bc8284866705cc0a5817306660fec1fa891f09f6102248fc60f12ce44144af43c18c560f042944919876a3a12485c4b91f350cce19983fb02e61cc40a5840909f6108c1fa895b0a76246448585e924be4c82485c53b0c1e162447791af0aa21cf49c6890a9233246c48c8e7f123d256e3078963220a256a6e0c4750c1e3702485c90b1c8e256a199c33309e64e6a0d3c395034d25be2df862a8cdf11d474243338c1e05cc1fa87310666422c9ce853b189a183c7238a6c8667183c1fa866f15f22b9c57883330a7611d4787850504821c9c39587a10c5e0d5c4b787528cdf19bc1fa8adf1cc22ba2622c32d1341)) (q (ReplayFast.packedGroup 6 0xa7412e543f817211a292dc0c524b50b9615082e4a5b700e496d543d8372098aa1dc197239106b601181aca8730e54014543785b20a1a005c43d00154d4e303830ca12b18449a9508d855e174a32dc4a10cb534ee69d908d07ba4252a1ac9ef09722842a19ca1108aa277aa11c35d284550c6a158782a85f420c7ef826920c54936886924d223950b62d685c704b9045608a8028a8570bec17e8028a85329dc25c8a5ca84f06740a054259a6e128466149ab86ba0d7c4d5542386be2c528cec509183d2f7e8ce8bdea8430d6c31792550685507e23485ec8dd31ba4553541d897212cc55f541b826e05f2a0cc11b06214f0e1ad932706853e0e7c18b6909722e327c1c4bd27852fae1ba83771f052f7e5ef850f17d54216284850513e13e167c2837506f63e4a7c2d08506ee3e12a0bc6150c112c7e1af8b06963b2c742878b1e8da71b4c3ce40f981ee03e4304541393de12bc4fe540389f613bc20253f186b64d429f1c4570d614efe22a93be932b19c44ca53bf875a12e4874533586ba45224cad3bf266919c6193899486c70d8c338409181220b5c14153e1896e2b5a988c4bd26214f7e25b8b5aa7b70e641e853d99dba331c1f08ed8a7af02ec05c836ea7ab2a140e98afea763074c0e889929baf180c310446588ca375a9d6c32b064e2a9a9d0ca59061524a623a8928a73f13d4092539d8c063fe29c4ca8903a62c128c4c3b125b13fa68c48fe8a6cb0c8c55f5349a7be1e2297dd2fb0bb54cc63a4871ea487143c23c92430c5548ce2399412a4270d7461fd21326a12426909928085370ebc82f415788ea11e45f44125987e049414d8c5912120be40ab4909987e04946108c3f024a242461d829b18b2182c9984909987e0a6c0928c5927e2055e1938ae8824b0a6c61f812518da055c9d8829b187e04946368c0309de311c9ed8157864e2bd2092c90905f2055c61f84ef024946de0dc91b6921330fc27781570f0604967d281251cda0c9c19689a10a862bdc678879b0e4a2422736c32715bd04960ab8c3f1cda055c61f8421024a30fc0ab8421187e055c9f0832b16c24f6c5bd4e6d85f21086193842082af30fc14d8e6d15f218440ab84ef18964eb4786c4f717a539b617c8f0c8beb1414989835d0f36485439285f509a930fe14d8c3f05f239b4919934915d948ce27c93650a7639b461f82f905e2183456184ef24662b729b5c2df2639488e18c862e991716d46454c3f9cda488c3068c2509de30fc998c50f2661488e9b5832724454dae9118e6d053613bc6218c2908f214ec30692c68323151c0c8533188f21dcc9a1872b06ae4cc426a5365864e055a911ce6d24464d940928aeca6cb488c2778e6d26ca2b743068ad108f2143c27b915515654d9609292238f0639b4561908b24454a7e25b8ad0a44739b414d8f0d15e1481e01381eea3c745fc2524f0d824a055a736ce6d097e3c328bec5fb09a93c36736844b8c1a112a759c4b50976293a74dc323148139b627c81569c9339241fb873d0e46135a52cc1df03ce00a249dc32b13811cc619589bc8b2b0fd426944d186de0abc155857a82af0a6c49d8c59180e31b4307815705e213bc62584750e6249e4a0c415792760a6c62c8c070c1e31b431e879b02ae312c39894190b2a1344618415782ae0d441ab923d186124ee14d8a5914ee46d457881d318c245f449d4a59a36a0a6c49d860d14b228cc543853b09de29b423a8e910e4e4e7c1fb84fb14992ece74d862e94b33acc49d91b514b20bc414d860d1e1a18f43cd84ef1cda2ecc6274f0d85361834581853b09de2b9c23a85050ea61c9c26983f709f62af2759c29b0c1a13bc7598a8714da14ec39884d114cd3ace277829b127646d452c82f11e1a313430684752711296614d860d12761e24391863d0f3613bc52c8c4f1d6605141a8835723c5296614d893b236a13bc30687890eda1d0c3919207028a3acc52c8ae6a40f0a6c27792069cc339845ac52078c1a18f43cd835106ae48f49be8c1ea3c748f461b51498a0a3acc920862e92770a6c52e91b512762b32849c5b519e2478c2cd493b927630427cdcf9b15e13fc61958327153d3c369b28b029cc30c8c55e4c4d9cc22b9a3abc757281929ce30c91491de128c67288f0c85370a6c5188a7309f22fda539c4ef0c1e28c414d8c55187611d45398ae905e641cc62992f5064a2822539ca31053630ec53993e31842051460dd24514bd2fc67f8875e94e728c414d8b85236a0c8c5744a31853628c453991b515da074c306876d0e86236462d832525ea28325e0cfaf091928c6277829b09f646d45e08bf114c22ed41fb8a3109f22f7a5f8c53b0c1a11e42879155258e2aca5e0c53b0c1a2b7460a82f309f2453c2398bea94bf11e428792430c5d29162878dcb09b50a6e14d8a45236a13bc52f8fa50c222dfa52fcfa509f20e0c56283570c1e4852522c29b178213bc27c8a450c1a18f438d879b14be2ece2828b25a48a18ba52fcc1b17e2142491e84ad08e64be2522c60d0a761e3c59284fb14be4eb439884d1148a074c8494a5f8c1a1db43a18c4d14be2f749b58bb2989b150c9ea93d7076a12b49db4b258c1a1db43a1863d0f361e3c29d8b25282e1cc42688c4d17cd2c9629d860d164a297c9ec81d325ea236460c4b258a1233c45928bf29d230bcc3a94b2585e62c925e0c29b236a) (q (ReplayFast.packedGroup 6 0x397672e82110436405a72ecfd7042a3f2a727c5051969392e2c486249c8b183c31e4d8b9c8a362a6c8cd911c96059c72e4e459c8a059c727531d943226a40e98992a5f707340e78af8a5bf0abc2e752d98b6a343a958c6f104b90afe264815c851709ac14582be9d2f061474b522581d211aa90dc0b908d5484600892109b5701dc03a8daa84d306c41348246a42300941dd518981ca0e1a462c31b1189428619483251541149e29393a6854b06fc1528204a13b0ab41054a5986560c9c54c4a4b8a0214aa1dfc053077e07ca4b4ca4b0615259ea15802902220c3232fc4730962197a4b2c3570ec242824b1c457075e24e62ec909d0a9d249e09083108eff180c18543f191221be43bf41f7926207dc493891b11f60fc41c348cd876212f43ddd2df0aa90fc61f8896303921eec09f82b104620b7c11189690efe25942bd88cd0b6a259c2a280f10b520e6c6a08a59022246ca466d0590bb61d7c89e83170c591dfe2db913f11b10fc62d8896303920fc44b292f512d6150c4b4877f0c5a0d5c466918925b225041d784f712710fc61f8854312d1249e0fb892711f525362a280f10d7216023bfc79b0f3a1e7c39f877f0c7e155430c83e50bb1249e498832712d6150c4b492f512ca07242db896307e30e1c46c82b1227d07de49888fb07e2150c4b4894d05620b4416581f712d6182c193891b061645ec17d892704ba0d7c31e87610f36176c3ad85b10b52259a4a6c38712610fc649888fb03ee25ac302830b07e124563a4879e8df30d5c46643f1864e246a0fbc96325ea259429c891512d20b7c2c485f103ee189411f84490ea212ac03286f9129a0f241f84915a5ea259429c85b7122a0ac42ed87630ebe1d3489e855d062e4d4248ad2f512ca24543cf931d26a124562db85390e861d242b1c63f0a9e4a741ec85d883ef4bd44b282df0b1224542f581f70b62158c1e4894c912322449a851f38d5608e28eec0dd086e4772464c53b0e861d3c4648550a39f16d41c183570eb61e7c31f92faa38f014ca1c505397360c8c57f425984b20944092504d82ea0572820d1c7041122860db82049037168c745456183f615823bdc70f0de9005e40d80171d6e030428d813f0a12228425585090ef5206e40d801690db1514227401790da22bc9ad83ab113a3adc00b800d098613bc0944ee988e23a1a436ceb70182146c09f935b10da0eac08284ab00ba3ba48208897092a228491f83e107b2356a820c8a10f4d2346468813e90370c9c40d501d827e21a41d5850910953bfe1fa85a690db142409f482b90da0c9c4154ed788e6128a436c13f10361424060851b105612d4450877a905704fc436882b1036234628483aa918b0c6480e486d827e231443688d10182146c44b88af28da018402f904120a63bfc76b831f0c5d4106462886d098d3b5e02f805d0f361c3c8f9486d87563adc30d889d00c6124c2769247256221b493d90ec913b04fc284850511393ade060805d25c93ab6031806100be3b5c75685591d95234628488ae918b030428d813f118a22bc284861111424852462c13f0756142428284eb1139230636f833e9143018402f888986320c5c75b4823820e123a09fc13f114115962d891ce893b22a42af413f893a234409f85648fc708ec16881f2827f04fc24e805f00ba1f7609c8121098d04fe24e88d100be017409f81050fba410444447dd80be017409f849d11a204842b2c327104512762b2849d114115962b2806300c2017c75887e31d7112762b283ab00c60184250849d2072130c444806300c2006c00688c1077a48422b2c31b243615943ee904d00c2017411e80c3018202dc02f8317118a11bc16f836f1da92316826806300ba006c006857f118a4ab290dd04d00c6017c775504d8aca1f7405b806300be017400d800d0b121f8c2378ee519920f9c1f58ed91dce231626183bc8fc715943ee8587118a0f244504565865a2344107806300c20c9441188a10aca180c30991ab118a1f8c44483c9244a413430d90388acb0cb446888a10aca083c03180610036003430f91c50b0622241de88c50fc6486c4605041a5923aee239865e919350340e4824105011596a02856523463aea2b2c8c9280a1594460806300c2017c02e801b001a0cb446883ab238a41041de88a111120ec49ec831b094240a2a02c8c901861742466c2b10701232646688c91d770cb446848c980c6018475d93550c26230430285450c42232445083251046130c1868889020a11cc1d894049d770eac031806100be23142db94731d7651c481f54738756018c02f805d0432334c6b5947189422282a37c44f04ae16e2a36d2c9112e12b4468400b89fe002aa2dc58528b51c0e2d187028c77033c31d531b8c224c6a963c611258d51ae02291b8a8d30b5c16380c6a8cf078c185546583c645eaa31c1a30a55498e93185e88ef71dec30c54618a0a18baa2fc0c50b9d517693a8d80a8b70b342e485ee81bf037c04f5451a8a22da25f5cbeb21060dec7c843c5a6e60f129d4d3a902f9516623a848ca33b39fc8ce8c42a8af0a1414382c904c9515622a94538a121e2aa28c4af16ed513e2e394430bd94f7e25e93dea89b12fc4cf544b8b8a16a2a22c90f2889512603e807f06a92cbe597825ca8730204a1c5447833e0d42a22c6b90af5098614e8260a8870a7415185a8a883) (ReplayFast.packedGroup 6 0x5820a7c0e3029d3e6e02e946a8e13183c3844e918c264dda6b1c05723e935663088e909a5b169c98685ac989b07b40f881b905052bd6305861115cd2bb67f88c4c89bb013c8dc4177833203d40bb84dc95af2b5c6ac83e307be0f6c6ab4ad795ae2bb41f483e51ac52bb686d83eb1aa52b5e69690dc959317fc3028f9a95730aac1054aa78a724c5a51dca3b225d2696284923e92434f84a9b8ab912422b241d695271d09248656b84f912424f844d28aed15ea54d4553553789f624849f089a515da2bd45538ad72a6b14244c6887b28c554ce1e4853903f6157a9afc2dd070d0d361a6935f27494f869f08ad6aa630ec48cd552f879214248cd552d8a1254ae1af921495eb2b5c1c18357134a2bb457a923caa5316dca8f53e1934a12cc5764af58f36503c57a4561879215828c7c60f1d0d39467288e8c960305249a44ae38c5a463c2ee49a5a7c2269458084f11592183c5718aa7070e0ac43584ae389e22b2430784e915c60d749a18ad6a7c3269458084f308ae2ae2581c53922bd26964d28b0327c247024d2c4c51349549e2398ad68f0b183429c87849ca339442a749a5934a2bd257dc1fb2079269656b89a509e62ae24d2c61d15f60f2429c91110e7a1cbc2af86250b1207ec4d24d2d9a5a43faa92d51d0d560d3a0b6c10702d94cb69968323064e2e8263ad52518ea16fc63b55258b6a16dc639520b80e60154905509f8a82427a89fc2b7227d548e29c8e5f253b245494e55218b5a169c15485d0aa3f2fc42ec49398b6e24e217ac2f5060d5476155820caa37065c1b74dd79bae0c2a9bad3750e79546629c8fceaa2f05948dd4a4f897212cc5274a9589720ec454a55158a6e3e842d4551387621baaa88c35b2479543e01085ac975f0ec41d78baeaa1b060c356550b85aa17aa8bec4b30a021e2a1a0c79b0dbe1c948be8340aa13355c2088d549db7408c76d526fa4de39c44eb4039805a00dc01c8d00aa0f00148b84e71875a39c2a82c051042d49be1d88e70881713b42058430879f110425083ce9e2f0354482837b24dd3c466d48f1704da3c42717c43d1c5d4cee88c90f107ce360219fc59b1e660cfa948d291211a0d3a7d5c0f502b93d4e024933a9c533eac7a981671c51540e024809c9f3700141eb43c5878a3e6a686ced3043208446865501804600440f7513f8b6e44fc7844c4784ae0a1259bcb37188d53fe501853b140153d609194f4a9fb171443654fb85b217c2a7cc5c7018d53de2608121028553d60f48674983330642848c3ca9e750546204d2d9ab20f9c6b244d787ee34b426b49398a7224e22d9c5b30bb153c66b08350a78f0914a3852018c061e0a826c40128091bf612b85ac8cfb10042d643f98c1e4f1a0a6c0f52099001e21b80d10822133c0a6867d24021bf432983f9000e0222a77c19702f90f1e06d83c689bb13740ae522d853a48b2a76c4f1076d53ae2f182a305d91a7e34f864aa9d3039c8ab54e78ace162aa72c46b09e611ba32dc4410cb5538e264851c8aeb0d44132456f8ade15d430454e1837209e412f54df8bca11baa6ec6f104c9536e05c846ea933035ca4c5157a2ae005403754d98ad60f5aa6bc05d01ca031a6bbc185051e1cea1c6c4a1071935666bb8d5907c243a26bbc3d907ba35daa6ac167006e1494052549d85aa5272a69c35d06be2c32587c35d161d4b36966820aa9a30d7c58552cda59a08faa67cb69126e041c5554295888201dc14a865aa99b009c1eb54cb85aa0b644ca4129809204a2a64c0510251531e1ca83bc9da73f2c10f8d229113222476954c586aa065c1a754c386be48fa0adc10102b553060b380a4a97f184486147958f2a4b0aa5ec3e107b23572a5dd0cd06323bf2a5cc4c50a293b8e4388455114a0ebc8764dc988e64f426c8c07b00fe3b8a2cccdc91b2109a67bd9449024a1814a5340dd81ba09a2269c3f70b32134a8f3c60d23cd46868d084d8a96f1a747c654b58c0618142bb54b380f601fc14154b1817e020403f84f50a860e1c1688f8d1dee04929c8c0bf017a01fc03e9390a95f11e426a54ad82d236f2974c60325d152ae31281370ecf1d9c30f501f89d2407aa54c137061935d66ba8cc0a94f020403f85ac9a4b34442cb8d248d3b01fc03e869ca6ff078ca0c5283850a0a1c9bf9282a94b09ec1508355032e031aa51c25725965286142949f81c20272a4ec1e3050152168bd91b3009e5212a4dd277027144ce1da9132a93314940c381aaa91f523c5665497a8923e32a4ac5810b15524e1918b76a9230cac54e548f876a2af2a46c32d133149be93782c2a3d312fc4f24a2b933e2ba40e78a2a839b15b453781cd141123be0b588ee885747a42a7414f8856053aa45c107157952261068236a6d34da457c52c9a59222ba9d1d3a3180d217642e875aa90f15142d4548584ae096c0f75483a13a4bbc2f5548185a60a1a464c2b1119151fea3d8580a8fb08140e0830aa8f70aac8df51778c1a45daa3cc2fb0615502610f822128121552a23c199288d51de02a805700b63322a3ac189030232ea0d4c5250351478e8f1862ea8e711cc91e8509095a478a06fc4e909ea0572020c04101bd466e9288473233551c61af82f7067d512e2da859a89cb13941aa540d8a8a512a8c8c5b7232150162e280f0a74f05ac0b28da8961f0d7c5875017855608127ebc2a904c9)))) (q (q (ReplayFast.packedGroup 6 0x214e01780c1002e212e8bd8847a3be0e0a420c21f04323f22418cd21104f08446854807a8da4b223f6c06100ba088476747eb805e018402e800d00321e5c9158d0c8fbb0f9c66447d1876214e47284367898a3ada189c4c11d6d0ae6264840481871c4c29c8f12805f0c4c195831305723adc25587d1018603043f5836710820d6440387dd07ba1fb402f805d003600bc09c47ed80c2017c4238ec88fd745ec8d991ad0392041444b88e107624fec24747e78c1e4c7a32fc8a70cbe223a3e8d1e505730c4c06180c10fa20dbc15c85830b120d744038329243a1f9a15cc0c301820dbc189835d100e1f4415c83290fba161c30983e10fda1fac2d8951e900f018c030805f10251fae031806100be16042a287eb0b6a41da15cc0c301820dbc189835d0fa2018c03085d10572239c75688c5079222aa15cc58d06260d743ee832300c2017c02e8831104e212c11b81e3100e0ae475f831b2011212e46b858d018602dc031801b001a08c4175822d124e04141de888f076242a41f186ea9063018441848478636406a418c5b7204e3ab2409c8c51d951f76030805f00ba345418d8cc48fa3030c06087d08627030c06083130fa30dbc41887dc86270c4c423919f10250c4e3e8858710ae0c4c43080c30182018c030805f06de174442585b70792231483c47d1908e204c19287d0908f0c4c43080c3016e018c030805f00ba211c3e882ed10a633fc1968869098a212c09f846f0756116ca128ecf842a347267fc84701860c4c05b82ed0fa2018c030805d0036003410c8221201a0f841ee9011201611bca7b83bc90a7211c429485b842a33fa429c85b062645a2423c05f00ba04e476788530392048442383b10aaa1d1438a918b10953b3e18980c3016e018402e823705d608b40828853124e3b3c42384af10953b3e4939513108d216e18980c3016e018402e87d105da1e5a418c06100be20ae18c83171d711f76030805f062b54fc8124313a03a185c06180c100c6017c02e831310ae467c409831510620d9c1af87dd1daa33147658ead0bc20f8476747dda03a0c4c42b8617233e204c18a80c101860d9c03180612a9e231218ad17b236646b40e48105108e214c25e83b10a72447c2a9431386264074031806100ba0cb43e885850afa08ec11e857b0a8a07242f2885310b615fc2558a7286274074030805d00360c4c42b884b065a12dc3e88585277208ec42985c5039229cc42d4313a03a185c189882b00be01743ee81408627212c1e4901d096e018c030805f062640e475884c1062a5552189d01d079212dc031805f06360c4c77384c12aab214c42385390762554e2398708a03b030c060806300c2017c434884b203a184c1b78857079255464628ecb062e3ac280ec8691ff24072aa7c3c91095553612d8354aa9718349955549875e430aaa3d15d0b51401e80382191a6152f617e9494a357048418891ab05fa0e1ca4ad16302724fd66428382a75f4ccc09c52b18c0a180c303857d27ea52d2863c121218e0c4293dc2272929444e2d385ad05524ac2863c38722c6050a833c2a726ed3ace7598d69a4f652f46b44eb39af643b41ee910294c34364863859720cd28ae7598a610962294a0e6c1cd145543c656283ad15690d169d7834515b9089621c8445087e444a102c045036e08941024823a1e244241ec91188e2f208c0838716aa8b4f7ca284db180e601e46d855438292297a1b6c0bd0d3a0db2aa0c32b144954f687f85d7212d53665bb850f170551d6306860f180d49c603b807300f237da32dc0750cb5455e8ab8b77065a26fa8abc32b065227f2811c47916b91206240847f00513bbe7778a1906522e52777c32d065627121e5c03507953b6e8118edb1b3e10547774e9d896212ec4f946d38da60c8274bc21f120922462ed82b1259607244484e95875e105a749d13918c630e42568c1299ab1aac11b4cb998ae14246174189997206040c48e9c997349c474a418fa8ea33540c18cb88317062c0c48183031e3c1a0c5ce930302062c74f4e939d2e3a4a1a4c257050508b60f18310840f08b4a6c856b004e455c05d820682b7065c1a4815a97572eac1d88bcca1cf179c07494e4a0db43d4836859721cd3ed6a9e95411f69015e02b80591d71550629093bc840b01bc05d8204aa7f0c6c76a553d8a464ef2087c10f02f954ee8d983688077011401d55399e020c6c82a553783360e0c92d43cb81da05a41e5550baa1605f2a9ac17d09de50eaa93c4ed0201542e2778160a9bf03a423754dd949e294a6fac07700e637d299fc513267d51ae1da911f1f9d15e630186050af148e63998528a41f10040785205896611e428092028c7718ec902920e886703442195235829211d47a7d23524712496029924a83cb0d7c49241dd83ba0794014477981963d3a219c41108661de2045c0cd01154f86314878a9c8b0d6491c452f9c8a1cd430783ad08aa12e4375852f02d6107a9d5c60f0c222a6a730ca591cc14cbe631932f12fd1c5e38b8306a6ef180c30394dca66703f46424fd78c0a180c30386f126663f5c2bc41018202057a251c47909454c5e1af923ca61b0d7c317527d88b6430a251c50f0945396e2578e5aa3eb1624a85428b819e0a2a8dcc0e929bd46de13d93aaa25f09f48db426989ea09a286dc07b24f93fc616c82809b5701cc6d54161832a) (ReplayFast.packedGroup 6 0xe1c1c18c8502e605049468235045e45ec18591df28be15e2087cebf021e13c4589c8612381043e08791392381043e30b860b235a1e3c8e08e3909d60cac9498b9d16262dd423c810e94eb29d462f93c716710db605f836c9d7f3afc8d591c1239e4c4275fd1c11d7613c44304ebb865644b275bc2f9042e54140f386749d5b0cac51a4e9da0462d6a017c7c3005d3a1e27d8e869d1f16d49b04e87a7524d7c04f402f8faa008c0174b27981e296c9e38b2685df09fc177405d80ba46ca73dc3831ceb4b940cd81409ca3079c7334e41a4a2255271ccc57096a30ba6c5c14301e605026a4c2f91a9119a67d28668801b05640064d498a2209e4a62488b85f2222c8d94d2da59a08f267fcd8b274e52b47814c199642300c52a92a116c119ee60c85050cf529e653c8b3d278e3192332c3270cc910568bd82f90829048e0ad81970eba0c3200cc12303ce077c00c4cab81b61182091c30b0622048c3e145ef8bde47442bd40198f8600641864a35995628d25f0c2f922f62f84a8d918699572c1c9e38b6497c30be48bd8399069d2f361b283d0968352740f182d523e52c0601287d4917722ec14041178f86045c18648c191821e6a268c3d1230e065c26849b5818a0d949ed48ff941a26d447f83411405259e140828309ea0f324a9c4b7097a2f824a0c941261d25161d68bd09283150c1b448eba0de2d023bac3650ee9239e169806d047d238606288d781720ba2236c0bb08d9234674e91e8919338e47ae81671f6d23169c189408b77065c2dd48bb879a0a0a2cdcbcd148e2f3c2df85411a92166c1228b1a915f0ed437548ab87ee254a006c00d09cd229e1bb852a914b009c00a81ee913b30ac62988c7180119a63348c3a912f04f40a0804322b1225605c851a90a717142f4468d834623da093c68d0f35045e093811682bf0a044298282812b004404a953481eb03d40af4117822e00a2447c4790a1e2c02445c5b90615220e19393c08927100c37e415585f253d4331815509250d061af94610a0a05241a0466d8b8a19b243fc2d505011b7e3cd86df246d21c61958f8290d316d408a486186564f7a42bc5cb018d214e02581f08de31bc4131484b8c1a3caa20ac481230d104e16e82cb018d103e16282d3018d005e00b8413081e1054655448182ba3eaca808674801b003424044dd801a13720eec00d03b920360068d2c869b00341a642e1801a0b82403c00d2a1d064600681908fe70034a7c46c5801a1b123f6c00d238d1f8e00694a48fbb00349dd47db801a51a23ebc00d28611f5600689668f970034a1c4363801a0d8a3e1c00d2855119600684648eeb00344a2466f801a4e92288c00d0a21197e00691948b7300343ba40c7801a031a014c00d0051159673a8e7b09423902249c021089d0eae29b926c86cf18fc97e413f8442345a087c53b021d04ee1ab833a822b18fc46485da821f0bdc3a940c189564b0a05bc2570b721bf2030d44301c20baa02fc1c9020a19d2010c00d00410176088802f801a4e8200dc155021d006600681230229005ea848ca6801b00341b3805e801b00340178853070d003602f8367002e017c1b383ab027e0304261813b003602dc2b2800d113a491c27684931dc50036441805f005e018402e800d0032494c2c488a503de1f6c1d882d9241915962ea805f005e496480a82df276502de09f80b7115611bc22d91f70636494c3ee431387ba40b200dc05f018204ec261888306ce04fc05b8061003600348d183bd114a160ca7287dd076222ac18d845b205904ee02f836711a2017a060c05f06ce0eac09f8509005e017c8b288a7218e220c8a5810506ce0eac44e80c1114a14e4a3584ed10e103062558eb680c700c4a86405f80be470401780630956201c863801680c7018c3e1802f018204ec118884b1d6e4d6c27a92a4827719bc02f935b020a3adc25583130fb63aec3eb405f80ba017c32f8139020a225c09d8e8f1d6e12ac2b2465f82763adc260801682773adc25587c30cde1fcc03182310622249c082813b112d15967438473115d04ee3f388ae80c7018c3e1802f0cde1fcc168806100ba08ec006801911c207cc75b84ab00be017409c81050242544c44b40639d6e00bc1c184ab0f961f0c060805f00ba0d5c8ef8139235a0414263806300c204ec2b2857a8277197c01787c30cde186409d877d0e1e225416f84f30fae1f6c9e487d48f971f0c017806100ba003400c87e30cde0c9c3e547eb820e416a3eec06300be017495693d90fba3b923e1c387005d19be0178387041e1fb433785e70fd519be337813f065a018c030880d08aa21fc27b87c3043249a23e1c66f027e0cb4406845510fe13ec3e184ed24d600bc3f682d92582018402e885719b232940b38ce890af19bc09f832d101a115443f84f7112e12e402e821110ae131c6844857805e1fb416c820f001a00640f7480d805e1fb416c820f00c201740068019101a347410881ef1a0d20361078061001a006410f821903de3f123f6c66f027e0cb410780b700c211bc475845b0fda08642c8904e8fdb0cb4475866f027e116c10780b708de01742c88d7a8cdf0cb433788eb016e13c427994e5112e21fc30784570fda1ac2337c32d09ea1f0c01780b7001a13a4278888b09e622ec44b887f013a19bc266880c8cdf0eb4307805d010a430c33783eb194d)) (q (ReplayFast.packedGroup 6 0xc2c30380890c060e0c1a3811d20ce18148bd947f2496209c46b4ce5843e08647e68fbb0b2e3f0a420c031043e3652413c30b0c061814303947f0d7251ec0ad8dd709560dcc1818267205a46a42738ce5204e407442088271a4933966b58d251ada357c672821125b135ae2da8d6b0062087c19b86d70db61a643248213120a3dda6b5cfef07ce3fea669c383070e350c08e811119a602246b580b505ae064494b81ef004e35c47484d7d9a2e0f6468c4d6ba5be0e1c0448d430222334c18482a105d207a48e982a10c26541c9aa8191017a1a741b84d43a75e0c32693d2a31a86165c6934ce5a03a116c50483b113c9334e044858c996732cc6698ce51afa35ac6c280d10cb534ae6958e2f84320c4e18983e707c240a2189c313206d37866f383e71bc132a66538cad07b232a26eccca51a3a03446ec4e29a00240648074e159a6a0f6469b4dd9997e336468c865b1a4134966928d1a9b8708f4a8e83809b7b419c8164d299a5209b46804089a0ce0222069c0d30355365619b86db0c9224143bc8d95063636f26afcd291abe165c6aa4d7399be4f62695c3370db61924034877901ae38841ee8e1499bf0f9c1ee8ee492ab0cdc36d8649120a1de44aa4cdb831e443c14586fb819a06aa362c6490db60cda12fc05100a60c42044c25f25ea083c1b983031ca24d7c19b86d70daa1b6436d864f23f21a3c32480890c4a187c61994b70b9a180430185ff013600bc185830d026e0e0c1c382a1230a1beca6d83d50d8a0e9237dc45f19c21ae4957445f8ef238d41f38e1a81134bd422f8089205a1b0e1ea8ad688bf08cc0d2cdd7026e0c42044d35f1ca24bd410783731866026c361838704620b2c115830b22f60c44303860505f64ddca5b813307061f540ad90090d724b7c063817f08be0a2c8878089019a06ac0d2845502ce337a361d35f08dd117e3bc8955120a3a5c0fec0331ba50226145910f00720334045808902ce3c446728cdb03fa335a145cc9d0636329212fd2f507a60edc1078373060639449af8ecb066e026c1de86d70db21b6c01383950df61a3c361864904be117c2558dd7046208cc2e68381230a10a414583e307d61de4710428b9ada0f7c6548d37051634aa6b6cd7d1ada165c697425f9d964bd410786250c3e1734301830d026e0e0c1c382a104be10a467087791a6341c41f08e3499c335cc69885971b0d117e22f8caf846a0e1a22fc3b709da10a422f90fd1bad117e72883bd072a0e2401383b71d964d7c04d92f507a6083c30d83971d6e549c87e831102660e0c1c3951d0562117c3bc89551d2e37641f08dd492ab371c1f08dc288bf0edc2068373031e443c22f8955204e14546708167195d117e22f81ab034a116c4af8e291c5e337a22fc45f019a32b2887ccbb063633a24afc45b12bd43f6118838690f349d443c5071a21e43f42cb9070a23f30c42878c4aa23316d4a8f510da246428c2eb9118a04f505481350f38c0a0e92863c9df07ee281a840c72f0e192956590824514a941e61d8911f228941de1228a5ca0cf0e1c2628dd722c639ea82dc45517b5414e08291b2a05b537c1c35027984e143ca7950238b0251fc8e8908092bf4fbc2ef495592e225544af8946a03b27b450b895f13f530268d5918f182127ae4f581fb181140562578c3698e312ac6eb8eb51cf5309663884b9095e3092638d33917f530d697a84c507060e1c1ab82b104620c2c1788c5f186a31c46358c0f085714e430683b108e610aa62fc75f184a2fec62d87d118a930b662f8c350f4e303a5f2c3b127f63a323afc45b0bbe1d843af913d247a2f9487c8c2ca023119c1ea8423074940261ea83a49f933154781c60f0eda1d0c1d8854f0bee3a1246bc3870706477c15088d6967b30aca888b3c93930dd42ed44b19e060274a2b44838656120c5c889c909ee2d948e084b116e52d561af93509393120c5aa89c91f5a2e227dbc07f00f602d405f82ed05052e5e39f870f154f153c2fb848c93932dcc7db84f116ca0ed45538b97065a043c4e44fb789064eb25d1c5410b7e457a4ddc32d1375120e1958482896b2e9c25a8ba29ebb49dc01e82869e5711e45154e9d845a51940f182d528ce13cc08e82871e060272241cfb71d3a3cac7db84829d3b1df49ef8618890713cc387873f09063d72494c9291d393ede2788f2a9f4b0d54a628faa8907120c8a28f829ebb3d745b04f8396c22dbc9e48b509ebb4bcc5a54f2ba25a470278bc7c306153c4e22a8aba97532ea422c8bf69e0702ec16d937705013196635928b18c93b9e607928b18112eb660492f7175916ce22d85b29dc70a7c1064ed581fa0c3202ec2f900b9055634e81548353036c0d44e9780623a5a6d8c0751b613b3e3059474868f0d1c833405580aa476a3f1c07b0fc539c61108f169aef103473843c781b235da0c6c187078d001e0c68006945718449a541a9830e06a249fc66520a51f7651594288a7b3e3c3ee43a9875214f42a748c5918a12ec25a893e9d97519ca3281e305a20a04833837e821f043c619810f03c63afe4938b128127024ca404ebb874a18042be4ead875e2eb271cd0f3221a0f746c14b17a17e35441ee90b2821f043c58b94b7261e1dd44a04b17962e46b45894b17962e13c48e084bd0c161e249138eac962f3aec8e0422f87620ebc58b410f821e52dc728802f004a) (q (ReplayFast.packedGroup 6 0x1a3c37d910e814f02241b983030c2e419c2c1810f061645ec1888dd70c0e180c17e82fb1f1a041408e84ab070604cc8208029099a0e1c1a3815b05c6178c2f3809b07aa06941b98109074e0edc27680a713d6123c3868719035e084410c831b197906be4fc8a0d1436280c23985012379029e1b991a911fe029c10f8cd2821308044f588271952042467283b1042234a44c841a587aa041430b81af072a1bbc42081a48ddf210469241af840221040d78ce520f208444f489e1063648ba087c10f070d1b0678e8f1b07ba3362087c08905b25404a4a808905b2043c6388583009e07bc1de802707ae160c73b85e715ae080430d89eb0c1e0b6402781ef004e007c08295011dd2137222fc2150432349a205cd25044238a2203c4071a3a0f7c68c440787c60fac81b410f8112043c26686d486270c4c10a82191a790c4e68f82212025042e0858d1e842f085c18d83171da1085e63d9020821f0e1c08782172a02525210bc0890b06043c10b8617009e04cc0f783bd0a920e1c01385e30bce49241b983d70606102c2038201034a34ac016803308bd069618d8d74821f1334044c10f0112069426f83870706458c072830b06224a349998043026e01bc11a9538858f3ad46af41fd98220eb45ec410f821e419c1c18d43020a022426f86c0821f02240878ecf184a47043b98c371822396c630410f83fa043c044861f2346180c185830d03be04141c182c71b85080618986ee83fb043c3ac875f20ce0e1c10081fc8ebf043c3ac80890ebe375c612820118da30dc9198c108ebf022461a84c68eb343f408746c1a38230dc60884731811137e98890151821043e0878e7a882b25f46088b47246a313a087c10f06221054087830b05f6180c25580890c3e0e1c8a08d0d2382288a20ac591070e0ac41c183570112131408284ab185a1d7c7e48bfa877b481c1de410f82e60724044810f186e30445f28c6c821f043c04484c52346187c301830d020a0e0c1c382c786ae0ac462f8c2c821f043c2c8858d0c26235c8d982f9136a461c027841503de137c8b9410f8b1a1644087861303d246cc34e82f902220e0c44581910c120e1c1b2847f0d821d62087c5910b1a085c0f4810f058e35b41c34d81899e4a126b6d4bd06190b1e1848d02821f184c087830d0c0a160496f8381058e173a10bd1d123a60e02087c11107060e1c150837125be408c05e8190821740bc1ee90388113022410b8d6d1d6a0c2c18882fb023a4624037810f02160dfca8e823882173ad4188811d22f6462403781370262185c11482cb2a724ed41c1810b06e1085e044821706160bec6b68d81021e08fc11d82cb0419360604482171ada0c4408e830b05f60dcc1c391411b0234341db949f24de0e0c7d18e1b1aba056c2488f4c9b030c2c17d8617228213cc6bed3b5098e415473a831721a535b61008088814f029c67d4d0f8a6a13a494a46d59cea1b541bf445f9be6384c2cb8e1c842f022410081c90c16117c08781df042e05046e18d0f2132254a687cd811f72083c1b992491c7612446b08f5e842f117c0f38089021e185c1c18d430612343c30a82169a1f185c263810f04021854a838cdb8a663aca362d06d07ba41c222fce7b01120e0c6a183090c2e131c2798533070e0e0c15094e104021b1473b83b70b9a3acc35c845e8d8b0edc1c391d11d661ae4a83857108bf1b14937906c8403185c2c5810f0b21022622f831122f6080409b918901120e1c1c191df0217067c085408988be0c4408e8201231201bc09b81310112336c9da8387045254e2100c37308be02248bd8311023a0c2c17d8cdb0606343c107823f04760cdc16582dd05a244ec36c86db041a026c34786491ada083c302860306e6147c1c191df25be08040bf86b91afa3382687c311020a0c2c17d8e7b09560e1c8a08d0d1a1d35f63bc80d31b9915f6a83857c88bf3ad422f8d7d1cf6336c2798533076e25526bec0891d6a35b26b5c2792735117e22f83869a1f27bc83c8a1888bf336c044924923a235b41c18e7b0542350ca70830909e60edc1b983030a66343c75986b90ae2117c6704d0faa0e3aca66dc3871ad6022468781fd85a2394416e809b045608d42c5820f06e60c0c19b86db0c921b64347830b0c0a180c8bd8d6d0a3e0e0c091933325be336c2c08d950ef2492c0fe4d6d898e39ea6b5d0fd1a1d357e18880431a6346240374d0f81121642681c5692a0d1b560a0953725c91b166878ce081130dcc04481a50daa187c301830b061a013c8d192eb0b9a419c1c1838724920a8468186c512aa531ca708ce092ab0f5475946c5809e17341818955230a1b12688d03d07c2413a4aac30304f21b1622f83d3077a0e546988d0f005a255222fceb30d72343c362845e9a1f086480390590b2e411a681c46729b6477c3ac84ed1f55069675a81a48dab022436a858c99fb088410f82191f79076e9128386835f210408483951a4a33f40d78211066e1b5c34c81db006e0a2a67ecd051a1e165c67e410999521bbc01c8ce5035e08440ed8109066d33966818d0707b23402420c827072a33944aa802d0062365c18d8dd0904f38bc4aa802d03fb00c40fe46ef9afa347236ac38325be209a053cdd919b2344465280a719d10f3e4208cd304320cdc4aa86d5005a1bbc6cb8dd5079e376a669cfc107c23f12413ccd30622) (ReplayFast.packedGroup 6 0x23668c83db1a2d005e003801722f625041c380071ca2005ca5b830b05f60bf4302917b00060b7416882cb288203fc04d823b12d2083473d84c709e60e0c046921b1d661ae42b980f0813739ec00180071ca2005c18582fd05f645ec16880f905ba026c30286030c0e0c4409984c70706056c08440f9802e03e46eb410985a251046d584f30a3e08ac1b980ff23be05fc90d819f22261ae4a3b8201068e32a467781f9019a06ac18d868b19823334148818c81f3005c1888133000e08ac1688e5105ba026c18594b70f86083c00183031b7a4bd4833838302b60f5496780f881ff1f2c2d640f98c2e0dcc47883b7235208044138337195233bc0fc81090a4a031e18d8ccc802f001c2a18017070d023615580c6802f39ec003808d04460b7400b8e510006131c279838300ce0edc0888309296e03e4235895481f300842be860108d63acc35c80090b5e0d8c6a0408d8006419c0038e51002e52dc01780f90c3e17fc97a808d12a903e623391b911e10236a639520802f43f4003c2c7000d002e8948bdb18264efc6314007800e000c1b9808d00ce0474005830b22f625a400b86d5070e0e0c30386030c0a0bec7c68123098e0b8c8a091130faa13cc04d8d0d072a063a005c007011a019c088811d000613341c38383001617942e283d5035e03e407f41af80fe1dd46a040ff8b5a15340f740f9a98e3aca077cd830432415a065c5e90312169a046c003011a001a05ec40309f90236046830b22f6181417d8387099a178ca2085a8811b0e1c03384cd0bc6013c088800b8a920a52003c00b06e60c2c188917b05f60474003808d070e45046868d7d09e60e0c1db949f24de048c0a5408d8b22001e005830b0c06187c2c6800b0616180c30f86050006001c35c85670b4d001e2ab800b0622375c1c1838705420c2c17d901722f6048c83386030c3e185c08e82fd0c0a181c001858121ce46a41b888d7017a05fc1338029071202a42d684e7236e13f4206830b05f60c441c1901702660dcc181800681171a7c1094007879e001c19b86d70c9e443c145808b019a00dc046816719ad001e41880cb0422341465e8cd719ce328c0038d06819733ec6748ca519b2535468e40a990360ffca50400b81961a7400191b3009e0444010800b0d720be4a4285af035e0f52003c0ef02ce001a005c0cb0d3a000c8d9804f0222008400582f9290a2f341aa8fab0cfa0edc0ed8eb2811317442d4400b81960be4001859306e60c0c2c8858d0c2e155c2a2861323665214304804f01f254141e88bcd06aa03fc054815d23a613b483380890992139423f80a108ce45c4938820104c232a467781f90552002c93741f99ab64b146b3400ba8ee061c00581f9063606942928ccc85534f646a9838d1aa909861008d2b005a00cc18d8d9c844b0aa412e40cb870e089406580030286362c36a8d41009e0b5c130843da2ba0a52130c04f052a0c24044800929ca15fa112c0cb044a131c00184f3076e09841db84c70a66255214ac5a90b560204010426180ce0e1c6a088d70612521c044853300123aca112c0030c3e468c2ff83871a82551a065c38722d216446a080030c36019c2c683090a8a182446b80898a8a04342dc83a10b59005ea7d92d7286d000e04480cb002e02240338003023a0c2c30182fb0c3e0dcc2668543070e0e0c36a82e32282056c263809b1a1a13cc1db818fa4de052e7d18f4d1c3612446ae40038112019c2a1800280cf350c1c140038112133436a80890006005c266853300ce013c0a540678112005c26693f30612013c0c78067035f45c42b8800480cf02242668003002e013c2998066831f15ec0f7802722e1000e0998003098d06262118468800702241c382cf05c60e0c0018197021d052e1ea8066821f01f406340d19a460c6c668400381120e1c00b91a31cee185c1679249070613348c28309009e461c96883d50006019e1de8eb280070e0c84691a906e60c0ca1f84ed084610a403380d119c2000c71c8d8119c5034610c86c511fd019e360806719c234846c08d1a80cf019c19b86db0c921de46f64067a00e019c71c8eb920b20a5481e40178112005c065ceb50622010c2a18d30802f02242a18016814f10a41db4017870e032c18582fd27ea0504065831106160bf404493f5023a0b8c16c809b22f6098417d91410bce178c7c687d5020a181430380a70baa0dcc26384e909e603440a583b7074a0f0c00b40cb81960e1a069cd0307a9032e6b68111014e4fd406580d18706050436c84c68197029c04485e30bce474416c804f077a06bc35c92490786041416783990baa0dcc00bd2710282131c28f853109d2032c02c80d3031e043c00b8189194233e4679822501a211820c4c10f031e0164938831b19963334667843d1955034e218821906363b6c4ef89cf094e2742065c4310312032c6928ce9194a336400b928e819710c46f086fb0196034c347869524521c2c3bc86ef065a059c4be8949127a25841d683f720551bee7b583e71ee11bbe78f8f211cd645b20d7c08905b2013c1de83090222474492485e70bc6029c56b84c7070604cc0d786d9832e037a0d7c2010a3e51dc16c82cf07320dcc8c38dab1f1a0d1c0c78ca9021e33bc0d2865f033e13a40d78cb2868f080418d8d72835f052c11241a5819a47b2087c291053234ca084c18f0db2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xedc1b48359203e1f54205943f07aa0e940c482e123de17aa205c3d503190d6646c8847265215fa080c4ab017a08fca1e81c9000e000c1b48467081604042e68359079e1244208878f0f121c4489e8f8326a22cf2208c60f17523242205d4d306b31c2c29d91791e063ab211fc117000e0edc05e800306d20c44185811d0c0e0bc430180a10de24c2c233823f256617341178359079e124422d8fdd21923824830826d149d0d66233860d06b2102c208878f0c4e1db4a6e87410dca18fc5d68b2708ee16cc591441186b212e4205c60d0c4e1b943b987070f1e1d0453a840b0b26380c93290ad1b2610445ea43599fbe382c831843d215d08fe08b830b0c064c2c23380030622001c1db8369026e0404117818d0c0a181c35c900907ad089611f8ee30475040697a8116817b045c00380bd0202077c0f3822501364c2c2ff86ee82030c44185811d0c0e180c3028100817b045c05e8e4b25660d642be81df03ce1f5403f801d017e193a1acc117017a4acc1ac8007076e152c1ea87c7104e072408b8e4b08ce4acc00383b700060da428a887915ae08cc86b90b31f6a117a3e3c117017a375a2c9ce95081649945e340bd86b2045c00383b7000602f42be81df03ce1f5483a917126161f1a05ec11706b2001c1db8003017a164c97a83d50f8d209e201847f07491f1e2338369031a04d41198205104e204a2c9c00306d20d6400a8117000e02f42a584ab06220c2c08286070c06222c28a87c725ea164c3078bdf1929164e3c787890e2244f444e93510b251f1e97a88470c1a1e2489e878f0e82153c5d793510afe51ac5d5457d86220c2c088811d0c0a0beca538028817b152c01380bd0ddd0e360e4800329a64bd43af4359822e000c00392f5045d0b2e6088bd927fe30da0fecb4318da0bdc1ac4117915e07240018007071a508c2be811709da3b3c1654117915e077c2be8263071a000ca11800706d20edc08b93b5215e07f4831457d871a15f445781e703be21c404d86ef0a961f5427688d510861f1c1a088be90e30e34003857d115e079c0ef81c910e2079c0ef86ef294e02f4017457d800622bc0038ecf03be07241b4838d284623442be826311ae13b4165c2cb27fa0e2246bc3b708ce44a4856906103fb07f4475890d14a92346001838d284622bc0038369044a0edc23381170016432485688eb274521c629b854b0e1623943ea438d8006001c438422583ce077c04d82250c0a17fc2a5830d2a0a0e343ea42258b5a08942d348af822e0c2c17d86050c060bc43038311023a0414001800706d2234476788af284623fc131817311ae13b416583592a26189c3ee84b90dca4f1c59d48d7876e02844868fd91c0642bc46b905c921b0eb41d88bd291ff000ca118ecf023a04441b486ef0202222c3e5838911d64ed485748eb875e0ec45d848d1822e0c2c17d86050c060bc43038311023a001c457800328460da476788d10afa098c0b9878f0e8223ac27682cb228a0e22475c467014244a47ee90c91c12418446bc26d0fb923460018ecf28460da4080888b076e119c0508389001618f47ee90c91c1242b43b087dd04de177c5d748af800621c643891c0911f41bc636488ba2260204201802e86b32d0c23b8a7e82e70d6452e4117800e131a080c09b2225001e00183690242249c1868603000e4714a1184f709d62434080919d0a2a32547a28e731c1a05a44ab934312c1001e090892703be000c2418173061a18143018607000e045c88948798c1a485438585390cf5211e30685f70a7218f48c7879b0afd210610292e8906300842e29416904f52ec3e1c3d92165165e86290630b2e43521accc1108ee2ca2117d4d3161e45dc29c854f25ee0ec4117835916951dd68648d4d07c242ea21ec26d08791d7e58787598a721c2e30692208df71614a0694050b8a5112377d42d0b4d1b6e06280b905d51b660ae86fe8daf353436ac3dd21751b166308509186d1b067498c1318de22bc5ed469f85f20d446b081408d2b0974044468f982625fc628923516911a2e3758be912922fd44478b288c9f174414a45e387fe16b22c9cc051ec631222bfcbf928c22fba2beca8918ee2d248378c128a63010c18844e596362f3c8378a46894f0f4c2bf4491966631547f28a6e879f0f3c53e4461928a301222fcbf7075a2f1221ec3af0762290a20acc03075a2f3a205c3af07622e9a1e7cc0511d631aa1dec847070d0e3603d8081016a5394218438992e6312c7c08b42868f2344a1a433788be102a165cd8d08290b1e11f856b046d0aa61db8eb2852303b48f5428b810a09da130d0c71445014e02983bc84bf15fc96981da845321e4a2e418d842606341ee83e72171084e8568d4507c242a20f7c3e707c242220edd33b03b60fa41f28d7a83b735741f590ec80cf115c4ea40038006019c75a83108007046c00141af87624f720c7c4f909f60eda033c0030236019a0c6cd4707b2352a001d1ab0005045e12f8081072a045a091c31b02134f6466f92ab199103e605a80bf05d1005e10082151c5e34dc69d83d91a69001e9a984988007000c003801701f20c2c8bd831105fa0bec02185430212048c1c394410879048e00b800701f20c2c09186b9070e056e11a822925d1048e08480f906161814001860322f6181c88941099866001a07cceb5002d026e04083ff005d) (ReplayFast.packedGroup 6 0xedc1b481370815045e2628dd6817b13f420190088153534c11f8b0f014b18341d8932a807f16d46094037817a13cc05e800728ce0bec0f1803705aa3a74a4e86cd050e094c2c280b3291100de003822d020a078c493800306d20edc08b803f0906077c01b858b18ea173487a4037a8ce0bec11681e31ca20c0c2ab820d1fb2099c10782c5293e0994701905d006e06c40eb86970d3247e432292190ef2406c9468d44807f000c00381e3124e08b40828117076e02f428f946705f60da47288d91005e13a407a803f041a03d40528105022e0edc302860706d20b4c05480f10736056c235818c81530b4c15881e7020a045c1db8ecf0b6202a41d2846b29ce323c11d81370a6a13fc0fe403f84ce162c47382251fc23d1c8599503026200fc7078f9503165302052c105022e0edc1b480a5041b0a1c0598f53058e0632052c6050c06181c05280f10736160411594b4814b527c16981e7020a045c1db851f04ce0da40548857074a05fca738c8f047604dc43090af1c163f7c7548f91007e02920f3d4a1050102f6003822d020a078c493800306d202f427680f503ce0b84165949d03c60b547288d91005e024ca3382fb045a000c1b4809b11e2094ca0287f3041a08dc098851503410b86001811683cf001c05e800309da078c493822d020a0da408b81e70597120c11cc4c7276a14548ce90d083cf000c00381e3124e08b472880bd28ce364401780930c0a181c04d85e311e211bc0f3924b085e0a1c8ae8105022e0da40ad93b5098e1dd20fec63d25e21a3a0f3c3a50862539c647827b0471045ea699423047e079c1d88659091d02f600381e3124e519c17d800306d2394405e84830962508c1db8467022e077e475890d180d045e8569129265e3e2205ec00703c602f416a949d0d9a0a1c2c280b319a902f672880071b2200bc0f1892728ce181400184fd080616b42d3822d0c0e0edc1d294e7191e362409b93b506d2434c8e09422800f001c05e8117031313147254117800e13cc00381170006001c0c48e51014213c4767878f0e8208bc1db8369162623ac9328e0317ae2a1404289788313000c00384f11d9e02f437d81df0b0a0edc0c441df8906508c0fe41898006120ca11800709e20da447590b282e71e3c9a682ca817b001c279800709e2000c1b480bd29a606240b984c51bae189431081df04660edc1708c9318f20fa464642e189d20edc001878f05c21c447c142e18f1244f43b6874f0c4e1b94301800329a60dac1708b3718ca29e4455859a85c317fc26283d50d2a02ec2358ad68313001c0b984c5256505ce05e8007022f13c42748ecf02e6045c8e0838882e72c844a18f8117d9045e25784bd186102f600384f1000602f408b81730312375c0e4860d0f1e4ff48bc874107622eb20c4c4830c1a31d4a11836a82e7045c05e8e51000e13c41db81731bae18840e486010bfe41d41ea802f074a0fd4306877322f21c2c3838baf0a723a545d54173800e13c41db811700060da42c58173039204040f390b30e160d641d8853916c505ce00181170b16001c27883b7017a0da4188830b05f608940c4806d026208bc23590b307ca52ea08bc0bd000e13c4001811725661834241878f0e221d04a1188eb1f621834188830b020a0bc45538172817b001c2788003095613141708117017a162c72886050a962b24186802f026e02d423582a885c3120c4758d93059508fe1ae8b1e822f001c08b84f125660b8427481c90202396411f4359a2f20cac47542e18006045c959800709e218342a28e5106220c2c08286070c06222c3c78711031208fc25e83b1123e123211fc00303ce183431386e500064854aa28b1d065639145fa81491291079ea1184bd06562c7a0c4c3b706d24704a1188eb215d045e2a280bd800e131426084ab017a0724080d1c111d645e205ec007098a1304255860d1ca20c4418581050c0e180c44591c111d61a2a003c00306d2001c08b80bd02020624725930b0956180c309830d061613b408281c9287a079ca6982e10f1e189c38886e51832463c7b1938683cf18343af878f0f121d0489e83588313001c08b80bd03120f3c00194d30202079c95985cd06d208fca1e84ed05c21244313845b0dca306425c90d50f16141459b423fa9a60da4188830b020a181c30184ed0de20b84248878f0c4e1db422d87110dca18fc2ec8c19166e12e47b14189800e000c08b8101017a18343c4913d0f1e1d040f392b30312072446c84ed161e39642bf41898c1a1e2489e86270dca1e3c3888741062204140c483b1154d079e0038117017a079c1e7800329a6040497a85cd09560da4208943d09da08fa208c007022e02f40f383cf0006534c08092f50b9a12ac1b4830b0c0e180c27686f1047f124422d823f05c3183c6448a55180508fe334878a83cf045c05e80030c1a1e2489e86270dca001c97a84ab1e0606265938a35268e3b9a080c117017a001c0018369076e08fc0e4943d0202392c95984670b9a08bc0c483cf0822124431386e518324efc27241898c1a1e3c3a0870b11b214ec4ba8c5b175a14bc5ea41018006045c0c494d302024c2c301830d026e184c2c48007076e0da41ea8b168313045c080930b0c060c3409b84ab047e02f400380032616184c117860d0f1244f43c787410c060c3408285ff0c0216240f381df0392)) (q (ReplayFast.packedGroup 6 0x2f4003839509f2119c00180df86d208bc85f87c3219902a605480c3800e08cca0c40a9872a0174233802f0a9602f400384f900060da4054818c817b161c4bd405d872a00bc003805d09f2119c2c584c7024501762a5800d89f20174006857680bb13e4006927b28310036301830b098e0032017c00709f6001c017809b00060da405e8019003e01fc7528e2b09de3644061848300ba4bd447488bf1102203c75e8842818701fc05f8677280a0f5a05ec02f017a4bd41ea40bd800e13e40018369017a120ca1184ef047102f6003937f005e026c1cf839d0f06180c889409b81020e6c00c4093968629fc4478c0680af1db43758e850e861212017c02f09f6001a017c007005e015c036d2012615017600c80bf0ba5015e02e80071ca21e0c303860509f20edc1d287d700fe02fc2d685ce805f000c00387830c0a4dfc02e82fb005e1bbc241942306d2000c3c1860526fe0bec37784832832015c0c784f903be42ca02bc18f00ad00be0039419005e0036233818f001900be255800728321e0c02e818f0c0a181c1d2802f0032529c2e6402f800613e4017405d800e017408d876700ba001c3c186032616000ca0c808100320e541d0919306d2161c119838d03f9017600394190236020400c839500ba0034234806d0285017600384f9098d015e2f08233031900de1d887ba805f119c0178841055100be0e483690466063408094d2801b2b5c119812280130d7c1ae8b08800f000c003946500121a7402e800d05f2001405e80c517c223c42b883d4801b002427980370012001c34e805d004e46cc8bd91ad28ca0be47288003017a031405c944723b200340498be111e200bc8b18233040a04c402b8e4b2566174202bc5b10a96009417c869d276a026c300883108de4ef402b409ba76a46cc08282f90c1211c489093b50136467205ec02505f202b627686d88127001c8d98137095600dc004810522f6072434e805d004e46b4a3282f91ca2000c0629447001a2f84478854b0b62024c30083a5074e131c309861b2a4234b42f280ad091e1c4c3868743227a18ac334866b0cf502b65ef924c8127001c34e805d28ca002401b91ad05f246cc8ec8397012610c204dc619015a1df495d8bde8127131c98594da806f0024003869d00ba0094a3282f91ca2000c04d83fd17c2031436c4009806e001ca32917b0d3a017401282f90006024c1cd8005018602f431280090c2a50148c38be1018a037a004c007235a024c06180bd0c4a0be434e805d000a0e741cd839f22f6072472880030c2a00242b780f522c601b423585a70906075c886810118dd03d612f9225047902f601b80930186001c17c869d00ba00141ce839b236651940018137017a15bc11e80f5280a0b345f040f5804a1b6c06f86fe8187001c17c869d00ba00142b483d4817b131430a4093800e46b401b917b0d3a017401391b328ca0be40018093031202f406180f52a4a06848b1813122f607240d281d7aa8a0edc0eb81df1f460dec84841d786b2254a0d2c5eb0b62078a02bd11500ae3ee4780910920aa428c71d80790876060c146837b0349068600380c3005d03d68bd800301ea15ec11185ea818702f401b8007236646b409b8533055102f601b8007235a45ec34e805d004a46cc17c80030466089c05e80c282b7511c29a40c389d21b640a0819b29e1024e00391ad076e00dc8d98093018608a4036846b0247208c09190ed07be4382061c13719b5024e00391ad076e00dc8bd8233012613140618ad68127001c8bd8227046646b41db803723660be42c580bd0126030e90d92e4817b04cc29980c2806f001c34e805d004e46cc8d6946505f2000c01b815b2616392c2c486010bfe184c09b83b72a4a08f416680bd17c1056e00380370d3a017417c81a103ae056a0f1cecf06d60d5c10b415b82b6001c8d683b72366078c09b81e7276a208a0f3c06d08d1078e0ad8007235a0edc263822882b7001c34e805d05f200dc0d091ad22f608cc0ad81d78c2a00120adc3b7098e056c56b41a1a2f61a7402e91ad28ca000c2c284c701ea06841cd940517c202ec234945a834315ec2f7820502b750fc97240f58b8a17245f04037800e1a7402e8027236646b417c80372a4a03d41ea8467055204dc0988467076e208c091903306363b82091c3e507b6440a07ad17b04660f5423391ad076e2b5c8d691b30266119c061c3b70246080201bc007235a46cc34e805d05f200dc2c3861325660edc2338005026e3aca01bc0070d3a01742a3800328ca46cc082917b235a0be41db8467098e4ed401b847f01264cec8b1820501861ae4004910d0b4e120c36040c38a8e0be475d857b0806206c26840938466340c56b4037800e46b427e402f9cea1a7a003c00703c600dc6eb800728ce180c01b930b03ae079c728815b1b2200bc11681e3022e13b407a8927012604140018369026e04cca5c81a10956030c302860706d20f540fe842f250507f6808818c8187534c11f83b10185079e0eb800702b608b4a3381e3006e13b407a800306d2161c9598fd7026e04cca5c8281050a08ec0d090da83af3944003815b1b2200bca3380370c064c2c30285e311e2094c97a85d08363353c85e83e12195030ea69823f161e030c247415b800e078c01b8dd70006001c0f18927045a519c30180372616045c97a80a908ce) (q (ReplayFast.packedGroup 6 0x11cc9b6469f88b6269232cc3b10cb11a6622d85290ed2176234bc45b28a517f623383b70bf9049e09393608d2b12e402b468f83a61c2a345c45b0cd919de39a879b0cc919c628495228cdb16dc7a5466b897254ba332c509114e48f232cc60d0f1e1c443b687430a9e17dc485460ba4ca1cf439f913d0ec216dc305464f8a124f949cb464588aa4f7230cc4b90c2b11cc641460b93924d422fec1df0b96131c9da90e88bdf116c2f1c5092321173e3068c3e8b9b162c88e45cba252416c63145c9816604e22e1c4c3256516ce6c99179265624840e98a808b37059492b459383a6161630693628aff0ec4932425584aa4f12225c3b1075e2d2a1fec3fd089515f6182848e8af70334350402987fe00a229ec003097708e427a823909f2503c3be857d0c3112de5a291c88773009c598409181220d8a167c30106a108e616783b9000e15ec11c43b9a3820b3c25b852e859f0b3c27b857b238215fc001853d09760ee22bfc0070af647042bec617110515ee27982ce8aef0d8c1c14571842a22da29ec3272919077612b807b073a120418081dc80f7095c9658c47090201ec04b866f08da14f22b7c539145512fe12b806c872b16c4078433184ae111c6b78362859f0b3c003833100060e521cec25710da172c0364395865626ea1c4d1b3059a0be47d242cf864e0cc452c833107120b3c0e4839d06620e242b78557072a12fc559918d0a122aba1cec921073a29ca2b7cab70a722acc16781c914290e2619882cf039213c44668aac86630b3c0e49216859f185c198800707120b3c7774331871215bc19885698ad22b4a2b7c2cf07122dbc2b4c4b7238115762d894868a3b13248c14389859e14741c486708a8f090489a451d859e185c003851d1f5a0f1228ec51d059e185c003932d1cc2120c305863d0ee61d8438387850cca15141d784108a5f0c9ca48451d859e185c0038e610906182c28e94050b0a214c1fa844909e24d641da87908a3b185c003893f0c2e1e1473044858a723caa1d2c5390e821d3449588d8872b0c9c24242cf872a0b3c00183a489fb266c5148f0915a90e961d291c089cb2484268c53b0b6a258a1cac32723820b3c0038394897f001c55d8ab7096b161433644b1897a12d224ec53924bd0b3e2788003059d12461938c44859f0c9c167908b291912161968996859f13c419382ce88cb074c90b42cf800e0b3c8458ac4859f0b3c0038c330c16422c5568917144e115caa442cf859e001c8458aca859f150c1c18387059e0d5c8e084ab1d9a14d444b819b23be4ccc23242a98a720aa2240c54b0bc511fe05c896688ef1a746a4434d80fa0d32236c0e10fc511ae120930488bf095ca518011002a13ac21e860526e2198a21ec4050df9022612b844f298a215c044443b8b6251ba20bd26520be28ba20ad29525c510468248417081716c477f43fda25a0cc41ca43cf976e4fc458c43a1865a0e821dcc32d064e267a1d2c327065a51321d0c327134d0e7e0cf851c873b12fc5594399995e050a1cac4bf253d0e4e00483c9161d0e3620095208713000c75f43599762021452e42fb86be05247a742ef865a1cc2170c46d0bf90b3600394848597044408e8028858f0be40038355298a1202162c04b05dd0aa60fd849d1e110a5605d82c9054e22ec1418265885a17b212fc1cf0e1508f629d8541142508ee003820925d651e2113c227179508e689591c0846f299c0428bbc845f0cac4c1422d81d211a2113c4ad177908964b58949095a255a111cbff076a2f2a0f7cd3b03de3852106c2571f49080630692b683fb0fdc2e141e78b5216ac2a5840483c7528c0248c4683af1fcc2d441a586ae0daa0d0c72f0f1105de29c855c824716c4478410186ba534207ac4ef1b1d037606e85da81bf0ed498a8fce817b0ed4995409ba88e05dc37f4093873201b61a794c506dd01762618e4a803f017400f86d680bb42a46a283e3215d00bea1392e4803f0fa41ed8d4680333e2c1bd907e801b4d1400690ad07be42a2006c3db07ca42e2005ce9f06363da2003c00b09ea001a005c007236a001c001800b003201fc007801d005e0a542418d9109f613bc27c8081003e0ee4049805d00da4bd4117800c80bb001c0058019000613e427784fb00fe003c00e802f052a120c04980b508d20ee42c3822f07ae0172049c8e9117e220446a8dc11135002e06f800b005e02f40499467293a3f5c5a04093800e002c01780df017a063c01382630006120c1b484f900da508c04993b5098e42bc04d9062817b152c05e85a728ce2d041cd94b481bf001c27d80de81370ec404d40df800e002c9bf8003005e02f42c48585090613e4767809311d64cac6c98c72817b0054012802711e20a5412e94410176507a04dcc1120ee2ca202ec00306d20172005c00709f6002a006c36904c642cc86c8a61082a0ec436e400b80160f54006400b801a0e7c1c9800709f2026c017800306d2119c2d3848325ea4ed4263942300164322006c007031e003400380bd0f05030e30085ff074902f630390f2801b00bc1d1800d017a001c1ca84f90006030c23380de81870034233802f074602f4003839509f2000c1b4822f00bb030c0c6400d800e0e541d1805d005e000c241942306d2119c0068c752182433c1ec90b480bb00bc2a5805d0b4d02a6900862280bb02a4017854b00ba) (ReplayFast.packedGroup 6 0x3a5a189c1b70daa25540db822f0daa1fb43b8811b0626079418b8d1f043e3f1c92481411bd202bc0b38f228dab08bc0db86d492ab3dcc10c8cf48fdb408410c8d4c8ee346cc11792e70ee208bc0db82168ee3065432346d58262085a328c6730281165e91688b6845f4f5c117848380de00440218c85027909ae4d18323138d08be11780c525c908be3288140836f06dc9eb9017002601bc73a41b7836e08bc6eb822f036e259c4aa82a504d650bc140848284d725544d5826b054a4f12241c9810646260a135c1b722ca0822117c771036f2554152899507e20f444d58969114206dc9758205017e0ab46a6822f03d2521c3ea8483144600942cb87ed07361b54857422f92aa0a944ca83f107a226ac4b491d12106418c117826b1c16012c94b4969932a255415283f107a226ac4ba942f050208be117899292ab25544ca896912f347444bad479228125a61528955132a0fc41e8896925d625e410f821b12e925a61528955132a0fc41e8896912ea086c4bd8979932a25e4777497b854a25544ca83f107a2228410282ad1a9a508ca43848292f350647ef8239284525d6152899507e20f4469e9083040a508ca0c82391ddd25a61528955132a0fc41e8822121060cb4a11495592ce2554110821f0ee23f4a4b3d16525dd25564aa91650412082c00980bb00dd255669e821b1a121dc68b292ea87e30da48e9917a848b0fc44b3824487e31dc45af424593ca0fc44aa8b5f25ea091452984cd034a2fda4aac9e5000e0c8c561424592d22b0c4ba8611064a25541228bf687e32ffc193832d07e125d61938bfe837715042df81ba92d31dc40018b5e92cf000c1928ac28ee30c8c19483f19586001c4f241a597f22ff41f881a514a50fc6306913f13ca001c561824583a6426a0d2cbf9034a0fc44f241a58b6e18340d2833a839f266c0e78a288377091417b81ba843b429c6c3821d1ffd1afe578832514210f1e3b883c70d7d168e2d1914c92c30364943495b86123d5a248c4bb092125564f292f517f1254e1918998929b12bc9304945a6ae2c12121c243127e25140038a1e928b090c1948b9a84a30944141434d888e095ca37848106a645741a640dd8eb61e7c31f935d10ba037488c4243928a090c619894c901f11e46ac469586be4df2121c2430d2a13dc5eb4695928a31a44a98c5d08aa18441d78a850d2a430c4bc4243928a31a434a880f05e60c0c606860f27aa090a4a9c69500062bfc30882f318d24f54278880f048525361928a1e8d2b13d463484f9181a000c57f861109f631749ea92dd0d291e563ca9460928b000c57f491787625162253c4bf088e0abc0aa41db894e076a460c9171181250e17c806c916f0be445b4941805a00d465b47938a121e4c9b0492b864a0cb456d492793fa0c9c4cd452f8a5e524c56d41ff83fe070403648438c1a210a415c22b221d0c56415831488270e0c0cf94b10825247e18d822b1949245e1f583e32171244e2648514921b2f5c72f8bda8faf1f5c51948ffa63a23fc97d93b1146523fe50c92fb14fd23c62528319247923ae2db913d0e5e4d4418b8176867f13147fc833f0c49201e307864e867f184c2c6414788f2143c0a34331877210120ddc35f067d057e12b82d91fe20d240af92ed0772012c17f81bb100e0cc48f848e9a78e0d7c99348e7a90e0a944a642b594d60ad450248c5864a2af2112c8c50449089e1138bb091cb0c8c4cd48d7939a0d6c4dc45498d66458c2f6422987ae08a20f9c1b903e6001c2a445478bf2151ca8a46ed8a76450c376872691ab11cc25793d091a314ec10048cd818a02e417648c19a8e0f7c6a542ab800e0a9403682ab07a122fe04d8534916f01b415083d08ef31de44e248af8c1a183c4f348ab817611a2453c233050d16ce30685b2912f504c44b489d96d22e345cd866b16ed225e4ef89ef1b9227f2322c3ad0c890cbe509832f15e507e688281f907c20f9c86f432f865e2e3a445c50911152186284845b10c11a8625786a0911f230431644d38a82134a445c96f122a4c92441c4b328a9220672d877290f70f5488345c199363d2a295c4b30d2d114625c85091cb618648fe87a10e361c7422e845126c248f438787370b82231c2958107238521e674c93e690e31424430c52910f6397a0f7c1ef04360884672485b8c2226823b3c767043e086c69f485388aa2f42423c45718ad210e30786111589137e2da85db056252ca0b9c60d03be08040b9853b09bd08362a5820c89270854852420d89260832420c1070c4e1e3c367871107624cf2418c473095e463a413c1df076e3fb2411c7f30bd1206e3068788901f303408389788fc7041c4f747d794ba041c48947c7839e2f92327c4ad0c9d1b661da86d88ec707449fe43f389720fca37cc1d117c915c628489a50df2257a1d2c5b7074a1d8c2ed821b0ae11f0e8fd84a487e316dc3e183f087e70ec487c845b0dea50241f947c3874a086c9f547bb8ec24bf23c8c50916fd015e30680568efb2b445f28ac28ef30ec44de47698c1a0ec402b47679faa088468547318e6233f442d8cfa8ebf3a9c7f547318436084410f8d128d971b2c46c46fb87622ab2378c3b10cd502f630680bc8ddf4dd493246dd875e28ec97b46d98c1a45e43c783050e821c44553468f8a721a3a36bc4af276d1b3623984af12b51b065f893ce8d43)))) (q (q (ReplayFast.packedGroup 6 0x1da46198a62867718446118c5314e20cec1ab877326861c5461e8e8d0d4313ac122423d847a164c629423d8c22164c615852b18cd03764bd839922ca03742c98325142503760e8897b0c2245943508a0b13ee54b4350862122ca0744505898f13ee13340a485090fd225ec18185ff0c060dcc4d98981143608f406e8d39212526060af844f259e111a350c32512f503760a48a1b01ba284a2c2c4970285074627881d0890718942c48975005e13a41c19295090507464bd839922ca1a8460085850b26074452b8c3313d11a8627a897b073245944c0897b22ca30ac350896c930712bc9b649818b0a164c0e884f30db227646198a4892f725ec8b2800315e6000c4c0860d0f22109a4c0c98122ca2b548d58be2930345944c0800315a92606001839912f631fc213497b92ea00bc31284e907060e1c20a8235090525d68b286250a6a0e1c9448e7a8f171424256878a92df00f41c3495b8bde222c6078c05071a14e49028bf28733256c082839892d309144f385390dba48144e784ed13c5259e0a192770b3304f46b0859892372ae448d49618b12256a1ccc3990c49256e1c18e7b070e039424149559cb61e8449fd24524792496192814892374bbc1c0485b8c1a216a480c00722ad1f1e5b38b75147e1f1c5c948919a820b346b5413f827e34d410c900a827f085409f401d825e008c00e801116012206121853d127d1a7e259869e8fdf116c3bec4b306be26923b4c4b328a51bfe27b929a8de7116c87c90e48b37166c52544d38a0a4f2a205c35f0c590e862d8815480bf1cfc5cb805f0aa905260ad83a102b6269c1798149141e134c30889fb098647148b284eb0bfe409c50e8a0508f241cc9c6915308162882269c9ed13f605240ad89a70c222204507415b82b6041409089ed0292283c25c9513142d056e0ad8a250292283c188830d0392180c8e289ed09721da450b415b8656000c4e5414989a6272caa084d313960d743be8149098a28144db89fb14be051437989a705f24b9c18586ff0c4a39d4359815a8ee306144b041d7a94e075a07bc0f712b5053e0a78b0481ff4a6c07f4295855e0a520a4c77d140a13d448081490ee227ea3bec4d31396550437989a709d627b430784c51bae18840e486130f1e285c9bd8a1c8de74c64269c4f50fde24043798ff9098a45944fd86030bfe287427889ed08e613cc274838707062774502841506ae0a84287923505d226dc0448a2124fe134a379c00307430e8451246df88ea3ebca2c45f186b6151a2e3cd5104324092268c2f9094e110c25f85c7052912761a48231188d109e24e834d15de13343be434d869a1bcc574434d8c7e17c427d84ed15ba0d3457584d1124215143be84f7048a183c2768add09f6246c7c081a110da1bf42d884270bb60ac41a4434d8baa246c26889210efa155c2db86df069a0d5c4488ae88dbf06840a486df16a917c65748ab309a22484208c63f0e0a1d0c88883af0a6e1042268cae90be213dc2688ab28be32b443668244893b127457583c50fda4acc25584c311e62ba22b1c149234219e224ec3c5093a2bbc550928b15d214e42db879b0f3a1e7c39f874d0ac51276550849d048a24944aa87ed0efa47d416a85b10be24a043cd873f15d254648a28ab3124210b41a44955924a12741228aa106ba1df41b48955133e47d42d892810f361c3c5748e8d15a125562ab820f03f6520c812449d893a24962c487ec893b2b441e4855707aa017424e899e8d8316dc360477d95d22314577877d15d62b441e489252a4613ac1a249258fa2091248ac20f03d923163be8aeb15d214e44628af110961c2c1d881cd00ba09123bec8c515e24bd43098ae9039a47143be49058b6a2482360c35d0d8123ce7818244809b0ebc6ee804d1fd922a678488a91745231630b8ae90a7a0f123f6d0a127ee267a164c04909ee527a128c2c904a11dd630887728ee30d7c52f46f997424cb40038329144915fe339917a83431be40d088c5167506863ba87ed0ee215fc3098625034245a23bac7750df3001c37c449da9062bea0d0cb35000e2a44308858916662ce459581a1093923161938a908fdb1fb454888c50df31be44d847ed8fda23160038a91118a0c9c59d48c58b1223142bf8624918b001c3baca9106462c2a3b8c57f0c411be60018329161515fe59584c30ee2091437c8775166a1c4c3a1857f16651dc659584c3048a000c54891a3166a23143868770918b2cac1228473145614e459947ed864a26c23bac2450ee33a3459946f980062a4412286f90b0e26c237cc6f9166508de11b89568e773ea47d183dd19ed1b562da87928bb316dc24e93cd0bb1192e58188a924c9190e15291d305010d661ac8085291518e61928ae68a1b23144ef445384860f244fe431392de245484f42c388e62f0206ec5b501b908be42b886c835718348bc87731096072438a8fd0819f03340678f86829f12ec57b408b8c1a454a02cc11b045e1dc418989ab00b21b546a64059845e06dc3b883131356408402c808b21060a3406a8beb1f221f4c4798217024202bc7a18ea90302053c32186490c961cec348863903560b0c2868453247d053e03289051d2e00cc7ef90af029e24943ba408b86261dc44d5822f060606dc8108f910116085c4d5822f1c1602bc754808704ce496c323408ba4923c3c7ef82670116) (ReplayFast.packedGroup 6 0x3c1404c85251e5a037e21280e308d1026603a807710a24f0c0d0407180ea01e403b88510342232c33c8f330b39009604c80251b6201cc03c80771bee01c406f8b3f1c0d037e03c802500e602640a980df1c61054e04c807300f200940388db10b76381c27781611b3e0de471684a70942387c1ea807300f215cc18f8de481bf0de42b6402586f201c42778099004a037c6d5807300ee16ec6f884fb00ee01cc6d581611b3237e48c18df50942129a06fc07106d202641bc840e804b01c4277870309f60de403884ef013201cc8c191d5080a009421e81612876146425385cf1c4a386406f815309461ccc72b45cf894e01cc3148e270942369228cc0731c1a38146cd84a11146141444f443d86f201c404c807500e636dc6dd862906d236ba1bcc4ef0a2901c627d807106f1054e1ae885080e313bc0388257081101c627780991b56054c21e8071081110f620481d90691103e03980771bf637e43148df080e301c4623834904ae51bc2218dab2326054c21e840f07710de604c807300f236c403b8df70696381c0a9825709de01c428c85cf1c5a14446fe8dc506f2213c28288508b9f01cc03c80771bee3a2c28c8e310adb18a471644bd90c60d6c41f44a7909a0d6c41b4099813201d403c84f909de12f443b8845094e21d225ec4bd00ea01e4039856d116609140f583b50d4d15b6306807900e615b498188868adb01d403c80730c661414394872b0e0a1e8420e83b52626212225ec075118622d4446850507f112de1918426894f18cc2828dca894701d403b92270946213c33c883889471c8c03a80790c65127e32b874f0f3e4d1a247cdeb1c7a1564712433d867a12da1f4c83306521f3a1c6c38d07d2120e26280dc87d713c444c43e9871a01d403c84e909e222f444c81eb0c1e4542048c25701210e361c683e907d622c41f4838d07d6123c03c8075117a120c44c81eb0e4e1c7438884ad24a24e2c1ec84a2891f0e341f483eb0a0a22f2241c38d07d20fac8d5882d117a01d403c84618c6610ae395877487d7000c1f580dd0986221c4aa889e87d7037426184ab00ea01e4039842b0e5a1a242308483110a393427183eb09f61eca241c0751835118621587270e22207440c847912162092215c07500f207ac898888487d30e3446988b31146037403a807909b61c9c38884c3048a3a34461438d80ea01cc1c680dd00060fa421384c31146091427784ed0f7221dc27191a727910fa600183e909de13b41fe87af0c8a1eca1fec4ef09d61ec21f4c4eb09da0fa430883fd0f2222121fec0dd095601d4039810709c61a0c388848f118e0fae1d6887287d3206440b864510390f961c588c2871b0e3427787c4873301e403980770582195432b438d871a000c416438d871a13ac44c438d80ea01cc7b7434d9ef601fa155c2f905550cee17c84a6806f14f41fe833b0a7a001c17784bd047250640e4833b0a7a001c01b82ee867713e411c42c38a720b0a040c24f0f5101fe03f8081017e3bda154c93d16b2068c5e5427188424da212fc2d5132909569eb88ba8053020401441d1802213ac27c815c839f095409241a58a72097a06fcda3093e3892022c287008a313206ec0dd0c4a037c00181a503a22b4c29c8589133607ec31085ff22ca13340f68a29039e13f445482a90e7a1d1c490872f0d7a457c2d885a904821aac1388fc705620f6c398896f1f7d074631280df000616240d280dd073207444d08483084e12cc36e899709ee1f9c4cc41d18c4a037c0018589034a03748b28483084e246c0fd83c909660f5481c40df8006069406f80dd03a249142e78ad283a3037c06e85b7034a17bc1a6896512ea13c427f8e5f0f3a1c743a681d1129a15844cc40df834a037c0018af681bf000c19d81a50732037c21383e5071a2aea1f2c4f718fe2b2a1c6c33b034a109c36e80dc81bf037429c833b034a0e6427884f315962aec23980de867706940018ad8834b1fa42b6892507ca15b43f4839901ba0cec49281a517ce30bc1d8853905e6184461386df09723074a3584ed1775069619d856d0fd245941c68991095e12cc0d283e583a225921c6d16507aa15b43f4833b0c4a0f9460280dd07920bcc1c686110c4217fc8b290dd175e256c0d28caf12c90f9606e87e90ada0f24179833b08560f9423084f311b6237c2288c5687cb0e348b283d521b90cee2b6838d0fd21894310860109e213ac28a902709ee0cec23383e51afe445c1f390ee87cb0fac1f483e51af10fae87583eb1ab515b6312856d0906162430880dd064a1f943f089f514120bcc44189d709ee11444b4456d8906189406e8399064a162426682f30dfe15b436546ff8c22162417985930dfe13344c446ff8b1214e426686dd240a2614276898a871b0e344b08624871b25ec3f4830301ba0e6431085ff22ca0f4c61783c90dfe2644740899f18ae32e4445910718d6225428a846f071a214c87f499f89ea13c4a644991985e12cc2578c5709e230124bdc0dd0a720e9c42547e981ba16dc30887e891830c5c46046ff8dfe48424b2c02f12e91fa61b5863d12c90cee24c8387023e08d494c423d91d6206a085c4af14f50236085808d07d20f8c81441d1995e189206ed165073225ec0e880dd1c9608f419d87e893030d5c34f47e998662a0a19dd16512f6074406e8e4b073208f419d861108b6)) (q (ReplayFast.packedGroup 6 0x54e071807500f201cc03b81b303ea054c12e84f1111a07ac23a872d0ac61a2441d84e302e2414c412425d80f201cc306891083eb0e3403a807900e6136c394870509e207d442a8693109107d603a8079148906ce1c681b309e621120d9c07500e601dc0fa872d0d121b940b88679020a01d403984f3036620d427191b3102d07d603a807903d606ce27984f110dd054e1c6884c81c700040a987290e9e038c0d987be81c7054c39580e282a7026400087b700ea01e426d87b281c7000406f87b9071a1eb404c86e30f42054c94082570b6213cc0f340df813200041c680e30f5a037c3db40e3813207d403a807904ba093c33f87230c66038a12ec099071a01d403c881508c2213a0fac099071a01d403c807303ea213c319872d0d1205c408291b3068220ca0fac38d0132000403a807900ee093c33f8723094618cc45a8389264622e204cc38d013213ac2768849108a21540e3c07900e6299204cc1c7013201d403b81f5049e19fc344913d244e19e412e883b09d6098c17c88430c4d098e12b8663088e13841ab8fa10b550976306862683eb071c000807900e607d427687af0f7a183412e87c10f1a0b0212ec001013213b43d787bd038e01e4a7e90e3083109263d4800706521e920fac001038e1eac0a986e50f4654443d941c789da13a443b88c30c1a01e4039876d0e0a10741da86a0838b18443c441b387161ef20a9c001071a01d403b87ab0cf21eb204cc00109da040c0a98099036613a446541b380f201dc24f409983660e6404c87ae83671efc0d9887c82a7040c276800102a61efc27484eb1196224c127860f0a25058625683c082a7054c03c807709d24c8c46141538002009403c80990f661f043d7850904920ff420c84ad0b060f0438788590f79026603c8077049e1a14344874f0131040e276838d108a13ac274884910a219144264025804a183447140258a2600941c6886b00021f1403a807309d622642718102804b00043e2838d10d622f4012824f11a60fac03a807903d61c8c40d88e2804b01d403c867f0e46136423c88b080030e34000886b004a040e416800706521fd2012c38d00020c8c4354001871a13d400084ef004a038c012810301bf0d7406f410380ea01e452288a281c70c8c41040df80ea01e4055c63324825182000d1b50001009601284ef109d009601287fd000246d403a807900e601dc40a84f9109207ac394806182a24c22000c00100ea01e4039836900c20d7479f81791c0d018603a883310a248dc37287a3262e2132000c075000213fc0308833246e49549864061800213fc03a807700c2001ca1083e880c3000427f807500ee0c8ca108810800301dc0308001015620cc1b4835d20c902ae000806100ee0da41af90648003009403a80770002106405588050ffa1fec282867910061b84382874f01be469440540df80f201dc1c786570ffe100440440ab80021064038807300ee02ac0d088330a0a20e48d2883f04e61ad435d913d0e0e1d6c1c7883d080220d2055c07100021064030802500ea01dc1a186e10e9e02ac0a9940d07ca232a055c06100021064038807300ee46941b48df10dce3de429290608133167c2f9862680e30d7493340018002026403a80770a1220dc9e1884c8003155c3548061000201c41b4862900ee3de464480df20c214940b0407180e601dc6fa85591bbe18a49278df080c3000403084ef067901860008179004a168c2d2806100e202ac0a98001167e01cc7068e3308b612f2055c90f00e64694a2783cf08320974a66848e80e301842d280250b46243c000807301be01c48d284190d52123a038c02500e101860008061004a02ac27d88ab09de2cba055c4fb287d01862d2802500c2513c12e80272805018605580610b4a0094000815301c6510436d81c50206182430983790b6e1062071c02502a62cfc03980e30a4a071c2eb8dbe838f0de40a940e380e618a470440ab82f20002030c061000101c6237846729b602ec9368b2e80c301cc012809900c2168c0bc8c8100e211246e780ab06f238fc2f385891c020dec10a87d2815714244008ef3109901c62d180731c6e14946e740618b46243c6f780df1eee14948284001804a038c2d1802501c6243c03a800104c6009c0e38e9108321aa403080ab03ea01d47a480710a12129a055c1f5121e01d405585590c523c62055c1f500ea18a479e40619ec23c942ac8f508003038c012807500e601dc2d280011b6e3d8406f8f5b079e018479b85d710c6508441f400181c60094487807500e60c7c0009441053a03a45dc801305d616246dc84250d5d00060b1807500e6037c6d48dad1b4e05f40008c7d1b6a148c0b04001800202ac03a8073026e327c1bd82150d590c7e07185a5004a01d4039831f1b660f3c0308f351e1601d41bd836910660d7c7a043cf8bda513c2f4858924b90c7e07185a5004a243c18f88c30c1a058218fc07500e6149418f83790bda513c2f4858924ba369a1bcc50911590c7e290845906f20c7c422850524da213a1bcc7ff24da1414401431f80e601dc13986b50d6e44f425184ed08063a4433b83ce82a701d40398077063d038e03a80771e5e038c0a9431f90a2068440288cf0cf2140c139416180ea01dc42881a10c8219e20a9c07700ea3cc431483691e51038e03a80771e5e16c46d5807500ee) (q (ReplayFast.packedGroup 6 0xa6c3a28707179213bc491416182c2070e107838505b250dc32192770e6105861928921065a2be498d820f11fe4262026c325065a083c0b091a5132a2be426681ed11fe0224276850d104e13e4012804c82c30c94194820f02c20a9455c909d0416082497592ef0176031400981c303ae0e0c03786e904390586192832d0652083c10f84cd011207b40b088ff2682090a0b0c20f099a07b472e8d0d05c601bc02184eb24ee321c277842704922b545798ac7281e0582124c20f03f607b47e58ded1cd223bc7ba421f954a07ec54e83d5243d086e8bd889107a1045e64381170d6613146eb8d0f0ce507ae02c830c83570724385415f8f0247120aec3b10355047e42b822f23fe521a071c4c301b90226090820f01120374192832d00e6047c56680e3084e140472d87a11649038e107808901ba01cc192832d023e2b34257812101c6248c23c8967020a3d8c38687190a1e12940958141070e010c20a806e823f13c4090808901ba0cb419280e3041e01cc213850109660374491815f24ee166493b811f022601bc05c915b02ba23220afc0dd124600bc73a92e50282050c1bf819505922322071c08901ba0cb419284f501c613e456640e3841e01cc21381210a02092457c8a3d03d6053a044c21f098a130c2558121041e0c942138089234a038c5698ad5157e207c1d894070a7211d4244870912421c4c17b8743151a057c27e40e3a34a0c94213850108f20c9410d826315e607ec1e480e3237a0fd438f87490ac2157c2d885370a82169c490421b958a2b1ca9993312379022610f84c5064a109c26180890c3612ac090820f0b1a093c280825d15962b1422d86990a52257c2d8873504361cfc77888e71241097610f84c3064a1314213824f0242140423c84ab04ba2bdc131c90b0e1a44f438c88f084bb140423c845b0a521cdc38e84a506321a7a127cad915a60fcc55f421f864a083c248820f043e01cc2608089159a09262c88af9099a23fc5f2421f89560484107842700e6131c23c85010922087c22a84f71579087e03980ef884e48fc29483190f85022610784910112133407788ff064a2be40f584c104922b320f5c20f09221afc26688ff03da048403985010a2a3ff2077c4c5234652e40f580ee8113048404484c5234652e40778669204e0e9433d40ef841e246c0774089841e12442558075064a2be404486bf08b62b6c23c85010c6a4e3c294895f0d321cd439b821b05660af421f873f0e3a0ea42a88555094a14fc1d98d628113083c248832515f220bc25584c1159a2b6c1d890f70d9a3a343e88be50da21bd43cd89210e26220447f8211043e15143a183ef0a9e0e0c1c383c30bf20d5c15082d725620c8404484a1261a2a5a124cbe500e507d69e4845706ce1c4a0f5c325068903be82b821101de3ff2090c32503d62b7c001812083d70cb41928121000618e406e84c3098a0d145678ac1084e28f41d88ae50cd6325a0d9c00108a10486194812117020cb45c1820f16f60cfc1d28b7916fa0fcc30991c516b904861948121064a2a7c3bf81b282430cb41948b8302423fe48e28b5d16f206cc5c083f316f506ce196832917063fe48e28b5d16f246940d981c796f61bc45b5412186522dec19683291706184c0d985390c060724194832516d62a7ca99874b0e7e154c18683b102422d72077c0ef20ae458c24941b386522df2022d277008905c605a80bf05d905be15a8b8082a728c442c410393a60ed44f140819866020206fd3e927a628e204cc39b07461602042c7e31351020631c8a0680f30e0c4ca4077952e0c944dc4075924a053a039c92b124d01c64bf85b512f901862a2867c804b2af4491808514650006000832b004a000c000853d064e2092012c001004a205419680070fa50096193800180020e3403080250fa501860388001071a0c9440a402580e2000403080df071a009403a805d0b86218c20c85b700e6213c921884c80e700040814061871a0004038881500f21ff4039807700c21a12038c001071a01e43fe807500e601dc03886850cfe054491392371066071c8bd407182a60e34000807500e601c4428833301320092038c38d0002054c03a807300ee05c408291b3106601c4a3886e50f4648f44264001800201e419187f9000e0ca43e4400182a6009403a807300ee05bc00381b3000209cc35d86bd0d0e1dac127842709c609142e181ea800306cc0b78007004a00041918427105202042c48e4b0d0212ac1e0881c83670c8c0d941eb883216dc9e741b382de009400384c52566392c20c86c1105105be0a9802500e601dc194816f03461f7c0d9868502a21f9498282750f9a072408b41b3804a13140a9807900020e3403a807309e21f6427181710f9a04148d98143027a0da44d59231015e36ba0b7c15300ea01cc0b7807300ee1a140a881b3038f072413a41b3865201dc33f9227226e1f3c191917b0f99054e1c680010f5a0924000838d06461eb2071c501226211e41e484b32301037e000838d00ea01cc3d6881509c6212204cd39d061901e606f809900ea01e40a988b301c619fc39181b281c7037c0a9809911660e34428807501c606841ad8a5f1145038e06f8153013201d4459807901c606ce26d88a281c7037c0a980e300ea01cc0b88105236610ac21341538132054c45a809909e613c443a81c7110d) (ReplayFast.packedGroup 6 0xec0998035009a083c8b4403b841e0194058804d05ce0c44452815f00f200ec0a184c5025e014ca6d9171002d00ee107806500760c42074c329019e3a0c2938930819f0c5c67f81e48163033c01a40658162180c0958035009a0ca419280cf29e20192067c04d041e1642058c383016103268648317209502c6026820f064a0324213832915522a8c1f98a9b065a0c9419491c5155501e6095832d06520c9407e80f301620c3c067807907062aac5458a9d1ff247141af80e9084d01e6192820f006a01341948078819f03ec167407980ca01e2064cff900f102c607980fd0022008c10780b080cb186c30980dd15522a9454581fb16aa0bdc1af86d2806b013401a821504220c5c03280cf0192171c8b190868193013401a8211062e0194067831b042a083c06487971d8e04c40758ed5035903ae0648035042a0c6c6428ec68193013401a80650636086410782a111c203e417494d7019203846688cb10c8e00d410c8cf706520c9465b894102d603ac6718181052103ae01a82190636358466840cf841e39746868fe10542472a032c03506360c5c108804d065a0c94107826700ca39746868fe11d560a840989273062204d406e80cf24ee0a12067ce631ece46dc6ee80cd02d60f2c4918f1501530d2ca85406584ce00d418d8317042a0c94032827904fa1e5c8438ec71bfe04c40678e6f07963ce41c3851680cb00d418d831703f60ca4192820f00ca02a44ca8aa5190e45bc54e8427098603a6a398a9a8153019401a831b042a083c05482492a761e5c0988ec68153019401a8317042a0134196820f062a171c843813124e60c3409a82a30c06181486c85a90af2188c63a4065800600d418d8219042a0194763916319a101961c383830336019430f91df0c0635841aa406584fe0c9401a8219065a458c6588cf700ca13bc04440659246059c6b08ce2806b00d41c180a8806b02a401a80650f2e3b4c0268329064a083c1508f7501d605c40b2904f01d20ba413381bd04fe37b40168116837b00d40328797015203ac30f832502e2059482780e90c060ef4a24836282cb05947ba4171990e000c21341658a3e14948d4905681d702a4001803500ca1e5c0548f7506ae3b4c110804d065a0ca4192814f105e03ac13382d704fe06f46f6802d022e047c490875b0b6a1d9208bc17f032e4af40b38f2681d700d403289151da502a601a80650f2e013410788cd03b200d40328ed30f2e083c02682e704f20cb419483250b8e02a455588b7284502a601a8065062a083c3cb804d119a0b9c0b88ed306520c946438117153a146c213850920ad00d61948325041e348c01a80a9132a321c54e84270a12415c28a91a9062a04d482a84eb095a2a6a054c0351a46083c0758d61006a348c1968f27038604c47ba91b31cd20da40b290252846079409a80a8838700d4691820f01d70c541b493d70afd00d60018d2306520c9410792771bda070c06e8135026e3ae47ba8e69030603ac066816b006a47aa0e1cd232312083c69192771bda0c94044832d00de010c7ba84ef1cd205ac49141bd865a090c0268325029e0e9457c40ef841e01cc1968325084e142456693c108e603ba08bc1e103d20e443ea404d809a000c08b416184360e0208bc32d0652045c5ca804d02c213c41968329171a46b4a11820f22ae504491e4161865a0ca408b8b95041e2da48ab945102c213a45b4847307622e343229401113a2d648268b9e82c3083c08b9157065a0ca45ca83b10242536496181610d9a1c341218b9f0e4650141fa81bc822f01340e18603022e1894a5491a5022e01340af81eb043a08ec3cb421d809a083c9778d0d043a09261b493d70b2d087610792ef009a086c2e38009161e058411f4117a34a0f54107804d043a045c0e1861b03d6057c8d2804d065208ec279844b076e2b5c2f3813e843b070c30d804d041e180c186805902be4694194823b06160874339813127ae22541ea88892aa2126c5ad84b916d9087602681c30c06469411d861b041e0c3402c815f1cea0f5404683b708520872046c08d062e007a10ec8c1080d07ae19491a5171e070c5b7804d02be2d843018783041e12bc10e84c503d50876026832916de2e1444585091cb619145c887a116a218bc276838929a5070e026815f234a0ca47fc86210956070c5b08b6f170a2e3c322861916a21c6c38e84fb0e1e1c9439b8933118e13b42cd812083871884255804d02be3fe48d2832903862e1c5b88b630a12396c2398e8d0f421c34980862e83871884255804d02be3fe419481c316b62db41d882492702098c5b9821d04b9098e2df864a84bb0ca40268b5b076207ec8d281a5146e13b4268823b076e0da480d4249865201341d881fb06262dcc10e923f0f2a1154090821f89da2d3210ec3570012082e16683d0838718842558ff9009a057c0b082452a660f2428487510e921c843cf922309510586a9990811d190136192832d065201345518aab234a2a9454e95330e961cfc38792f715323a3427b8a9a809b0134192820f011205842c780dd01c613144218427099a070c105876d0e86105a105c325009a02240b0820f0b1e038c06e84c5084e070c27681d7875e1bea0e1cac515a619142768ab482c3083c0b084cd03d90586196820f234a0c9457c8089038628cc0b085c5280a483c1fa850d075e))))) (q (q (q (ReplayFast.packedGroup 6 0x5be003815482cf059c0038155000e05bc0b884af000a27c20b8c15f02e905be0af800702e23c0c0b2c00702c9037e06f816e82eb001c0b8c00513c5056e003815a82cf000c00380051275056e002815a82cb00145004155800a281a0a6c005133903a62a6802304b60bfc074867d26e102ae0018007027e0be41aa814507a20d5c45b806d27ae0a0c157814d079a13d40aa86a31422281c13080aa829b22dc00389cd07a20d5c17c84f309da42ac5088a07120651841be87a2827f0be41aa94c50cea0a0414282db02ea05342769502824f0ed47244123876e49bc83e4121851a18ea08bc4c9073d042625d938881ff00140a4403f807e304207ec49111fd03ee1299443050503d673a92e681e7183c2828475176500862db878f06d6503c7a587990e9a1d840c981770bb60a5c01040ef8132109a075c6b9101a151456440e985fe553205fc50107f2545c3f340b1800a2862057c04d095a2dda046c4b1044d02262098386803300641ba83771efd01e625989a480ab015403c8b71000e0c8c56a4079811a2b5404480af14c602c44a88c2b0b26041c03c40b19856023456a84fb176e13e436c8be2815f001461989f68113022456a808d800e0152044c327048501e60718be280ab00144fb404d96c2015400289bd000e4d649d58b67009a2d8c95984ab098a2d6c34b8244809b01545b38005137a001c9d585390b6e258c5a584f30099015602a8b6080c318f41e0405580c2091402a8b630c1a14e401b8b69000a26f40038e4b153612ac1798b5b0a12480c36e892909da2d2a030c06116d200140c489bc80c3113400382ee80ab01540038005137901568d29358802f061414787710d22005a026d0430489000600083c6806b000402a40218002477200bc0010cb900160108003065a0ca403c8005041e005c152802107e20134156823b006a521c0e483d128462e845cf885d172900d6196832900f200140268017055a008411d820f054a0fc41e88035290e0a0403040798042005c1078065914251f2002c017004208ec10180c5017602fc309820f07e201347fc846f00f20c341858111059608141cb8005025e019203cc02105fa03140978017041e0a9401a807905020a0c184949a80f3031400b80210476184c7fc851b05fa04bc31084ab0c3e15ac303804d02be02ec2378203041e0a941f883d1006a01e41889419020a04743ae813703de1d9c1d387cb0dd6139c5ef4079802e083c102805300cb063418c810880c32e84a118b15148233745cf40358042005c1078978804f521c1214021806a083c1968325004201340a78027084e018403b87ef1255018600b820f228207041928021009a053c0138427054a0d3c1ab869f00e500d6010820f070e2652010c325004e109c01080170652083c07184c3036e12cc54e402789e20086013820f002e246c0138325011201341078017054a00840a78acb01ba131456c8af7084e19142399401157601844904021804e0224274804d004e0c94213845b004203742558571049d008619683250041009e192832d06522aac0138325009a0ca403c40278c263fe40324021959a0fcc57c4017809a083c01a8021002e038c2c84017811a008400b84e90111005e05884ed011a0c942138027015e0134192808d004203742558427002e0d5c0744027864a109c026832d041e053c01380ee81d3269412740cf990a04e2058c021011a0222057c04d064a026622d8f12811b000c010c08d002e0da40268021055e4b7c166894280430084046801706da0da48bd91b3009e04440c882f90162184ca839354811b013401a820f0b1a0c94194832d1556184c7fc91c500c901e65548aa5074a2a8a00bc035009a083c2c8804d041e00d400b84c322cd005e0268383041e0ca419f8065002e21945c98b6717160ec425c8b750f8e1914366812701f22d5c0918b9c802f0e0c026820f067e019401a858d0652005c122845b22ca12ac5ad87ef0daa2c1c1058b64802f0e0c026820f067e005c1948079011a085c2578b6c811b2e1425588f280f30e0c026820f067e019419483f308b612e45b787ef0daa2c341058b9080cb0134194832515522a6c55183f3084d00ee05c8783236a03d2013c4590a19008601a804d041e163200bc065000601e4026820f01f6083c00b813100ca00ec0268fb701f202c401a87310b1a184c046401780ca02c41868603002e04d43104017806a0134107806500761634186860301e602647db8079004203e4473856701623fe4013844302be04ac1948d61025e2334a6d8017076e03fc0c7842f01d6033c498892d28e624ba04cc0b1006a01341078065007616343098fb701f202648bd808d236502661078065007601347db80f9016200d42c68613067e057c03c832901fa023418680af076e119c0748099025e031405c88cd26ee19cc09f833708962e42074c20f0ace35c4a758673002d02be01d806501f213ec01d8065009a02c401a820f0b1a184c046830d067e03cc03c80af09da045c09a86b300de49dc8ad80e8822f0ca409081170c260134107812f018a2334a2f937701320cda08bcb8916220d0449a408d80ca02c40af81310266046c3bb8309000a023207ec20f009a0c44098873101f7233409740f981e63c5c0f087d481e707a473340eb80ca083c8d98311015e44bc0678e828077) (ReplayFast.packedGroup 6 0xdc51941e5806e264a0f0c0371245077601b89a8838f00dc4e641c3806e288a0e0c03712ad06f601b89ee836700dc4a44071806e304a01fc003000a00dc0388c61144624840d984f1007e0e1a0d9c611035b49141b54071806e06b40388920835b00dc28f86c5186e18441928a23242a0d5c987852b18ed01c60038005144500fe01b800705be036416881b30162074c0d6803f0c2213d44208070836700dc54485b5150d06b601b800705a20b7c06c86110f1e1d0401f80b1035a3c0c24388dd0fb906b601b80b10c221e3c388919705a206b401b9513016106b63ee83b103a64cf206cc905029d005e06c8016832713b41c4418f9c82251a0c6c43b124105d6275808082e32b1400389e682df0ec40b2411d89de0202085d3590a5e235427d8e60816305bc27a810b010225cc058811d168618447c0410b821613c40b7cc3118b204745a180b10c2254b2058c0b115f10476618816f172a04742398479180e020427691ab031d04760ba811d18620634040817118b214243c78799242a16c41ab820b15f2063c1d58d58831b30c4287811d0f12454c3cc92150e460fd42d88357295e05141a886050b4d04760c6811d273e25ca08ec193023905868a992790f31047608e8af902c202046038c3108f2260a0c9c175186205840408479223e31b48aa8f0c823b05840c682f9236a46cc18582c7023a07ca0bac16f02ea2e520b0c16f172a05d4618817118b214240b78b95242a0d5c2768161031d06360b7818d1729063e98d8bd302e231644418c3082e313c4085c16f172a30c46038ecf0f1e000c3888af9021613bc0b8418d800a30cc50c40b1800e02c20bacecf23564c6a0b7c37302dd05c64b9810709d6301a0b7ceef000e09c20b3cfe304de38420b2d07d06f63e220aac4f329d9017602e8b7502aa015411e8b6e82ab00144df92f5024501760918005137e01740268b6f234a015429c8e4b0956001c54e82f307621c2449480bd043d048e480852e820713b40404037820600dc27a82388207040c30b8421000e3bba081c327000614f42b44083800a26aa040c1030106055404084f516f2115427d8b4e8103040c0418b7b02462e04041810302e202040818083031201745bc8b6b035e0132091c10301062dec5b5812316fa059404081030106161c2e18c87009a06bc5bc41658106040c0b841238206020c2ec8b6a8207040c0b7812302ca31245f681f5182d059609180050a862802091c16f000a048c08181650a8627fc22a817482cb05940408103081a048c23383af076e059c06e94b9070e43ac15890270de62f7a0bac00513c606bc4f8416782ca020408183af000a048c12289ff18824bd40fa893900a90596091810308aa115c620412389ea0552081c16702de020406e84ab174a3c0c5df40df93020e0a041c08302ca020c1918ade81071834191815506ba020c90a84f50689020e002837302ea0da40818083000e037c173816706ba055427c812282eb46d40aa414da8224a02041c14d000e0c8c0418a8f0c1a055427a84272a5a2b3a041c323020605340038ae502aa0d741b98167156205d427a8257084e11640c08605089e1bf42d883f525022b8c3cd82b10e020a0c041841a8303095c1a7806d055e079a0bac14d000e0c8c0b38ab102061394572415d83ba113c07d85d0829b00140b7814d02ba278a0b7c4f902a90536191814c82070d743068155000a13e427d816f020605d44d7863d0f121e6c91381810a8e212a0c0c16f000a055427d84f9020653fc425417582aa00140b78323236a26720b7c08102de0d743068ef523e905be306815502de001427c89f102ea193c4f1417582aa13d44ff416f81020c8c003818900ba23140e08ac0810302040ba816f000e14f4736416f800a0c9c001899c810305bc0c0808115d906060b78ae7189629b40b384651785009e2d885b7004d059e27d8155831a05540b38aed1ff2131430981811c96064c0c78b81047a2df20c7c15502ce2bb40c68181098a392c6438323031d064e0aa816703262b7a0c7cae50b0e2b7c0d68ae0831b06340c78167037a06cc560805d029906ce0b381bd084e06cc0e0c807159d06f619181b3831a05540c78167153e06cc02e8325138106ce0aa804d02aa06340c791a516fa071c5bc418f82aa059c0c784b716f1063e0c7818183020c8c0aa8170831f05540b3818f153e2b941ae869f159d06b63069212831f05540c7819386462dea0c7c18d064605545c093070e8618443b9871502aa2dac8d78b7d0b862a54026418d82aa05d60b38aec82ab05540ba818f031a059c57a84f11886116c3b48c1e831b063c0ba816715ce312c5fa83b122f2074c0c641918b6e3fd20c7c23902ce39b20aac17502aa314411c8c48831b02045364155831a0c9c0c68175189613340ba8a6d03a6059c57a81550eda1d0c9fe8c4f096a2364121418d82ce05d4573823915bd06060b3814c82eb0374262816701c605d40c08ac1159e0634572845b035e2b7a0c6cac1234a2b7c3788ae0830305d40c0818d182e396c3ba418d81c62fb20c0c61102ea038c0c08bdd031a14ac5f9418da34a2fbc34784cd14a106060ba83b1000a05dc3da894b11f206cc97a895c82ef037425581070dd505d60718167084e25641228c150c220bcc083800513fe4bd461e8c3b07620b0a0b8c0051381)) (q (ReplayFast.packedGroup 6 0x503c40d879b0e4604fc1fa84d9028a0d4c1ab862c827f1bf405b854506ae4d4412140f38a0a322a05ec03f099a08e4058931b0a7603cc0f0863d0eda1cd43a7813f048202f40408f5504e213cc27b842703464f0435240bd899a03cc058803f26361db43a1823909da13a405e81232266088209fc4cd263602c43b986870f1e078429d823901560d4c1a7814505e20d743a981cf010213ac27684e9027e109c0e490050495073e9be8475084e13c411040f3899a08e405584f5084e048c11084ef010203cc1a98145266903ce05584ef0102133411c84f5024608840e78427007e02c429d825906ba03cc8a482f1028a15d20d6c40b044d05fe18193588277512c69c875a817b13a412e84eb04f202f409d82710646098c01f821f007e183c13085b5035904ee0bf827309d609e405e82710c1e095c1918263099a0984013800506d604ec0f7417f84a613ac13c80bd04e2041c30786c904e20bcc0bf41af85e618443c7919702ff0c1c0b3c1d301610486130850926c23a3c17785b110da00fa05ec007066d01e60558442805700140e3401386be07ea007c0e7001e13c427b8468801f11248e681af234a53a400785e10bce1acc8ac8013008600ac104927700f200142ea80bd0792048425984af130e0914231926f02cd04867f990dd2072425c7118d77024102f6509898f13d20ec42578fe880f3469403c8463000a01544f089f5017a274203cc00513c227d432c89f2805712ac09a84c3098a00144578209070e01e4015817f079208fc1b5417fa07e0c6c776416f80aa26244fa868f133501e603c91b306d226ac12a817f00ba27840b789f482ff0f240bf425580321de48544079915e1fb49f08078801f039c224800f000a187c3128603026e130c2628673115e0c3c3f680790ed208fa128d4a70fe508fe1ae805c83770b942f5417f93661df4505400f801e17941c3402b80aa1e4c505400f800a08fc06e861f0bfe039c0378013234a0824a7484c30006210c015800f24ee19cc09a813706e606bc2f5865f288205fc2d481bb1366286c7ed898e837700140dd83c91dd60c6c6f18e6520063db47e0826d257d06ee4c489ad037627e211fc0e700de003c2bb41af899a08fc12a91a529d2520c073867304a249dc14385e5089214cc09b91b3224a130c04094b9000a1fb484281af207601520d7c5012076001419781af13d1095611f862484a308fc073844900de003c00a8625098a03e4128423f8bce1acc93b8286801300241c9823f256a534a03cc00500f21fb2128c0050fda26ac03cc07911ca017201bc03703cd06ae191828282cf059c844419f864607d2093c27103a609ca055c0ab09ee049c055803f016214ec3068295099a067c09184eb055208e20cfc0ab033e133427c8254824f02ac27b84cd27ae049c27c8181879a117a093c0ab099a067c27b82510692311c4a1806d05aa18142d684eb066102ae0cf84cd024e02ac12f82808157067c05580b1281a090c29c81aa815713340558127039200fc09fc0b11cc24fe49ac412781560a540cf8357099a0be409f835503920514058826509de02040c0803f14be0204164826f024e0a72132c19f0156133412ac8b704a902ae0cf8265000a02aa132c2950659067e12b819f1ad645eca65819f84ae00fc2668265033e02c429d8e61075e212a0cfc265052a133412b82a70482001c1b7819f287e0cac040833d06650cae275832a867b00fc264850508124e1419bc00503dd099614a8357065a001c19980b10482095c01f84ed0102141431885b10c5e1e6c39f8ef1039209941434333800a0872196c4ed0102133427b931b0f1e1c441e280b128164d62194c323038d0a5614a8329016213c4279847f04ae077c6c9803e865700fc05885ed0b62077c3ab4329899a0b544ca82d505b613342cb917a852b13d414a84cd06dd0c9e00281bc843f02c4306876d0ee61d0c38a821f04f22a54058421f8162183431e879b09d6020428287630c5e4dac0f7412386e60f1498d84f909ee0dcc19281230966087a192c4eb05910aa609193930101087e3b98739237640d415441c386ba269201fc03f043e001419181c3000e248201bc0371d3502c601b80b0815700dc0554027806e009a057c037015d009601b802480ef00dc03b4085806e0212154c037055108de01b8236864300dc37c431f806e0d6218ac0370d7d0c4e01b87d6862300dc2294309806e2512121c03704850bf601b88d685df00dc48642eb806e50ca173c037112d0b7e01b85fc82e700dc0b942d9806e4d5a167c037291d088e01b8222859700dc2e541df806e077a164c03723390b1e01b94ce858700dca114157806e055a15ec0371cfd0ad601b889a856700dc47642a3806e219a14ec03717d10a6e01b8c38852300dc596428f806e30a2142c03715b50a0e01b8b1484ff00dc5c6427d806e2e8213cc037176109ce01b8a4c84e300dc55e426f806e2ef2131c03716b1098601b8bda84bb00dc5e5425b806e240a129c0371279093e01b896a847700dc4bf4239806e2aaa113c037152d088601b8acc843f00dc5cf421d806e284210dc0370fed086601b87f0842f00dc52e4215806e2a22108c03714ed082e01b8a40840b00dc6314203806e2d220fdc037165107d601b893683e700dc4dc41ef806e277a0f5c03714cd07a601b89fc83cf) (q (ReplayFast.packedGroup 6 0x4744466815d02ff127428e92e8827713dc0c040cd84ae12fc22394c50176076427b88ba80bf00fc19080cd016214ec306813b000e02f498387890f1e1d3c89e825900be05d209dc0b10a7618343b687890e861d3c89e813b017a4bfc19440cd864202c401f853b0c1a009c13383390eda1e243c786270e861d3c31f913d232e1a242da944b23ce090409d80bd033e4bfc0bf8259020e0c1c0ea81cb05160d5c1a98145052605b47b7818506ee0334151824708661772145c60d06d504ee17c813a84ff0884003832684fb0bcc181861106461e3c10582c7232e3fda13bc323058d09ce308936684d309e4083825284b317e4178813a84ab109c22d814e83cb02c48bc81e5041e03f20f2cd93007e552c0f284b5048508b693188ab045a174c2f541e585d60792111c239044629a406042198106086210fc9a10646271210cc5270fd90366306833903ce036410c823906b6189c31e86e50f3639142f8921505ee1e1c12a421989e6087a085c21909f2042a0e7c1cf084d086608e84f509f208641348273000e0d6c12c4273809a09fc307869484d308640a384f903f6183c161921484b348543078326843313d408e85050432001c199421989ea086408e402b800e00aa10cc5050789055e3ac8242828f13ec10c84f50162051c013812509f204740ab82bd0c1a0bcc8a983f5280a4114121421989ea13e416f414789f2051a0e7c1cf029d051e27d84f5016208648da93c1050a0b3c11092510e261d0c0a3905f03b9087e001821e84470d7411c421989ea009c108821909f611541394219804e086427d82728433009c08e84f9042e084410c8505075a46c210cc4f9004e1f720e2c60f1c8d051e05880070442047423a84fb04e2001c213822109722462090d39109ea09a403f8124812311e4963407d8a7618343c7932307ee203c137405f8ea611e414d934700b9009e27a811d0162183402f802700fa095c33183530c0a0d5c055844f040a16c4269407d89f6017c058803f00fa133405592e7017a02441fb8218812314ec306825880fb00fc27d802700be081413083f7016214ec30681470bf60bc485b83510e560d5c3d09460804f13ec02f8027007e01f412e936f051d01f601f80b10a76183487d826f21f6175423c81210f361d543b793992895009e05885d500be183412b866300fe0d4c01382f906ae024405e84d326e5017e03e814505160714102805f000a087416884fb04ba088c01f809106fd088e15e84d680bf0a2c0e28205028a09fc27d8277017a13e40588007043a0974111824508ea017c3768761007e0e8415d4277a6e6071614581450162183413b80bd038a00fc29d84fb007e0bcc0a390fb0b6a490c137414784c20fdc0a3829a838b09dc05e827d28de16c40e2427d816218341ab937c84ef0a2c0a2807d05f209dc19d8091088d09de27d803f04fa1e6c392925704ee09ba13ec505262633c4001827c8517051426684fb0516098c1ae8a5f04dd0a2e26680ab051600fc03c946f017a16c49b981c59c9e0712145c0b1015614ec13b87290e461d3c0e28f5527da02f213bc3f70c664cdc147425993b60d4a10cc32304c50856239848c804313cc0108c33000e090c0588025043209dc10a810911b213d41c3874704760ac412c4277848608f40584219824e09c417986ca804302c413b800502920864133860d04860dcc01042778006090c058802501fa23643a386cf000a03f48a381dc810b0ec405840258906021400384f109ea0e1c158838306ae150c1848277212a485427f8025020e13cc9f1825284ef13c404282b5070e0b742bb84f109ea02140038c33044206cc1c3930702a20ac40fd828b02d209da145c085000e13c484a8ec484ef0c4c0b38276810b13c427a800309060014042825a84cb128402e425f9c8e017212cc6bd051507be468803e83cb07bc0f281dd297e096a124d3d708dd08be1918b8e84130ebc05840d981b20822012c0bd03ce07842798271045e02c40128535029a13c42558221059e4b0c38987430e0a2f241fa83f712425014a8c8242804b02c405e84f3004a09c422483af083d08be05e84f304e2079c0f0814f08ae430c2788271075a0882060c0bd0f1e1c4411780b10492009413884f1075e088420f84490a6a03040a6424b829e16c406c85b7049509560a79281251616c406c824b848607fc078424989e608be11781031cfa109a117c1e1084e068c31e873504e208bc22a852c845f05d4213828527824e5a040c4e7010107fe200808082b3056404041bf880602020d6c4e101010536274808080b3001c02c413f837e07fa08ac00704910436086822e81e7099c18f40bd81e6053c08a85b1027e02f4055946e827f089c09f808109d24c6c31e879b01e6053c266823906b6109c91e8284827f03cc0a784cd263608e41ad934305090456079814f099a08e40a680b081e74c6c05885d50eda03cc01f80d9022903ce98d876d01e602c420884ed04e103ce98d8789244e04fc01f80f3004e090412b9471044d03ce09f80f3007d04fe98d876d10d202c2079c0f3084e13c4040931b0162088423a863d027e06b2079c081263603cc282803f0c7a1e6c72f8243049616c43cc424ba63621b434a8226835b1e6c0d6421f829e109c081845b263645f41424209807e23a411341cf88b209c209fc257004e) (ReplayFast.packedGroup 6 0xc5418886708057090c0148013099a03f405885390aa21cf4002807303ba3cac0ba4029a356004a013c0c50a35004e0578013050a009c00990950056175431e876103ce012c0ee82b7044200a441885df004a0952025c0290096001c00982850442015c012883080af004c142802b0baa088484a84272782051c31e85090f1607843cd862b039e02fc125404b8026001c110828508e600ac2ea8027044e02c406c8271095e2462013c0290026000c05e401380ae004c02581a101ee07ea009c027007e184431e8761002600ac26f805e804f00a4009834d00bd004e009804b0c22084423d80268027059c02580130c2200ac038824503660a743ba878f0c7a1cac8cb879b235e3a3c9b08243007e16c42a282f3060e021407883f5226207fa042c013260e1c140a8804b060600ac079808d058245ac13a4071802601c40e084730096089412786110eea18f4390879b00ef142447840718c22041c9b3404b805201c461980570c2218f43cd8077005230cc01585d5004200141c3838304360b5c1ab8365023e012a03bc30300ed01c6014802500e200a401281ae80e3085c41881ea80af18440158789244e18f43cd835f0322102ca38875b0245009e0098303042e0c4c46381ea8027004c0148c33004d012e3ad803e804f004c01384f50c220c0c002821d03e654b40394013828e012c27a80b10eb2090c308876d0e863bc42a88555007e17e41d881df03f6004c06680b6809713d405881d3042e1964108402b800a00ac0148543009600a401584cd015e06f405880fd010a015a025c0af005200ac2668347004a04340ee402b805602bc0a7402b80e200ac02582050c1e1dcc38a82d9118e0a6a015c4fb005502be0018028809713cc015c0ff005230cc038860f04c21dcc38a86270d9e00a40ad814f075a00ac10180b10212015c17a80251d2500ae0a3823b015e0a6a014c04b064200ac0858029009a0c0c096402b864600a613f8029005608e2014c0c100520014003883103d100a606080070c1e00a409486270dca00140f98ff5242603ec89b4129820a46cc060c60f0216030427f81c481ef1964058402981ee04a4014810b025b0b1c418805c805300fc09485b501ee183c0258007038e04b40148879041504b62da8ff5050504a607b81290c1e2422094c5b5007d048e01f80fb8482157412140b783fe151407885ad0b620904447404b816e4d6407d80b700961b5c142404b864602c405b823900960a0c07d90950c7a1e243cd9227058626548b0824102460804a8a81ee824702c40e481d310fe082a025c0b70472012c058814704f9043607e827281f7021407bc0b726b1033634a8244816f001c00282e7000e00140e381bd0c1e18f439a879b09e6455c1a38665043902be0838214815712e43ca409d87ea394c0ff4097a2ea4942048d2510ef6449a046c279011a09a43f3408f84ba0b2caa4407f841249f203ec1ab044d01ee287805480bf012c91d804b0fb60e1c025c0290096017c0a6807900fa001c19980ab25ce051417c814d016200fc013807f00f6041418781c9020605ca03dc0b10a76183403d933f00ba02bc2848473118e1e9c38687190c6e0c74252407f807e02c401381b303ea070403f8675020a395203fc1c902a6040c129407d8162012c01f853b0c1a02f43c7807d08e2356203ec04b0052017c0a68079078a009c05e819f016218343b987390c4e1a2405e807d011e518c0d184ff00fe4d62047c60d0f1e1c443f5804c80ff04b40b68145010101f625c935880f305d402fc05f028a012c01f8029015601e41e8824100fa07f413180ab07a2090405881fd0bea097427881df1b2501f601484f30162183402f8145009600fc055807907a2090429d866700fa0af49a4407d88f2132c12f407b8366013499f824480f302c4025803f017a01e429d860d0f1e356423a935880f302f4058804b007e14ec27880910246017202fc04b007e00a405580b125ce0d4c05e824100be13dc03e405f8052009c05880ab25ce02f4306878f0e2209dc48b9358809700a40558f8f004e01e412b80b7088e0d4c30386030602012c02f807b017206540ac807f09023e6c09c407f91760ae416a83b880f751bc7c787f30a22023c1a4405f84ae0a0403d8c4705b602740d6404b805202ac223830128de16c40138079017a02dc7c7804b00f6078a025c1050c060bc430381c901ee137418384f1037e1b1c15e8cb48053025c01493d7004e017c12b807f0162033496588bb0392012c240866f073a055a066c0970052009c02f80cd04ae22dc236924903b20c0403d819b0252172204bc029004e017c0668257188e0d240ec82a1298a066c97080f7027100a6013805f04ae02dca37834f06a6168418080290692457404b80b9057e06b204bcc470692474407d807f02b900a612b834f05fe0c0405b835300fe023c0868159013a025c014409d813a005415c410d84ae0d3c180946f016e0d4c08682bf22ba07fc45d408f84ae0d3c1808353011e02da066c25700fe033430283010b5a06041a9817f0276023e05c808f057e06fc337417f84ae18142d482ff05f201fc623834901f647448ae81cb02bb0bb40ae817e839702e416981d103e105fe30280fb0692095c2d6810d05da05fc0ac418184ae033430285a90b5a01fc9eb92cf021a05d409d8c470692)))) (q (q (ReplayFast.packedGroup 6 0x643398111017202b200cc03f002646cc00c86250266011a01fc013008600fc00c80450c3e108c0618c8705f20c2c8d9804f008646d400c869d0006001c3ea85b9037203a404983d101760abc0dd8248808b10a4021c013008600648d98045008e04dc3124045a36604cc0224047807e006400182ab008e344418d8eeb07c23bf2023c01900060aac068404380260064643801305f2006400184671156469403682cd045900fe00982f92a0e184c1ea402b8026160c1ea401980260be40018007000a0c2c00c80470056057c8da804b24de064c021803f0125012e00980190c41011e00c8045a36604c46b080f480570064015814100320be418591b3009e000c0039159117d00ae009802b2366000c00c805905f20c2c02782ab000e01148ac920901724f5c31080130006184c28d83d51112554424d83df047e42b2022c0190281010e05d8650807f46cc8da82f90d3a03e410680190616001c8b4803f0a92050201fc0130c264a42015c01302be006417c830b000e390c02983b7034e17fc30986fd22d210a423b92910bd9006600982f9061646cc30d801900060aac7fc84c3026e04cc015803f008641ac1f080450636541c76c4045aa0e40a2021c01300060aac17c830b2366186c00c813702663fe4261802b007e034c0218eaf1ed640a418c901b022a46a4805903106f60992021c2f906160014001831b062e3a8476c8ec927ae04548d484691d823b7c216828d030e11049058d9c807f331c18d8d168057004c8d98133026e186c17c830b000a000c15580070056010c18d8319008a0f746748d15022a00fc68940458026186c8d981370266000c17c82ab0056010c18d830b000a001c02281152a0e403401f8f6c808b034caa8404385f20c2c00182ab008600cc1ee80452a0e5542022c2f90616000c15581152a0e3a8c7618ee51d620a3473885d50491010e0028003000e32ec65f8317198a0454661803f86f61de2015c0130c360f641f3802b2a0e3322015c0130c360c6ca838d188033125472140158026189400984f702be006401f85890c42180400a802b0776125c1dc8f5d028500fe8b4801300321884300802b092e13e427b8143016600f445340198026057c0ba84f101ba006401f8913008e011400980dd00ba05d427884f70a0212cc021861d07aa0cd45c74043802603742338043222d011e009815f064600144d04045a72a109a021c45508b62d5a01fc0130032037401f861d000a004c0af860d02ea1e24391816f08f2143c9a184d506ae26ac0a2835105e24114135403f8026459c00cc01302be13c427b85890b0e18842ff8043007e0f5400c403f80261834278815f02ea13dc1ab92cf007e0ebc9be93431769010e00980dd00860114308832300ba2d444418b84808b109c57b8ad301de178a021c22f15e5006600986210bfe13c42c484f708ce161c0af81750c1a1e2489e80192a9600fc02a85b1269d0066009858702be03741d383af15ae08d400c805d153212145a9401980320f6c5f5403f82ea18343c487230b66212caa585a70bee01ec2ca402b89e213e427b802b007e004c31292b30d8602cc1198235050d00fe0098e4b08cd00ae27884f7093213e400a802b00263d4c06e8625007e0a1c0af8c4c807f179c170402b89e2126427c802b0026057c00986210c26180c0ba89130c4a0374361920901724f5c08982bf06a2086201bc0830a4d00ae0098dd70026005401486130d864a6402240298c42004a00ac4f109ee00540158499008645c4014402b808e1612014c013002a0144027804915ae0a1c23385e70c3a08a2010d16f002700ac009805f004200a40ba4021804202c430682228053004c010805f0a5e143c23c802900ae01e401b80b1033e0bcc0e9860d0eda1e3c0458799269205848a78151232e0fd42d8803f0a6e0c1c2d7816908d500a6010805f0a5e0ce4161804b0052550c0cf405f802600840028007235a07cc17e817503d2550c12d4057804201f2014c479044e078428782fa8043004c27880290096008402b8285051e184434a40578042012c15e80570052017c308952a80bf109c12a84b32985008602582bd0042015c0148203044e0684148845b096614a439c8774809705d4009402b89f2004a010c05f0096008443685b1005202f4308802b0025017e01f8029009602f402b80710566017a038c611002616d4015404b80e200a498d80b100ae051c03982cb00ea015c014931b028e1e44025829a80e718f43cd81eb127e0842025c0292636015c03f8073009501fe014931b0162084403ac08f049d01ce014931b00ea01cc3b481c080eb1da40f5407380524c6c03f4057802613dc014854300ad012e137876904b90086014804b0042090c01f931b002616fc015c3250f31008601585430041012e025807189ee004a025c01309e201cc02583d70b160b2c233824322060f2414d85b70b81012e025854b002611f480480b1074e090c932874300524c6c3b6404b802613c403883ff037e244c15e804b099a0b2c2e6404b802613e4278807107fe06fc48982bd0d52005412180a100e60b2c880804b1c6501ce2a1802a80e301c41ff82430052004c23384f9016214e40f2870b075e049a038cc330055015e00281dd03d2087417586110ed1012e1e48236805700ac0108029048602c4002807500e6) (ReplayFast.packedGroup 6 0x1bc01d809506960fea00dc01309f60e0c1c382a101ba006c02080e5026e05f4a77810e8037004c0078383070e13ec01184830066489415082e900320edc0b1837323ae006c642800500730524937800b007d00ce008800f09f6010c2338383070e008c00c83b70026022402192f5041e0ac40b1801f0c2203741b98e870266011c02480390066012c6e38fb31eca021c0e986b11971012e356950d030e3bea01ccd79195a341c6668cf3030e00e495e826d1a5e1aac18d8d1c80930dcc1f3804925b632c448f8c9c8093194c3488049105633da024c1a923c2060c6674047803e0dcc01f8047194e34046ad8ced0072061c29292bd0af6074c4234047808e00c40168dd2808f035c1f080690c921a4402383d51f31011ea8694991dbd00fe6ab8f9d1dba018c7f3401180220e0c08c80ce8047038404f80110092033a007c4fb001e004c06e84ab0032120c1c1854306ae047400289e124de1e544f9400f899a004c001800f0b1207b400c83b709060e0c1c382e30bce008c090812506ca04740758913000a49bc01f850f03f100fe009801f01ba04dc09a8565060a1d7a01dd2772835008e009800f070e0e0c15084830b12469448d83710336001400c800303da0edc00f861124de41a43c881cc801f004c30f8603292e0e0c1c382a105c60934009848307060e1c266861f0bfe0b8c0118543234a2ae400181ed001e343400c926f076e0dcc09c8119013e011c0a54023824a0d9412880ca801f004c1c382e30706150c266861f0c06525c06e9277026e003ca7783bd10464e7a00fc013000600642418427007e150c00f8abf15b200dc569401f8026000c2418427004600fc2a1809925ea006406e84ab0076007c5568091156d007e00980030906109c01d803f25ea006406e84ab0096007c565404b8026120c001842708aa004c0018483084e00ec01f92f500320374255850910e214a404b8ac6807f0014009803b0032008c06e84ab0006265c4cd8999134249443898743007e4694a8c89a2807f004c00c80031332120c2138037029100ee01180030032075c878402389f6008c001803f009600ec57b404ba34a004a01dc013007e4bd4011803b000600644218ad3158a28b44d082b710621ac4012845b084d00ee00985d500460374255800315a6010c213845b0076269436a879306ae0632022c005133500fe011800300322b14009802300062b4c48e8af3079200fc009847301ba12ac2848ed70e361c7438787250e6e122c2cd81028087120c009403b95a62bdc3f78a928047008c2a180130006120c213803b0762040c00180051336004c28080dd09564b0c386871908ea4be4055403b8026008c001803b007f120c213403b802600640018abf0c1a037425591a5158e133451381a51332162403040238026000c2418427004600dc009800300322afc22d80dd095615c201bc01308b6037425583b10d361eea011c0130006120c213801901ba12ac56c8acb08e60ec424489070e1a248489e802302064d3c04e83948047004c0018483084e006456583b1004603742558ad908e6122438987490dee1d0c2c68afd041e0f2429c919b07da0fbc2ad855f0aa6141c285845d00620a6401a4023802600640018acb15b2037425591a3003f54bc57e401d818e347200cc0e30025002e22d8066800700fc009800302be002c6b0812b000a011400c8023008600741ea801f026600eca1f84fb085a00da01dc00307aa010c01180450426004c0018045003a002c0ce815f000a00641ea8007007649ba01bc0450032001c741803711ee51cc47a40438026057c0058043253604ba021c01300060f4c0af800b000a011400c819d076e00ec009815f014d00ee011803a8007004c0af800b000600140228019000e4694011801d033a536c466804300964b541db803b820600ec0d8404b800600140228019000e3e240b290ad216214944e140438026002c00e819d234a057c0018019000e2334002877924de3e1401d8102803b0074005c007000a002c01182a507a2012c0228019027233ac08d80431d3e03141448027053e0ab43ae8f931efa3e5c0c58f0701aa111432d80351f1600cc96a8f88809f27cc41882448017002c025c04b0956008c0a0404b80260064003800502be000c02280230272041408d804b13e61f9c122404b800e012c3d3868d00b9012e02681a311e9002e022800a808f065c1de4043800e019201fc003007d006602280130046000c7fc8613098a00641b4800502be001c27983b724de42bc6a283e307aa42a201fc01906d100ee003850f0a0a27ca011c0070046039c01f4023800e49dc0119419023619cc01d817c8047001c011803f8ce614c40374037800600641b4800702023a0c00288fa804702e4011889529c60532011c013007e057c00380030a6a008c01b8245000a016425789f2806f000c00c8369000e00da011c03f00d602e405a813d025e008c580403f802602e405d803f02be186c09b84c5112a010c1868013098a04dc003813502be49dc001801906d2181c05191bf008a3a0c4448813000a23dc47a88fb094251ca022c0190006001c04140438026225400381350c3649dc05c82070d72541c96a860701460204218800300320da40038889254e133c00289ab24de3cea01fd4ab00250066001800705f246d4021830b2366)) (q (ReplayFast.packedGroup 6 0x9e013802f084e01bc1918070805f009c224845b00b60f242598509006200d40178377008e0c5c18c85390abe4cc42544035a35221ea018c3d51f4d00be1ea800c8003018c009800302aa000403b802780ea0c8c011c03b08b6014a000c003002611240aa8063074e01cc1e9820f1f4e036c00080272176061401181db1aca00bc118822b220e3fcc81c843700620a5c01a4027841e004c03183a702aa0f4c00180731f4e000473a8023807a4422000d09706f600048858027220e1494029804500464994475873c804f009c2e84001a12e112421c953d0046013c2928001220e46a485d407380e601b203bc3d9079201b203ac42708b62bf2007c06d00c20ec400740738966109c037832300a601c611e804480df0c8c011406d80a2015402d860b00c1006e257801a80c301441918ad280b701441918ad8801300240064017a1d239e486e908f1f3e385c02d843502d6005a010c021006601848b4403980720142025c04d07620eb4025400b8016087a035c00b04d50026005800880d3002c3f64067801626aa032c00b0135004e725801280c74acc00940618c3a004a02fc4c500250176312801280b3184c00940578b12004a029c00b170d0146005805c809b002c026404f8016217a025c00b16a101260058932808f002c5c9404580162e12021c00b154901060058aa2807f002c5c7403b80162e62019c5870025008e0058b8a803b130c00940078006008c0198323003a0d7401d8007084d00ee55f941d1349007601183230006007201cc00511c900ce005801300460014001832300660d744cd84af134a1fb42628ff90c26268c1ea80388067008c1918003007600fc0208ad9095e00ca020c0230646000c1ae803f008212bc02a8ad307621bba020c00300460c8c1ae803f1e0654a4579403fa5ea004a01dc01300460c8c00191a50b1218940c484ab084e0d744d28ad3014a015201cc3c921fd00ce57b8afd15b20ec4048402d800a254a011c00b004600cc016805c8047004c00580330986013426284ab0006184c01193210fd9008e005805d08e6008a019c01322ca0054005804d001600ec01c8033000601741ea90ff07922a94179803f2236174496782ad019100fe0058b9900ba11cc2de85b5007e4324020904b063651cc8f18b870a1e0532020c00b06d204fca8e403f993218a41b08319062e0d7c97c91171df2412c38d8d61033a191c355876f1eb2538c744907b036a03b4954403b801600e40198005138e05240db85b72096446c18d83171df243240cd92b88073002c02e84af002a013201bc0130016000c19f87ec8067002c00980050006469402e802d1c9600cc25984af0fda13c40264033801601744e383c921fe0f4c00a877921d100b6009800b0956130c262804d08e600b45c280238046142491c402d88e60ec492887130e1a1bdc893800b00462e1a012c61f0025007e1e4858d2211007627b801f003a13c40128aaf00aa1e145694025884e009422a8005132d00962138769000a216a00ec4f10026007c2618e4b01de119c213801d0016017456c805506ba54a200fc0130b86004c8d280130c26130c7fc842708ce03bc022801d89663264a2940078022001c00280031331001e009800f000e062426292b30037002c026832315962b1c56283c9251614e494e4019864605c2008c00b06460132007c00b009a000c9b2400b805a004400e800f076200dc009800b003e03742558971185e00949bc400f802200cc00c800f005a30cc00d8039003d00760078c33005a006400d801f003a00dc01ccc0b14b61a3c6024037802200ce00d801f0c22116c01980df002100ce3368054803b004400e8013003e0374255803305e61c5a019c013005a006400d800b01ba12ac01b89770066063a01bc0130036002c06e84ab08b600dc4b68871129d00760098011001e30cc00d800b003e03742558003003a19842be80338e261c343a187190c2a49944a7401d802605dc00f40118026003c021820f0032091400880dd09560072016c543001d009623980230e19007641886eb07623082007c0130036007c3088483000a003c4f98055003a1a2c0a4401d800a003c00d8003099a05ba007c013000a006400d801f01ba12ac00e800f13d221840a484cd13ce1a3c4c3400f803a0014005800f00261c34239801d01ba12ac011c719227a01da00ec013000a0064241801b003e03742558a0b00220914239848b0e1a15bc504400f8026007c06e84ab001d006e00992f5234a03fc00992f5003e184400c80050036007422d80370ed2278200ec013000a004497a80190906013a00dc013003e4bd4005800511fa00644f38107106227d2008c0250016007c00c8373048a041c0fb400fa4a24de41d888fc8017003c27d804308ce006c1c384fb058a010c8b1800f000a00440a4800b2752004c06e8003026607b48e8800502c6099c00e80871bce0c6c6d0401180260e1c00d916309f60b140088003000a058c00c80dd06e64bd4168823101123a1c09983d5077e1cec6b48d7b005a008c710402d87c238d4011c02d0095006e011801b070e0e0c019827b02f205ec09c819b26660d541de4033802603741c1801b004600cc099800f09f613d41c382d102c6001400c83b708ce0dcc01c403382fa04e405483fa8047004c1c3801b05ae0b441c180dd026e) (q (ReplayFast.packedGroup 4 0x1b2000c005000e00340048003001612dc00580010956142400883c9001d004600084ab0022319c22d81c280230004255800307621934191807480170004255800b0022008c01f83b10c9900462848861079254c4023400b80a61f440224007801a002400080050016001c255801100a2004c00a8053008a14e41d882f32aa5005602b93b70762012c1e0870f26f213ec0244013800212ac0018427008601042849198802300340048005000600441d88323084e1b5c02a835d01561e140818aae802300340048001000a12ac0018323084e2bcc56983c90a12003e4c6917f1dad0036002800b000e083c122804d003201340018011157e50444c6400b803a0002004c059000e00cc01240078002007400084ab0006002400392330071001602f80018002000c0108039001a002c02e802b0052001c1e48603000a005400484af0762437427983b6800b003401c83c9000a01a42598509220e00d428d90bb03320d44033400b80060004010800d0072002c1ea801e801b0014035400b8002000c01c84b3006d0026016804c800f001400540018002001c009800925ca000400380e700265392004c0b929c9000622480630026000c00080270a6a0174279802907aa005427a814d0c062b5c059800f046a006c08b800d00122fac032804b002d) (ReplayFast.packedGroup 0 0x2400680070002000c03080030762)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34568 : (runProg 6 (evenMask 217) (s34568,get4 s34568 0) p34568).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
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
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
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
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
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
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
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
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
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
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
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
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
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
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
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
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 30] [57] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6037 := (m.poolC false [5, 12] [57] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6097 := (m.poolC false [5, 54] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6569 := (m.poolC false [30, 33] [57] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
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
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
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
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h27 h28 h30 h36 h46 h52 h54 h63 h64 h76 h80 h91 h94 h100 h103 h107 h110 h114 h127 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u63 (R u57 (R u27 Z3031 27) 57) 63)
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s34568 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4219 u107 107),Z7567,(R u1 Z4 1)⟩,⟨Z950,(R Z5166 u114 114),Z950,Z950⟩,⟨Z1905,(R Z5774 u114 114),Z1905,Z1905⟩,⟨(R u121 Z2956 121),Z6991,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4548,Z7699,(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1124 u94 94) u118 118),Z5303,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u121 Z2128 121),Z6097,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3452,Z7154,Z3452,Z3452⟩⟩,⟨⟨(R u65 Z430 65),Z4918,Z7824,(R u65 Z430 65)⟩,⟨(R u121 Z1280 121),Z5412,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2402,Z6798,Z2402,Z2402⟩,⟨Z3672,(R Z7288 u52 52),Z3672,Z3672⟩⟩,⟨⟨(R u7 Z707 7),Z5057,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z5629,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨Z2665,(R Z6879 u52 52),Z2665,Z2665⟩,⟨Z3861,(R Z7438 u80 80),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4283,Z7601,(R u65 Z30 65)⟩,⟨(R u28 Z987 28),Z5187,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1951,(R (R Z5796 u107 107) u114 114),Z1951,Z1951⟩,⟨(R (R (R Z3120 u92 92) u122 122) u128 128),Z7017,(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R (R Z3120 u92 92) u122 122) u128 128)⟩⟩,⟨⟨Z298,(R Z4594 u107 107),Z7722,Z298⟩,⟨(R u71 Z1163 71),Z5345,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2207,(R Z6716 u80 80),Z2207,Z2207⟩,⟨Z3498,(R Z7194 u80 80),Z3498,Z3498⟩⟩,⟨⟨(R u76 Z482 76),Z4948,(R Z7849 u52 52),(R u76 Z482 76)⟩,⟨(R (R u27 Z1367 27) u59 59),(R Z5545 u114 114),(R (R u27 Z1367 27) u59 59),(R (R u27 Z1367 27) u59 59)⟩,⟨Z2459,Z6815,Z2459,Z2459⟩,⟨Z3722,Z7327,Z3722,Z3722⟩⟩,⟨⟨(R Z754 u80 80),(R Z5082 u114 114),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u65 Z1703 65),Z5650,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2757,Z6912,Z2757,Z2757⟩,⟨Z3885,(R Z7465 u80 80),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4414,Z7618,(R u65 Z62 65)⟩,⟨Z1023,Z5245,Z1023,Z1023⟩,⟨(R u7 Z1995 7),Z5820,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3341,Z7045,Z3341,Z3341⟩⟩,⟨⟨(R u71 Z327 71),(R Z4650 u114 114),Z7781,(R u71 Z327 71)⟩,⟨Z1205,Z5374,Z1205,Z1205⟩,⟨(R u76 Z2281 76),Z6752,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3546,Z7240,Z3546,Z3546⟩⟩,⟨⟨(R (R (R u76 Z597 76) u80 80) u92 92),Z5014,(R (R (R u76 Z597 76) u80 80) u92 92),(R (R (R u76 Z597 76) u80 80) u92 92)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5574 u114 114),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u57 Z2518 57),(R Z6837 u52 52),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3778,Z7365,Z3778,Z3778⟩⟩,⟨⟨(R u65 Z851 65),Z5119,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1764 u100 100) u114 114),Z5728,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R u63 Z2843 63),(R Z6937 u80 80),(R u63 Z2843 63),(R u63 Z2843 63)⟩,⟨Z4111,Z7494,Z4111,Z4111⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4458,Z7655,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1073,(R Z5278 u107 107),Z1073,Z1073⟩,⟨Z2054,Z5848,Z2054,Z2054⟩,⟨Z3390,Z7089,Z3390,Z3390⟩⟩,⟨⟨(R u71 Z363 71),(R Z4686 u114 114),(R Z7801 u52 52),(R u71 Z363 71)⟩,⟨Z1227,Z5392,Z1227,Z1227⟩,⟨(R u110 Z2330 110),Z6776,(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨Z3594,(R Z7270 u52 52),Z3594,Z3594⟩⟩,⟨⟨Z651,Z5034,Z651,Z651⟩,⟨(R u63 (R u27 Z1572 27) 63),(R Z5611 u114 114),(R u63 (R u27 Z1572 27) 63),(R u63 (R u27 Z1572 27) 63)⟩,⟨(R (R Z2638 u52 52) u59 59),Z6863,(R (R Z2638 u52 52) u59 59),(R (R Z2638 u52 52) u59 59)⟩,⟨Z3827,Z7396,Z3827,Z3827⟩⟩,⟨⟨Z895,(R Z5148 u107 107),Z895,Z895⟩,⟨(R u36 Z1825 36),(R (R Z5755 u107 107) u114 114),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2910,Z6963,Z2910,Z2910⟩,⟨(R Z4165 u114 114),(R Z7537 u52 52),(R Z4165 u114 114),(R Z4165 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4239,Z7579,(R u1 Z15 1)⟩,⟨(R Z967 u91 91),(R Z5172 u114 114),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R Z1921 u103 103),Z5779,(R Z1921 u103 103),(R Z1921 u103 103)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7004,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z269,Z4562,Z7705,Z269⟩,⟨Z1129,Z5310,Z1129,Z1129⟩,⟨(R Z2157 u46 46),Z6457,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3458,Z7163,Z3458,Z3458⟩⟩,⟨⟨(R Z461 u12 12),Z4927,(R Z7828 u52 52),(R Z461 u12 12)⟩,⟨Z1322,(R Z5512 u107 107),Z1322,Z1322⟩,⟨(R u63 Z2407 63),Z6802,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3682,(R Z7301 u80 80),Z3682,Z3682⟩⟩,⟨⟨(R u7 Z716 7),(R Z5064 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1659,Z5634,Z1659,Z1659⟩,⟨Z2710,(R Z6886 u80 80),Z2710,Z2710⟩,⟨Z3873,(R Z7453 u80 80),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4303,Z7605,(R u65 Z34 65)⟩,⟨Z1002,(R Z5199 u107 107),Z1002,Z1002⟩,⟨(R u110 Z1961 110),(R Z5800 u107 107),(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨(R u63 Z3231 63),Z7022,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4603 u107 107),Z7769,(R u7 Z306 7)⟩,⟨(R u71 Z1171 71),Z5349,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2214 u59 59),Z6724,(R Z2214 u59 59),(R Z2214 u59 59)⟩,⟨Z3506,Z7209,Z3506,Z3506⟩⟩,⟨⟨Z491,(R Z4973 u114 114),Z491,Z491⟩,⟨(R u28 (R u27 Z1399 27) 28),Z5549,(R u28 (R u27 Z1399 27) 28),(R u28 (R u27 Z1399 27) 28)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6821,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3738,Z7334,Z3738,Z3738⟩⟩,⟨⟨Z782,Z5086,Z782,Z782⟩,⟨(R u36 Z1715 36),(R Z5711 u114 114),(R u36 Z1715 36),(R u36 Z1715 36)⟩,⟨(R (R Z2767 u118 118) u125 125),Z6919,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,⟨Z4059,(R (R Z7472 u52 52) u80 80),Z4059,Z4059⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4431,Z7622,(R u65 Z66 65)⟩,⟨Z1046,Z5263,Z1046,Z1046⟩,⟨Z2030,(R Z5825 u114 114),Z2030,Z2030⟩,⟨Z3355,Z7062,Z3355,Z3355⟩⟩,⟨⟨Z334,Z4658,Z7787,Z334⟩,⟨Z1212,Z5378,Z1212,Z1212⟩,⟨Z2295,Z6757,Z2295,Z2295⟩,⟨Z3566,Z7257,Z3566,Z3566⟩⟩,⟨⟨Z609,Z5019,Z609,Z609⟩,⟨Z1485,Z5584,Z1485,Z1485⟩,⟨(R u121 Z2548 121),Z6850,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3784,Z7369,Z3784,Z3784⟩⟩,⟨⟨Z864,Z5123,Z864,Z864⟩,⟨(R u36 Z1773 36),Z5734,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2858,(R Z6942 u80 80),Z2858,Z2858⟩,⟨Z4123,Z7498,Z4123,Z4123⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4462,Z7659,(R Z162 u12 12)⟩,⟨Z1077,Z5288,Z1077,Z1077⟩,⟨(R (R Z2078 u100 100) u103 103),(R Z5855 u114 114),(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,⟨Z3418,(R Z7105 u52 52),Z3418,Z3418⟩⟩,⟨⟨(R u71 Z370 71),Z4716,Z7808,(R u71 Z370 71)⟩,⟨Z1231,(R Z5397 u114 114),Z1231,Z1231⟩,⟨(R u126 (R u110 Z2377 110) 126),(R Z6780 u80 80),(R u126 (R u110 Z2377 110) 126),(R u126 (R u110 Z2377 110) 126)⟩,⟨Z3619,Z7275,Z3619,Z3619⟩⟩,⟨⟨Z657,Z5039,Z657,Z657⟩,⟨(R (R Z1601 u91 91) u127 127),Z5615,(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨Z2647,(R Z6867 u52 52),Z2647,Z2647⟩,⟨Z3831,(R Z7414 u80 80),Z3831,Z3831⟩⟩,⟨⟨Z907,Z5152,Z907,Z907⟩,⟨(R u36 Z1833 36),(R Z5759 u107 107),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R (R Z2925 u118 118) u128 128),Z6967,(R (R Z2925 u118 118) u128 128),(R (R Z2925 u118 118) u128 128)⟩,⟨Z4172,Z7542,Z4172,Z4172⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4259,Z7583,(R u65 Z21 65)⟩,⟨(R u28 Z972 28),Z5176,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1928,Z5784,Z1928,Z1928⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7009,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z287,Z4571,(R Z7710 u52 52),Z287⟩,⟨(R u7 Z1141 7),Z5333,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2171,Z6581,Z2171,Z2171⟩,⟨Z3472,(R Z7172 u52 52),Z3472,Z3472⟩⟩,⟨⟨(R u76 Z469 76),Z4933,Z7833,(R u76 Z469 76)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z5517,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨(R u63 Z2415 63),Z6806,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3710,Z7307,Z3710,Z3710⟩⟩,⟨⟨(R u7 Z723 7),Z5069,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1680,(R Z5639 u114 114),Z1680,Z1680⟩,⟨(R (R Z2718 u100 100) u114 114),Z6897,(R (R Z2718 u100 100) u114 114),(R (R Z2718 u100 100) u114 114)⟩,⟨Z3877,(R Z7457 u80 80),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4370,Z7609,(R u1 Z38 1)⟩,⟨Z1009,Z5204,Z1009,Z1009⟩,⟨(R Z1973 u118 118),(R (R Z5805 u107 107) u114 114),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7026,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4615 u107 107),Z7773,(R u7 Z316 7)⟩,⟨Z1182,Z5365,Z1182,Z1182⟩,⟨Z2245,(R Z6729 u52 52),Z2245,Z2245⟩,⟨Z3522,Z7220,Z3522,Z3522⟩⟩,⟨⟨(R u76 Z574 76),Z4984,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u28 Z1407 28),Z5562,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R u110 Z2481 110),(R Z6827 u52 52),(R u110 Z2481 110),(R u110 Z2481 110)⟩,⟨Z3757,Z7342,Z3757,Z3757⟩⟩,⟨⟨(R u1 Z817 1),Z5108,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u36 Z1726 36),Z5715,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2825,Z6926,Z2825,Z2825⟩,⟨Z4083,(R Z7478 u80 80),Z4083,Z4083⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4443,Z7626,(R u65 Z70 65)⟩,⟨Z1051,Z5269,Z1051,Z1051⟩,⟨(R u36 Z2035 36),Z5835,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z3375,(R Z7071 u80 80),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z338 7),Z4666,Z7791,(R u7 Z338 7)⟩,⟨Z1219,(R Z5383 u107 107),Z1219,Z1219⟩,⟨Z2313,(R Z6762 u52 52),Z2313,Z2313⟩,⟨Z3574,Z7261,Z3574,Z3574⟩⟩,⟨⟨Z625,(R Z5024 u107 107),Z625,Z625⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5602 u114 114),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R (R Z2582 u52 52) u54 54),(R Z6854 u52 52),(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,⟨Z3791,Z7380,Z3791,Z3791⟩⟩,⟨⟨Z879,(R Z5139 u107 107),Z879,Z879⟩,⟨(R (R (R Z1813 u100 100) u103 103) u107 107),(R Z5740 u114 114),(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R (R Z1813 u100 100) u103 103) u107 107)⟩,⟨(R (R Z2876 u103 103) u127 127),Z6946,(R (R Z2876 u103 103) u127 127),(R (R Z2876 u103 103) u127 127)⟩,⟨Z4138,Z7516,Z4138,Z4138⟩⟩⟩,⟨⟨⟨Z194,(R Z4518 u107 107),(R Z7671 u52 52),Z194⟩,⟨(R (R Z1098 u30 30) u54 54),Z5293,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2083,Z5863,Z2083,Z2083⟩,⟨Z3430,Z7139,Z3430,Z3430⟩⟩,⟨⟨(R u1 Z405 1),Z4905,(R Z7813 u52 52),(R u1 Z405 1)⟩,⟨Z1235,Z5401,Z1235,Z1235⟩,⟨(R u126 (R u110 Z2386 110) 126),(R Z6787 u80 80),(R u126 (R u110 Z2386 110) 126),(R u126 (R u110 Z2386 110) 126)⟩,⟨Z3644,Z7279,Z3644,Z3644⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5044 u114 114),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1605 u91 91) u127 127),(R Z5620 u107 107),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨Z2656,Z6871,Z2656,Z2656⟩,⟨Z3837,(R Z7418 u80 80),Z3837,Z3837⟩⟩,⟨⟨(R Z914 u114 114),(R Z5157 u107 107),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R (R u36 Z1843 36) u52 52),Z5764,(R (R u36 Z1843 36) u52 52),(R (R u36 Z1843 36) u52 52)⟩,⟨(R (R Z2930 u118 118) u128 128),Z6973,(R (R Z2930 u118 118) u128 128),(R (R Z2930 u118 118) u128 128)⟩,⟨Z4181,Z7546,Z4181,Z4181⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4275,Z7587,(R u65 Z26 65)⟩,⟨(R u28 Z978 28),(R Z5181 u114 114),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R Z1946 u46 46),(R Z5791 u107 107),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R (R (R Z3092 u52 52) u59 59) u64 64),Z7013,(R (R (R Z3092 u52 52) u59 59) u64 64),(R (R (R Z3092 u52 52) u59 59) u64 64)⟩⟩,⟨⟨Z293,Z4583,Z7718,Z293⟩,⟨(R u7 Z1148 7),Z5341,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2186 u122 122),Z6673,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3489,Z7182,Z3489,Z3489⟩⟩,⟨⟨(R u76 Z477 76),Z4944,(R Z7844 u52 52),(R u76 Z477 76)⟩,⟨(R u28 (R u27 Z1347 27) 28),(R Z5533 u107 107),(R u28 (R u27 Z1347 27) 28),(R u28 (R u27 Z1347 27) 28)⟩,⟨(R (R Z2451 u103 103) u127 127),Z6811,(R (R Z2451 u103 103) u127 127),(R (R Z2451 u103 103) u127 127)⟩,⟨Z3716,Z7323,Z3716,Z3716⟩⟩,⟨⟨(R u71 Z746 71),Z5078,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1695 65),Z5644,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6905,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3881,(R Z7461 u80 80),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4391,Z7614,(R u1 Z42 1)⟩,⟨(R Z1018 u92 92),Z5239,(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R u7 Z1987 7),(R Z5814 u107 107),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3326,Z7031,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z320 71),Z4635,Z7777,(R u71 Z320 71)⟩,⟨Z1197,Z5369,Z1197,Z1197⟩,⟨(R u36 Z2253 36),Z6748,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3531,(R Z7225 u52 52),Z3531,Z3531⟩⟩,⟨⟨(R (R (R u76 Z593 76) u80 80) u92 92),Z5005,(R (R (R u76 Z593 76) u80 80) u92 92),(R (R (R u76 Z593 76) u80 80) u92 92)⟩,⟨Z1447,Z5569,Z1447,Z1447⟩,⟨(R u57 Z2509 57),Z6833,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3762,(R Z7351 u52 52),Z3762,Z3762⟩⟩,⟨⟨(R u65 Z843 65),Z5113,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1760 u100 100),(R Z5721 u107 107),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2831,(R Z6930 u52 52),Z2831,Z2831⟩,⟨Z4095,(R (R Z7484 u52 52) u80 80),Z4095,Z4095⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4453,(R Z7632 u52 52),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1064,Z5273,Z1064,Z1064⟩,⟨Z2044,(R Z5841 u114 114),Z2044,Z2044⟩,⟨Z3384,(R Z7076 u80 80),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z342 7),(R Z4675 u114 114),(R Z7796 u52 52),(R u7 Z342 7)⟩,⟨Z1223,(R Z5387 u107 107),Z1223,Z1223⟩,⟨(R (R Z2320 u46 46) u61 61),Z6766,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3583,Z7265,Z3583,Z3583⟩⟩,⟨⟨Z641,Z5029,Z641,Z641⟩,⟨(R u27 Z1554 27),Z5606,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2632,Z6859,Z2632,Z2632⟩,⟨Z3806,Z7388,Z3806,Z3806⟩⟩,⟨⟨Z887,Z5143,Z887,Z887⟩,⟨(R u36 Z1819 36),Z5748,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6954,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,⟨Z4151,Z7531,Z4151,Z4151⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4530 u114 114),Z7677,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1103,(R Z5298 u114 114),Z1103,Z1103⟩,⟨(R u57 Z2095 57),Z5993,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3446,Z7148,Z3446,Z3446⟩⟩,⟨⟨(R u65 Z422 65),Z4913,Z7819,(R u65 Z422 65)⟩,⟨(R u121 Z1268 121),(R Z5406 u114 114),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u126 (R u110 Z2393 110) 126),(R Z6792 u80 80),(R u126 (R u110 Z2393 110) 126),(R u126 (R u110 Z2393 110) 126)⟩,⟨Z3658,Z7283,Z3658,Z3658⟩⟩,⟨⟨(R u110 Z687 110),Z5049,(R u110 Z687 110),(R u110 Z687 110)⟩,⟨Z1614,Z5625,Z1614,Z1614⟩,⟨Z2661,Z6875,Z2661,Z2661⟩,⟨Z3854,(R Z7425 u80 80),Z3854,Z3854⟩⟩,⟨⟨(R u27 Z922 27),(R Z5161 u107 107),(R u27 Z922 27),(R u27 Z922 27)⟩,⟨Z1893,Z5769,Z1893,Z1893⟩,⟨(R u57 Z2946 57),Z6979,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z4191,Z7556,Z4191,Z4191⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4223,Z7571,(R u1 Z5 1)⟩,⟨Z956,Z5168,Z956,Z956⟩,⟨Z1914,(R Z5775 u114 114),Z1914,Z1914⟩,⟨(R u121 Z2957 121),Z7001,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z247,(R Z4554 u107 107),Z7701,Z247⟩,⟨(R (R Z1126 u94 94) u118 118),Z5304,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2136,Z6269,Z2136,Z2136⟩,⟨Z3454,Z7158,Z3454,Z3454⟩⟩,⟨⟨(R u65 Z431 65),Z4919,(R Z7825 u52 52),(R u65 Z431 65)⟩,⟨Z1288,Z5413,Z1288,Z1288⟩,⟨Z2403,Z6799,Z2403,Z2403⟩,⟨Z3674,(R Z7294 u80 80),Z3674,Z3674⟩⟩,⟨⟨(R u7 Z710 7),Z5060,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),Z5630,(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128)⟩,⟨Z2697,(R Z6881 u52 52),Z2697,Z2697⟩,⟨Z3863,(R Z7440 u80 80),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4286,Z7602,(R u65 Z31 65)⟩,⟨Z997,Z5188,Z997,Z997⟩,⟨(R u110 Z1952 110),(R Z5797 u107 107),(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨(R (R Z3121 u92 92) u122 122),Z7018,(R (R Z3121 u92 92) u122 122),(R (R Z3121 u92 92) u122 122)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4595 u107 107),(R Z7728 u52 52),(R u7 Z302 7)⟩,⟨(R u71 Z1165 71),(R Z5346 u114 114),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2210 u59 59),Z6717,(R Z2210 u59 59),(R Z2210 u59 59)⟩,⟨Z3500,(R Z7195 u80 80),Z3500,Z3500⟩⟩,⟨⟨Z483,Z4950,(R Z7851 u52 52),Z483⟩,⟨(R u28 (R u27 Z1395 27) 28),Z5546,(R u28 (R u27 Z1395 27) 28),(R u28 (R u27 Z1395 27) 28)⟩,⟨Z2461,(R Z6816 u52 52),Z2461,Z2461⟩,⟨Z3733,Z7328,Z3733,Z3733⟩⟩,⟨⟨Z774,Z5083,Z774,Z774⟩,⟨(R u65 Z1704 65),(R Z5708 u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2761,Z6914,Z2761,Z2761⟩,⟨Z3886,(R (R Z7466 u52 52) u80 80),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4416,Z7619,(R u65 Z63 65)⟩,⟨Z1025,Z5258,Z1025,Z1025⟩,⟨(R u7 Z1996 7),Z5821,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3351,Z7047,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z328 71),(R Z4651 u114 114),Z7782,(R u71 Z328 71)⟩,⟨Z1207,Z5375,Z1207,Z1207⟩,⟨(R u76 Z2284 76),Z6753,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3547,Z7241,Z3547,Z3547⟩⟩,⟨⟨(R (R (R u76 Z598 76) u80 80) u92 92),(R Z5015 u114 114),(R (R (R u76 Z598 76) u80 80) u92 92),(R (R (R u76 Z598 76) u80 80) u92 92)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5575 u114 114),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u57 Z2521 57),Z6838,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3780,Z7366,Z3780,Z3780⟩⟩,⟨⟨(R u65 Z853 65),Z5120,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1765,Z5730,Z1765,Z1765⟩,⟨Z2848,(R Z6939 u80 80),Z2848,Z2848⟩,⟨Z4114,Z7495,Z4114,Z4114⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4459,Z7656,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1074,(R Z5280 u107 107),Z1074,Z1074⟩,⟨Z2070,Z5850,Z2070,Z2070⟩,⟨Z3412,(R Z7093 u52 52),Z3412,Z3412⟩⟩,⟨⟨(R u71 Z364 71),(R Z4687 u114 114),Z7803,(R u71 Z364 71)⟩,⟨Z1228,Z5393,Z1228,Z1228⟩,⟨Z2334,(R Z6777 u52 52),Z2334,Z2334⟩,⟨Z3595,Z7272,Z3595,Z3595⟩⟩,⟨⟨Z652,(R Z5036 u114 114),Z652,Z652⟩,⟨Z1581,Z5612,Z1581,Z1581⟩,⟨(R Z2639 u59 59),Z6864,(R Z2639 u59 59),(R Z2639 u59 59)⟩,⟨Z3828,(R Z7405 u80 80),Z3828,Z3828⟩⟩,⟨⟨Z901,Z5149,Z901,Z901⟩,⟨(R u36 Z1827 36),(R Z5756 u107 107),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2911,Z6964,Z2911,Z2911⟩,⟨(R Z4166 u114 114),Z7539,(R Z4166 u114 114),(R Z4166 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4243,Z7580,(R u1 Z18 1)⟩,⟨(R Z968 u91 91),Z5173,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R Z1923 u103 103),Z5780,(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7005,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z270,(R Z4566 u114 114),Z7706,Z270⟩,⟨(R u7 Z1132 7),Z5327,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2159 u46 46),Z6469,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3469,Z7164,Z3469,Z3469⟩⟩,⟨⟨(R Z462 u12 12),Z4929,Z7829,(R Z462 u12 12)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),Z5514,(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨Z2408,Z6803,Z2408,Z2408⟩,⟨Z3696,(R Z7302 u80 80),Z3696,Z3696⟩⟩,⟨⟨(R u7 Z719 7),Z5065,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1663 1),Z5635,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2713 u100 100) u114 114),Z6888,(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩,⟨Z3874,(R Z7454 u80 80),Z3874,Z3874⟩⟩⟩,⟨⟨⟨Z35,Z4306,Z7606,Z35⟩,⟨Z1003,Z5201,Z1003,Z1003⟩,⟨Z1963,(R (R Z5802 u107 107) u114 114),Z1963,Z1963⟩,⟨(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),Z7023,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4610 u107 107),Z7770,(R u7 Z308 7)⟩,⟨(R u71 Z1172 71),Z5350,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2242,Z6725,Z2242,Z2242⟩,⟨Z3517,(R Z7213 u52 52),Z3517,Z3517⟩⟩,⟨⟨Z493,Z4975,Z493,Z493⟩,⟨(R u28 (R u27 Z1401 27) 28),(R Z5552 u107 107),(R u28 (R u27 Z1401 27) 28),(R u28 (R u27 Z1401 27) 28)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6822,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3739,Z7337,Z3739,Z3739⟩⟩,⟨⟨(R Z783 u12 12),Z5102,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1720,Z5712,Z1720,Z1720⟩,⟨(R (R Z2769 u118 118) u125 125),Z6920,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,⟨Z4067,(R Z7474 u80 80),Z4067,Z4067⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4434 u107 107),Z7623,(R u65 Z67 65)⟩,⟨Z1047,Z5264,Z1047,Z1047⟩,⟨(R u36 Z2031 36),(R Z5826 u114 114),(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨Z3357,Z7064,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z335 7),Z4659,Z7788,(R u7 Z335 7)⟩,⟨Z1213,Z5379,Z1213,Z1213⟩,⟨Z2306,Z6758,Z2306,Z2306⟩,⟨Z3568,Z7258,Z3568,Z3568⟩⟩,⟨⟨Z620,(R Z5021 u107 107),Z620,Z620⟩,⟨Z1487,Z5598,Z1487,Z1487⟩,⟨(R u121 Z2550 121),Z6851,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3786,Z7371,Z3786,Z3786⟩⟩,⟨⟨Z873,Z5124,Z873,Z873⟩,⟨Z1777,Z5736,Z1777,Z1777⟩,⟨Z2864,(R Z6943 u80 80),Z2864,Z2864⟩,⟨Z4126,(R Z7499 u52 52),Z4126,Z4126⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4463,Z7661,(R u76 Z178 76)⟩,⟨Z1079,Z5289,Z1079,Z1079⟩,⟨(R (R Z2079 u100 100) u103 103),(R Z5857 u114 114),(R (R Z2079 u100 100) u103 103),(R (R Z2079 u100 100) u103 103)⟩,⟨Z3422,Z7112,Z3422,Z3422⟩⟩,⟨⟨(R u1 Z389 1),Z4722,Z7809,(R u1 Z389 1)⟩,⟨Z1232,Z5398,Z1232,Z1232⟩,⟨(R u126 (R u110 Z2380 110) 126),(R Z6784 u80 80),(R u126 (R u110 Z2380 110) 126),(R u126 (R u110 Z2380 110) 126)⟩,⟨Z3620,(R Z7276 u52 52),Z3620,Z3620⟩⟩,⟨⟨Z663,Z5040,Z663,Z663⟩,⟨(R (R Z1602 u91 91) u127 127),(R Z5617 u107 107),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨Z2649,Z6868,Z2649,Z2649⟩,⟨Z3832,(R Z7415 u80 80),Z3832,Z3832⟩⟩,⟨⟨Z911,Z5153,Z911,Z911⟩,⟨(R u36 Z1836 36),Z5761,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R (R Z2926 u118 118) u128 128),Z6968,(R (R Z2926 u118 118) u128 128),(R (R Z2926 u118 118) u128 128)⟩,⟨Z4174,Z7543,Z4174,Z4174⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4262,Z7584,(R u65 Z22 65)⟩,⟨Z973,(R Z5178 u114 114),Z973,Z973⟩,⟨Z1931,Z5786,Z1931,Z1931⟩,⟨(R u121 Z3046 121),Z7010,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z289,Z4575,Z7712,Z289⟩,⟨(R u7 Z1143 7),(R Z5334 u114 114),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u110 Z2173 110),Z6585,(R u110 Z2173 110),(R u110 Z2173 110)⟩,⟨Z3473,(R Z7173 u80 80),Z3473,Z3473⟩⟩,⟨⟨(R u76 Z470 76),Z4935,Z7834,(R u76 Z470 76)⟩,⟨(R u28 (R u27 Z1343 27) 28),Z5518,(R u28 (R u27 Z1343 27) 28),(R u28 (R u27 Z1343 27) 28)⟩,⟨Z2423,Z6807,Z2423,Z2423⟩,⟨Z3712,Z7314,Z3712,Z3712⟩⟩,⟨⟨(R u7 Z725 7),Z5071,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1689 65),(R Z5640 u114 114),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2719,Z6898,Z2719,Z2719⟩,⟨Z3878,(R Z7458 u80 80),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4371,(R Z7610 u52 52),(R u1 Z39 1)⟩,⟨Z1012,Z5206,Z1012,Z1012⟩,⟨(R u7 Z1981 7),(R Z5807 u107 107),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3317,Z7028,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z317 7),Z4623,(R Z7774 u52 52),(R u7 Z317 7)⟩,⟨Z1189,Z5366,Z1189,Z1189⟩,⟨(R u36 Z2247 36),Z6730,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3524,Z7221,Z3524,Z3524⟩⟩,⟨⟨(R u76 Z576 76),(R Z4985 u114 114),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u28 Z1409 28),(R Z5566 u114 114),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u110 Z2491 110),Z6828,(R u110 Z2491 110),(R u110 Z2491 110)⟩,⟨Z3758,Z7347,Z3758,Z3758⟩⟩,⟨⟨(R u1 Z823 1),Z5110,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u36 Z1728 36),(R Z5717 u107 107),(R u36 Z1728 36),(R u36 Z1728 36)⟩,⟨Z2826,Z6927,Z2826,Z2826⟩,⟨(R Z4087 u107 107),(R Z7480 u80 80),(R Z4087 u107 107),(R Z4087 u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4446 u114 114),Z7627,(R u65 Z71 65)⟩,⟨Z1053,Z5270,Z1053,Z1053⟩,⟨Z2038,(R Z5838 u114 114),Z2038,Z2038⟩,⟨Z3376,(R Z7073 u80 80),Z3376,Z3376⟩⟩,⟨⟨(R u7 Z339 7),Z4667,(R Z7792 u52 52),(R u7 Z339 7)⟩,⟨Z1220,(R (R Z5384 u107 107) u114 114),Z1220,Z1220⟩,⟨(R (R Z2316 u46 46) u61 61),Z6763,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3575,Z7262,Z3575,Z3575⟩⟩,⟨⟨Z628,(R Z5025 u107 107),Z628,Z628⟩,⟨(R (R Z1497 u94 94) u125 125),Z5603,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R Z2585 u54 54),Z6856,(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3801,Z7383,Z3801,Z3801⟩⟩,⟨⟨Z882,Z5140,Z882,Z882⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5741 u114 114),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R (R Z2877 u103 103) u127 127),Z6951,(R (R Z2877 u103 103) u127 127),(R (R Z2877 u103 103) u127 127)⟩,⟨Z4139,Z7518,Z4139,Z4139⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4519 u107 107),Z7673,(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5294,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u57 Z2086 57),Z5864,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3441,Z7142,Z3441,Z3441⟩⟩,⟨⟨(R u65 Z415 65),Z4908,(R Z7815 u52 52),(R u65 Z415 65)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R Z5403 u114 114),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R u126 (R u110 Z2388 110) 126),(R Z6788 u80 80),(R u126 (R u110 Z2388 110) 126),(R u126 (R u110 Z2388 110) 126)⟩,⟨Z3651,Z7280,Z3651,Z3651⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5045 u114 114),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1606,(R Z5621 u107 107),Z1606,Z1606⟩,⟨Z2658,(R Z6872 u52 52),Z2658,Z2658⟩,⟨Z3839,(R Z7419 u80 80),Z3839,Z3839⟩⟩,⟨⟨(R Z915 u114 114),(R Z5158 u107 107),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R (R u36 Z1844 36) u52 52),Z5765,(R (R u36 Z1844 36) u52 52),(R (R u36 Z1844 36) u52 52)⟩,⟨(R u57 Z2935 57),Z6974,(R u57 Z2935 57),(R u57 Z2935 57)⟩,⟨Z4182,Z7548,Z4182,Z4182⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4278 u107 107),Z7597,(R u65 Z27 65)⟩,⟨(R u28 Z981 28),Z5183,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5792 u107 107),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z3105,(R Z7014 u52 52),Z3105,Z3105⟩⟩,⟨⟨Z294,Z4584,Z7719,Z294⟩,⟨(R u7 Z1149 7),Z5342,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2194,(R Z6681 u52 52),Z2194,Z2194⟩,⟨Z3491,Z7185,Z3491,Z3491⟩⟩,⟨⟨(R u76 Z478 76),Z4945,Z7845,(R u76 Z478 76)⟩,⟨(R u28 (R u27 Z1349 27) 28),(R Z5536 u114 114),(R u28 (R u27 Z1349 27) 28),(R u28 (R u27 Z1349 27) 28)⟩,⟨(R (R (R Z2452 u103 103) u107 107) u127 127),Z6812,(R (R (R Z2452 u103 103) u107 107) u127 127),(R (R (R Z2452 u103 103) u107 107) u127 127)⟩,⟨Z3718,Z7324,Z3718,Z3718⟩⟩,⟨⟨(R u71 Z748 71),(R Z5079 u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1698 65),Z5645,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6908,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3882,(R Z7462 u80 80),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4399 u114 114),Z7615,(R u1 Z43 1)⟩,⟨(R Z1020 u92 92),Z5242,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R u7 Z1990 7),(R Z5817 u114 114),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3328,(R Z7032 u52 52),Z3328,Z3328⟩⟩,⟨⟨(R u71 Z321 71),Z4642,Z7778,(R u71 Z321 71)⟩,⟨Z1200,Z5370,Z1200,Z1200⟩,⟨Z2254,(R Z6749 u80 80),Z2254,Z2254⟩,⟨Z3533,Z7226,Z3533,Z3533⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),Z5008,(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨Z1461,Z5570,Z1461,Z1461⟩,⟨(R u57 Z2512 57),Z6834,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3763,Z7362,Z3763,Z3763⟩⟩,⟨⟨(R u65 Z845 65),Z5116,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1761 u100 100) u114 114),(R Z5722 u107 107),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R u63 Z2833 63),Z6931,(R u63 Z2833 63),(R u63 Z2833 63)⟩,⟨Z4096,Z7489,Z4096,Z4096⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4454,Z7637,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1067,Z5274,Z1067,Z1067⟩,⟨(R u36 Z2047 36),Z5843,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z3385,(R Z7077 u80 80),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z343 7),(R Z4681 u114 114),Z7798,(R u7 Z343 7)⟩,⟨Z1224,(R Z5388 u107 107),Z1224,Z1224⟩,⟨(R Z2321 u61 61),Z6772,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3585,Z7266,Z3585,Z3585⟩⟩,⟨⟨Z646,(R Z5030 u114 114),Z646,Z646⟩,⟨(R u63 Z1557 63),(R Z5608 u107 107),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R (R Z2634 u52 52) u59 59),Z6860,(R (R Z2634 u52 52) u59 59),(R (R Z2634 u52 52) u59 59)⟩,⟨Z3818,Z7389,Z3818,Z3818⟩⟩,⟨⟨Z888,Z5144,Z888,Z888⟩,⟨(R u36 Z1820 36),Z5750,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6956,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨(R Z4154 u107 107),Z7533,(R Z4154 u107 107),(R Z4154 u107 107)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4535,Z7678,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1105,(R Z5299 u114 114),Z1105,Z1105⟩,⟨(R u57 Z2100 57),Z6005,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3447,Z7149,Z3447,Z3447⟩⟩,⟨⟨(R u65 Z424 65),Z4914,Z7820,(R u65 Z424 65)⟩,⟨(R u121 Z1270 121),Z5408,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u126 (R u110 Z2394 110) 126),Z6793,(R u126 (R u110 Z2394 110) 126),(R u126 (R u110 Z2394 110) 126)⟩,⟨Z3663,Z7284,Z3663,Z3663⟩⟩,⟨⟨(R u110 Z696 110),Z5051,(R u110 Z696 110),(R u110 Z696 110)⟩,⟨(R u28 Z1623 28),(R Z5626 u114 114),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨Z2662,(R Z6876 u52 52),Z2662,Z2662⟩,⟨Z3858,(R Z7428 u80 80),Z3858,Z3858⟩⟩,⟨⟨(R u27 Z926 27),(R Z5162 u107 107),(R u27 Z926 27),(R u27 Z926 27)⟩,⟨Z1897,Z5770,Z1897,Z1897⟩,⟨(R u57 Z2947 57),Z6981,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z4199,Z7560,Z4199,Z4199⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4227,Z7572,(R u1 Z6 1)⟩,⟨(R Z964 u91 91),Z5169,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R Z1919 u103 103),(R Z5776 u114 114),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u121 Z2962 121),Z7002,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z267,(R Z4555 u107 107),Z7702,Z267⟩,⟨(R (R Z1127 u94 94) u118 118),Z5305,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2145,(R Z6325 u80 80),Z2145,Z2145⟩,⟨Z3455,Z7160,Z3455,Z3455⟩⟩,⟨⟨Z440,Z4921,Z7826,Z440⟩,⟨(R u28 Z1302 28),Z5415,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u63 Z2404 63),Z6800,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3675,(R Z7295 u80 80),Z3675,Z3675⟩⟩,⟨⟨(R u7 Z713 7),Z5062,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R Z5632 u114 114),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨Z2699,Z6882,Z2699,Z2699⟩,⟨Z3866,(R Z7441 u80 80),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4291 u114 114),(R Z7603 u52 52),(R u65 Z32 65)⟩,⟨Z999,Z5190,Z999,Z999⟩,⟨Z1954,(R Z5798 u107 107),Z1954,Z1954⟩,⟨(R (R (R Z3123 u92 92) u122 122) u128 128),Z7019,(R (R (R Z3123 u92 92) u122 122) u128 128),(R (R (R Z3123 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4598 u107 107) u114 114),(R Z7730 u52 52),(R u7 Z304 7)⟩,⟨(R u71 Z1167 71),Z5347,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2212 u59 59),Z6718,(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨Z3501,(R Z7196 u80 80),Z3501,Z3501⟩⟩,⟨⟨Z485,Z4966,(R Z7852 u52 52),Z485⟩,⟨(R u28 (R u27 Z1396 27) 28),Z5547,(R u28 (R u27 Z1396 27) 28),(R u28 (R u27 Z1396 27) 28)⟩,⟨Z2463,Z6817,Z2463,Z2463⟩,⟨Z3735,Z7329,Z3735,Z3735⟩⟩,⟨⟨(R Z779 u12 12),Z5084,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1706,Z5709,Z1706,Z1706⟩,⟨Z2764,Z6916,Z2764,Z2764⟩,⟨Z4051,(R Z7468 u80 80),Z4051,Z4051⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4427,Z7620,(R u65 Z64 65)⟩,⟨Z1032,(R Z5259 u107 107),Z1032,Z1032⟩,⟨(R u7 Z1997 7),(R Z5823 u114 114),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3352,Z7055,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z330 71),Z4654,Z7783,(R u71 Z330 71)⟩,⟨Z1209,(R Z5376 u114 114),Z1209,Z1209⟩,⟨(R u76 Z2287 76),Z6755,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3550,Z7242,Z3550,Z3550⟩⟩,⟨⟨Z599,Z5017,Z599,Z599⟩,⟨(R (R Z1472 u30 30) u61 61),Z5577,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u121 Z2544 121),Z6848,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3782,Z7367,Z3782,Z3782⟩⟩,⟨⟨(R u65 Z854 65),(R Z5121 u114 114),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u36 Z1768 36),(R Z5732 u114 114),(R u36 Z1768 36),(R u36 Z1768 36)⟩,⟨Z2852,(R Z6940 u80 80),Z2852,Z2852⟩,⟨Z4115,Z7496,Z4115,Z4115⟩⟩⟩,⟨⟨⟨Z141,Z4460,Z7657,Z141⟩,⟨Z1075,(R Z5281 u107 107),Z1075,Z1075⟩,⟨Z2076,(R Z5853 u114 114),Z2076,Z2076⟩,⟨Z3413,Z7100,Z3413,Z3413⟩⟩,⟨⟨(R u71 Z366 71),(R Z4688 u114 114),Z7804,(R u71 Z366 71)⟩,⟨Z1229,Z5394,Z1229,Z1229⟩,⟨Z2339,Z6778,Z2339,Z2339⟩,⟨Z3596,Z7273,Z3596,Z3596⟩⟩,⟨⟨Z653,Z5037,Z653,Z653⟩,⟨Z1582,Z5613,Z1582,Z1582⟩,⟨Z2644,Z6865,Z2644,Z2644⟩,⟨Z3829,(R Z7406 u80 80),Z3829,Z3829⟩⟩,⟨⟨Z902,Z5150,Z902,Z902⟩,⟨(R u36 Z1829 36),(R Z5757 u107 107),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2914,Z6965,Z2914,Z2914⟩,⟨(R Z4167 u114 114),Z7540,(R Z4167 u114 114),(R Z4167 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4246,Z7581,(R u65 Z19 65)⟩,⟨(R Z969 u91 91),Z5174,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1924,Z5781,Z1924,Z1924⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7006,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z271,(R Z4567 u114 114),Z7707,Z271⟩,⟨(R u7 Z1135 7),(R Z5331 u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2161 u46 46),Z6569,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3470,Z7166,Z3470,Z3470⟩⟩,⟨⟨(R Z464 u12 12),(R Z4931 u114 114),(R Z7830 u52 52),(R Z464 u12 12)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R Z5515 u114 114),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨(R u63 Z2409 63),(R Z6804 u52 52),(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3707,(R Z7303 u80 80),Z3707,Z3707⟩⟩,⟨⟨(R u7 Z720 7),Z5066,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1672 1),Z5636,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2715 u100 100) u114 114),Z6892,(R (R Z2715 u100 100) u114 114),(R (R Z2715 u100 100) u114 114)⟩,⟨Z3875,(R Z7455 u80 80),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4307,Z7607,(R u1 Z36 1)⟩,⟨Z1006,(R Z5202 u114 114),Z1006,Z1006⟩,⟨(R u110 Z1965 110),(R (R Z5803 u107 107) u114 114),(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z7024,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4611 u107 107),Z7771,(R u7 Z314 7)⟩,⟨(R u71 Z1174 71),Z5363,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2243,Z6726,Z2243,Z2243⟩,⟨Z3519,Z7218,Z3519,Z3519⟩⟩,⟨⟨(R Z515 u12 12),Z4981,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u28 (R u27 Z1403 27) 28),(R Z5557 u107 107),(R u28 (R u27 Z1403 27) 28),(R u28 (R u27 Z1403 27) 28)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6823,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3741,Z7338,Z3741,Z3741⟩⟩,⟨⟨Z811,(R Z5106 u107 107),Z811,Z811⟩,⟨(R u36 Z1723 36),Z5713,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R (R Z2770 u118 118) u125 125),Z6921,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,⟨Z4071,(R Z7476 u80 80),Z4071,Z4071⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4435 u107 107),Z7624,(R u65 Z68 65)⟩,⟨Z1048,Z5266,Z1048,Z1048⟩,⟨Z2032,Z5832,Z2032,Z2032⟩,⟨Z3372,(R Z7068 u80 80),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z336 7),Z4662,(R Z7789 u52 52),(R u7 Z336 7)⟩,⟨Z1215,Z5380,Z1215,Z1215⟩,⟨Z2308,Z6759,Z2308,Z2308⟩,⟨Z3569,Z7259,Z3569,Z3569⟩⟩,⟨⟨Z621,(R Z5022 u107 107),Z621,Z621⟩,⟨Z1490,(R Z5599 u107 107),Z1490,Z1490⟩,⟨(R u121 Z2551 121),Z6852,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3787,(R Z7375 u52 52),Z3787,Z3787⟩⟩,⟨⟨Z875,Z5125,Z875,Z875⟩,⟨Z1782,(R Z5738 u114 114),Z1782,Z1782⟩,⟨(R (R Z2872 u103 103) u127 127),(R (R Z6944 u52 52) u80 80),(R (R Z2872 u103 103) u127 127),(R (R Z2872 u103 103) u127 127)⟩,⟨Z4127,Z7500,Z4127,Z4127⟩⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4514,(R Z7665 u52 52),(R u76 Z184 76)⟩,⟨Z1082,Z5290,Z1082,Z1082⟩,⟨(R Z2080 u103 103),(R Z5858 u114 114),(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨Z3424,Z7122,Z3424,Z3424⟩⟩,⟨⟨(R u1 Z392 1),Z4724,(R Z7810 u52 52),(R u1 Z392 1)⟩,⟨Z1233,Z5399,Z1233,Z1233⟩,⟨(R u126 (R u110 Z2382 110) 126),(R Z6785 u80 80),(R u126 (R u110 Z2382 110) 126),(R u126 (R u110 Z2382 110) 126)⟩,⟨Z3627,Z7277,Z3627,Z3627⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5042 u114 114),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1603 u127 127),(R Z5618 u107 107),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2651,Z6869,Z2651,Z2651⟩,⟨Z3833,(R Z7416 u80 80),Z3833,Z3833⟩⟩,⟨⟨(R Z912 u114 114),Z5154,(R Z912 u114 114),(R Z912 u114 114)⟩,⟨(R (R u36 Z1839 36) u52 52),(R Z5762 u114 114),(R (R u36 Z1839 36) u52 52),(R (R u36 Z1839 36) u52 52)⟩,⟨(R (R Z2928 u118 118) u128 128),(R Z6969 u52 52),(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩,⟨Z4178,(R Z7544 u52 52),Z4178,Z4178⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4263,Z7585,(R u65 Z23 65)⟩,⟨(R u28 Z975 28),(R Z5179 u114 114),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1937,(R Z5789 u107 107),Z1937,Z1937⟩,⟨(R (R (R Z3069 u91 91) u107 107) u127 127),Z7011,(R (R (R Z3069 u91 91) u107 107) u127 127),(R (R (R Z3069 u91 91) u107 107) u127 127)⟩⟩,⟨⟨Z290,Z4578,Z7713,Z290⟩,⟨(R u7 Z1145 7),Z5336,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2177,Z6589,Z2177,Z2177⟩,⟨Z3475,Z7175,Z3475,Z3475⟩⟩,⟨⟨Z472,Z4941,(R Z7838 u52 52),Z472⟩,⟨(R u28 (R u27 Z1344 27) 28),Z5519,(R u28 (R u27 Z1344 27) 28),(R u28 (R u27 Z1344 27) 28)⟩,⟨(R (R (R Z2448 u103 103) u107 107) u127 127),Z6809,(R (R (R Z2448 u103 103) u107 107) u127 127),(R (R (R Z2448 u103 103) u107 107) u127 127)⟩,⟨Z3713,(R Z7318 u52 52),Z3713,Z3713⟩⟩,⟨⟨(R u71 Z742 71),Z5075,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1692 65),(R Z5641 u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2731,(R Z6902 u80 80),Z2731,Z2731⟩,⟨Z3879,(R (R Z7459 u52 52) u80 80),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4379,Z7612,(R u1 Z40 1)⟩,⟨Z1015,Z5237,Z1015,Z1015⟩,⟨(R u7 Z1984 7),(R Z5811 u107 107),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3319,(R Z7029 u52 52),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z318 71),(R Z4627 u114 114),Z7775,(R u71 Z318 71)⟩,⟨Z1193,(R Z5367 u114 114),Z1193,Z1193⟩,⟨Z2248,Z6742,Z2248,Z2248⟩,⟨Z3527,Z7223,Z3527,Z3527⟩⟩,⟨⟨(R u76 Z581 76),Z4987,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u28 Z1412 28),Z5567,(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R (R Z2505 u80 80) u128 128),Z6831,(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,⟨Z3759,Z7348,Z3759,Z3759⟩⟩,⟨⟨(R u1 Z830 1),Z5111,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1729,(R Z5718 u107 107),Z1729,Z1729⟩,⟨(R u63 Z2827 63),Z6928,(R u63 Z2827 63),(R u63 Z2827 63)⟩,⟨Z4089,(R (R Z7481 u52 52) u80 80),Z4089,Z4089⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4447 u114 114),(R Z7628 u52 52),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1054,(R Z5271 u114 114),Z1054,Z1054⟩,⟨(R u36 Z2041 36),(R Z5839 u114 114),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨Z3378,(R Z7074 u80 80),Z3378,Z3378⟩⟩,⟨⟨(R u7 Z340 7),Z4668,Z7793,(R u7 Z340 7)⟩,⟨Z1221,(R Z5385 u107 107),Z1221,Z1221⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6764 u80 80),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3581,(R Z7263 u52 52),Z3581,Z3581⟩⟩,⟨⟨Z631,(R Z5026 u107 107),Z631,Z631⟩,⟨(R (R Z1498 u94 94) u125 125),Z5604,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R (R Z2586 u52 52) u54 54),Z6857,(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,⟨Z3803,Z7384,Z3803,Z3803⟩⟩,⟨⟨Z884,Z5141,Z884,Z884⟩,⟨(R (R (R Z1816 u100 100) u103 103) u107 107),Z5743,(R (R (R Z1816 u100 100) u103 103) u107 107),(R (R (R Z1816 u100 100) u103 103) u107 107)⟩,⟨Z2878,Z6952,Z2878,Z2878⟩,⟨Z4146,Z7519,Z4146,Z4146⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4523,Z7674,(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5295,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u57 Z2089 57),Z5866,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3443,Z7145,Z3443,Z3443⟩⟩,⟨⟨(R u65 Z418 65),Z4911,(R Z7817 u52 52),(R u65 Z418 65)⟩,⟨(R u57 Z1242 57),(R Z5404 u114 114),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u126 (R u110 Z2390 110) 126),(R Z6789 u80 80),(R u126 (R u110 Z2390 110) 126),(R u126 (R u110 Z2390 110) 126)⟩,⟨Z3653,(R Z7281 u52 52),Z3653,Z3653⟩⟩,⟨⟨Z683,Z5047,Z683,Z683⟩,⟨(R u28 Z1611 28),(R Z5622 u107 107),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2659,Z6873,Z2659,Z2659⟩,⟨Z3840,(R (R Z7421 u52 52) u80 80),Z3840,Z3840⟩⟩,⟨⟨(R Z916 u114 114),(R (R Z5159 u107 107) u114 114),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1871,Z5766,Z1871,Z1871⟩,⟨(R u57 Z2936 57),Z6975,(R u57 Z2936 57),(R u57 Z2936 57)⟩,⟨Z4183,Z7552,Z4183,Z4183⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4279 u107 107),Z7598,(R u65 Z28 65)⟩,⟨Z982,Z5184,Z982,Z982⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5793 u107 107),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R Z3118 u122 122) u128 128),Z7015,(R (R Z3118 u122 122) u128 128),(R (R Z3118 u122 122) u128 128)⟩⟩,⟨⟨Z295,(R Z4590 u107 107),Z7720,Z295⟩,⟨(R u71 Z1158 71),(R Z5343 u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2196,Z6714,Z2196,Z2196⟩,⟨Z3493,(R Z7189 u80 80),Z3493,Z3493⟩⟩,⟨⟨(R u76 Z480 76),(R Z4946 u114 114),(R Z7846 u52 52),(R u76 Z480 76)⟩,⟨(R u27 Z1353 27),(R Z5542 u107 107),(R u27 Z1353 27),(R u27 Z1353 27)⟩,⟨(R (R (R Z2453 u103 103) u107 107) u127 127),Z6813,(R (R (R Z2453 u103 103) u107 107) u127 127),(R (R (R Z2453 u103 103) u107 107) u127 127)⟩,⟨Z3719,Z7325,Z3719,Z3719⟩⟩,⟨⟨(R u71 Z749 71),Z5080,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1700 65),Z5647,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6909,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3883,(R Z7463 u80 80),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4407,(R Z7616 u52 52),(R u1 Z44 1)⟩,⟨(R Z1021 u92 92),Z5243,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u7 Z1992 7),Z5818,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3331,Z7035,Z3331,Z3331⟩⟩,⟨⟨(R u71 Z324 71),Z4643,Z7779,(R u71 Z324 71)⟩,⟨Z1201,Z5371,Z1201,Z1201⟩,⟨(R u36 Z2256 36),Z6750,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3534,Z7232,Z3534,Z3534⟩⟩,⟨⟨(R (R (R u76 Z595 76) u80 80) u92 92),Z5010,(R (R (R u76 Z595 76) u80 80) u92 92),(R (R (R u76 Z595 76) u80 80) u92 92)⟩,⟨Z1464,(R Z5572 u114 114),Z1464,Z1464⟩,⟨(R u57 Z2515 57),Z6835,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3775,Z7363,Z3775,Z3775⟩⟩,⟨⟨(R u65 Z847 65),Z5117,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z5723 u107 107),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u63 Z2834 63),(R Z6933 u80 80),(R u63 Z2834 63),(R u63 Z2834 63)⟩,⟨(R Z4099 u114 114),Z7490,(R Z4099 u114 114),(R Z4099 u114 114)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4455,Z7652,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1070,Z5275,Z1070,Z1070⟩,⟨(R u36 Z2048 36),Z5845,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨Z3386,(R Z7078 u80 80),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z344 7),(R Z4682 u114 114),Z7799,(R u7 Z344 7)⟩,⟨Z1225,Z5390,Z1225,Z1225⟩,⟨(R u110 Z2325 110),Z6773,(R u110 Z2325 110),(R u110 Z2325 110)⟩,⟨Z3589,Z7267,Z3589,Z3589⟩⟩,⟨⟨Z647,Z5031,Z647,Z647⟩,⟨(R u63 (R u27 Z1560 27) 63),Z5609,(R u63 (R u27 Z1560 27) 63),(R u63 (R u27 Z1560 27) 63)⟩,⟨(R (R Z2635 u52 52) u59 59),(R Z6861 u52 52),(R (R Z2635 u52 52) u59 59),(R (R Z2635 u52 52) u59 59)⟩,⟨Z3823,Z7392,Z3823,Z3823⟩⟩,⟨⟨Z891,Z5145,Z891,Z891⟩,⟨(R u36 Z1822 36),(R Z5753 u107 107),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z6957 u52 52),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,⟨Z4162,Z7534,Z4162,Z4162⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4539,Z7697,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1108,(R Z5300 u114 114),Z1108,Z1108⟩,⟨(R u121 Z2117 121),Z6037,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3449,Z7151,Z3449,Z3449⟩⟩,⟨⟨(R u65 Z427 65),(R Z4915 u114 114),(R Z7821 u52 52),(R u65 Z427 65)⟩,⟨(R u121 Z1271 121),Z5409,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u110 Z2396 110),Z6794,(R u110 Z2396 110),(R u110 Z2396 110)⟩,⟨Z3670,(R Z7285 u52 52),Z3670,Z3670⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z5052,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5627,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2663,Z6877,Z2663,Z2663⟩,⟨Z3859,(R Z7435 u80 80),Z3859,Z3859⟩⟩,⟨⟨Z940,(R Z5163 u107 107),Z940,Z940⟩,⟨Z1902,Z5771,Z1902,Z1902⟩,⟨(R (R (R u57 Z2948 57) u59 59) u61 61),Z6986,(R (R (R u57 Z2948 57) u59 59) u61 61),(R (R (R u57 Z2948 57) u59 59) u61 61)⟩,⟨Z4203,(R Z7564 u52 52),Z4203,Z4203⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4234,(R Z7576 u52 52),(R u1 Z7 1)⟩,⟨Z966,Z5170,Z966,Z966⟩,⟨(R Z1920 u103 103),(R Z5777 u114 114),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u121 Z2963 121),Z7003,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z268,Z4559,(R Z7703 u52 52),Z268⟩,⟨(R (R Z1128 u94 94) u118 118),Z5308,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2151,Z6425,Z2151,Z2151⟩,⟨Z3456,Z7162,Z3456,Z3456⟩⟩,⟨⟨Z459,Z4926,Z7827,Z459⟩,⟨(R Z1313 u30 30),Z5511,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2406,Z6801,Z2406,Z2406⟩,⟨Z3677,(R Z7298 u80 80),Z3677,Z3677⟩⟩,⟨⟨(R u7 Z714 7),Z5063,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),Z5633,(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128)⟩,⟨Z2701,(R Z6883 u52 52),Z2701,Z2701⟩,⟨Z3868,(R (R Z7442 u52 52) u80 80),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4294,Z7604,(R u65 Z33 65)⟩,⟨Z1000,Z5198,Z1000,Z1000⟩,⟨(R u110 Z1959 110),(R Z5799 u107 107),(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),Z7021,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4602 u107 107),(R Z7732 u52 52),(R u7 Z305 7)⟩,⟨(R u71 Z1169 71),Z5348,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2213 u59 59),Z6723,(R Z2213 u59 59),(R Z2213 u59 59)⟩,⟨Z3505,Z7207,Z3505,Z3505⟩⟩,⟨⟨Z486,Z4972,Z486,Z486⟩,⟨(R u28 (R u27 Z1398 27) 28),Z5548,(R u28 (R u27 Z1398 27) 28),(R u28 (R u27 Z1398 27) 28)⟩,⟨Z2472,Z6818,Z2472,Z2472⟩,⟨Z3737,(R Z7330 u52 52),Z3737,Z3737⟩⟩,⟨⟨(R Z780 u12 12),Z5085,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1712,Z5710,Z1712,Z1712⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z6917 u80 80),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,⟨Z4052,(R Z7470 u80 80),Z4052,Z4052⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4430,(R Z7621 u52 52),(R u65 Z65 65)⟩,⟨Z1044,(R Z5262 u114 114),Z1044,Z1044⟩,⟨Z1998,(R Z5824 u114 114),Z1998,Z1998⟩,⟨Z3353,Z7059,Z3353,Z3353⟩⟩,⟨⟨(R (R u71 Z333 71) u103 103),Z4655,(R Z7785 u52 52),(R (R u71 Z333 71) u103 103)⟩,⟨Z1210,Z5377,Z1210,Z1210⟩,⟨(R (R Z2289 u100 100) u107 107),Z6756,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3563,(R Z7246 u52 52),Z3563,Z3563⟩⟩,⟨⟨Z605,Z5018,Z605,Z605⟩,⟨Z1484,Z5582,Z1484,Z1484⟩,⟨(R u121 Z2547 121),Z6849,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3783,(R Z7368 u52 52),Z3783,Z3783⟩⟩,⟨⟨(R u65 Z856 65),Z5122,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u36 Z1771 36),Z5733,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨Z2855,(R Z6941 u80 80),Z2855,Z2855⟩,⟨Z4116,Z7497,Z4116,Z4116⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4461,(R Z7658 u52 52),(R u36 Z160 36)⟩,⟨Z1076,(R Z5283 u107 107),Z1076,Z1076⟩,⟨(R (R Z2077 u100 100) u103 103),(R Z5854 u114 114),(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨Z3415,Z7101,Z3415,Z3415⟩⟩,⟨⟨(R u71 Z367 71),Z4698,(R Z7806 u52 52),(R u71 Z367 71)⟩,⟨Z1230,Z5395,Z1230,Z1230⟩,⟨(R Z2347 u125 125),(R Z6779 u80 80),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3613,Z7274,Z3613,Z3613⟩⟩,⟨⟨Z654,Z5038,Z654,Z654⟩,⟨(R Z1600 u91 91),Z5614,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2645,Z6866,Z2645,Z2645⟩,⟨Z3830,(R (R Z7409 u52 52) u80 80),Z3830,Z3830⟩⟩,⟨⟨Z904,(R Z5151 u114 114),Z904,Z904⟩,⟨(R u36 Z1831 36),(R Z5758 u107 107),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2923,Z6966,Z2923,Z2923⟩,⟨Z4170,Z7541,Z4170,Z4170⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4248,Z7582,(R u65 Z20 65)⟩,⟨Z970,Z5175,Z970,Z970⟩,⟨Z1925,Z5783,Z1925,Z1925⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7007 u52 52),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z285,Z4570,Z7708,Z285⟩,⟨(R u7 Z1137 7),Z5332,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2162 u46 46),Z6577,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3471,Z7171,Z3471,Z3471⟩⟩,⟨⟨(R u76 Z467 76),Z4932,(R Z7832 u52 52),(R u76 Z467 76)⟩,⟨(R (R Z1339 u94 94) u122 122),Z5516,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R u63 Z2413 63),Z6805,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3708,(R Z7304 u80 80),Z3708,Z3708⟩⟩,⟨⟨(R u7 Z722 7),Z5068,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1675 1),(R Z5638 u114 114),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R Z2716 u100 100) u114 114),Z6895,(R (R Z2716 u100 100) u114 114),(R (R Z2716 u100 100) u114 114)⟩,⟨Z3876,(R Z7456 u80 80),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4308,Z7608,(R u1 Z37 1)⟩,⟨Z1008,Z5203,Z1008,Z1008⟩,⟨(R u110 Z1968 110),(R (R Z5804 u107 107) u114 114),(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R Z7025 u52 52),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4614 u107 107),Z7772,(R u7 Z315 7)⟩,⟨(R u71 Z1175 71),(R Z5364 u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u36 Z2244 36),Z6728,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3521,Z7219,Z3521,Z3521⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R Z4982 u107 107),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨(R u28 Z1405 28),(R Z5560 u114 114),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6824,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3756,Z7340,Z3756,Z3756⟩⟩,⟨⟨(R u1 Z814 1),Z5107,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u36 Z1724 36),Z5714,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R Z2771 u125 125),Z6923,(R Z2771 u125 125),(R Z2771 u125 125)⟩,⟨Z4079,(R (R Z7477 u52 52) u80 80),Z4079,Z4079⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4439,(R Z7625 u52 52),(R u65 Z69 65)⟩,⟨Z1049,(R Z5268 u107 107),Z1049,Z1049⟩,⟨Z2033,Z5833,Z2033,Z2033⟩,⟨Z3373,(R Z7069 u80 80),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z337 7),Z4663,Z7790,(R u7 Z337 7)⟩,⟨Z1217,(R Z5382 u107 107),Z1217,Z1217⟩,⟨Z2310,Z6761,Z2310,Z2310⟩,⟨Z3570,Z7260,Z3570,Z3570⟩⟩,⟨⟨Z623,(R (R Z5023 u107 107) u114 114),Z623,Z623⟩,⟨(R (R Z1495 u94 94) u125 125),Z5600,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R (R Z2581 u52 52) u54 54),Z6853,(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,⟨Z3789,Z7377,Z3789,Z3789⟩⟩,⟨⟨Z877,Z5138,Z877,Z877⟩,⟨Z1791,(R Z5739 u114 114),Z1791,Z1791⟩,⟨(R (R Z2875 u103 103) u127 127),(R Z6945 u80 80),(R (R Z2875 u103 103) u127 127),(R (R Z2875 u103 103) u127 127)⟩,⟨Z4135,Z7506,Z4135,Z4135⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4515,Z7667,(R Z190 u100 100)⟩,⟨Z1088,(R Z5292 u114 114),Z1088,Z1088⟩,⟨(R (R Z2081 u100 100) u103 103),(R Z5860 u114 114),(R (R Z2081 u100 100) u103 103),(R (R Z2081 u100 100) u103 103)⟩,⟨Z3425,(R Z7126 u52 52),Z3425,Z3425⟩⟩,⟨⟨(R u1 Z398 1),Z4904,Z7812,(R u1 Z398 1)⟩,⟨Z1234,Z5400,Z1234,Z1234⟩,⟨(R u126 (R u110 Z2384 110) 126),(R Z6786 u80 80),(R u126 (R u110 Z2384 110) 126),(R u126 (R u110 Z2384 110) 126)⟩,⟨Z3642,Z7278,Z3642,Z3642⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5043 u114 114),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R Z1604 u91 91) u127 127),(R (R Z5619 u107 107) u114 114),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨Z2655,Z6870,Z2655,Z2655⟩,⟨Z3835,(R Z7417 u80 80),Z3835,Z3835⟩⟩,⟨⟨(R Z913 u114 114),Z5155,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R (R u36 Z1842 36) u52 52),Z5763,(R (R u36 Z1842 36) u52 52),(R (R u36 Z1842 36) u52 52)⟩,⟨(R Z2929 u128 128),Z6970,(R Z2929 u128 128),(R Z2929 u128 128)⟩,⟨Z4180,Z7545,Z4180,Z4180⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4271,(R Z7586 u52 52),(R u65 Z25 65)⟩,⟨Z976,(R Z5180 u114 114),Z976,Z976⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z5790 u107 107) u114 114),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z3071,Z7012,Z3071,Z3071⟩⟩,⟨⟨Z292,Z4582,Z7714,Z292⟩,⟨(R u7 Z1146 7),Z5338,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u110 Z2180 110),Z6661,(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨Z3488,Z7179,Z3488,Z3488⟩⟩,⟨⟨Z476,Z4942,Z7843,Z476⟩,⟨(R u28 (R u27 Z1346 27) 28),Z5532,(R u28 (R u27 Z1346 27) 28),(R u28 (R u27 Z1346 27) 28)⟩,⟨(R (R Z2449 u103 103) u107 107),Z6810,(R (R Z2449 u103 103) u107 107),(R (R Z2449 u103 103) u107 107)⟩,⟨Z3715,Z7320,Z3715,Z3715⟩⟩,⟨⟨(R u71 Z745 71),Z5077,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1694 65),Z5643,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2735,Z6903,Z2735,Z2735⟩,⟨Z3880,(R Z7460 u80 80),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4387 u107 107),Z7613,(R u1 Z41 1)⟩,⟨(R Z1017 u92 92),(R Z5238 u107 107),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u7 Z1986 7),(R Z5812 u107 107),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3321,Z7030,Z3321,Z3321⟩⟩,⟨⟨(R u71 Z319 71),Z4631,Z7776,(R u71 Z319 71)⟩,⟨Z1195,Z5368,Z1195,Z1195⟩,⟨(R u36 Z2250 36),(R Z6746 u52 52),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3528,Z7224,Z3528,Z3528⟩⟩,⟨⟨(R u76 Z587 76),Z4989,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u28 (R Z1420 u12 12) 28),Z5568,(R u28 (R Z1420 u12 12) 28),(R u28 (R Z1420 u12 12) 28)⟩,⟨Z2507,Z6832,Z2507,Z2507⟩,⟨Z3760,Z7350,Z3760,Z3760⟩⟩,⟨⟨(R u65 Z840 65),Z5112,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1759 u100 100) u114 114),(R Z5720 u107 107),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R u63 Z2830 63),Z6929,(R u63 Z2830 63),(R u63 Z2830 63)⟩,⟨Z4091,(R Z7483 u80 80),Z4091,Z4091⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4450,(R Z7630 u52 52),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1058,Z5272,Z1058,Z1058⟩,⟨(R u36 Z2042 36),(R Z5840 u114 114),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨Z3382,(R Z7075 u80 80),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z341 7),(R Z4674 u114 114),(R Z7794 u52 52),(R u7 Z341 7)⟩,⟨Z1222,(R Z5386 u107 107),Z1222,Z1222⟩,⟨(R (R Z2319 u46 46) u61 61),Z6765,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3582,Z7264,Z3582,Z3582⟩⟩,⟨⟨Z635,(R Z5027 u107 107),Z635,Z635⟩,⟨Z1553,Z5605,Z1553,Z1553⟩,⟨Z2613,Z6858,Z2613,Z2613⟩,⟨Z3805,Z7387,Z3805,Z3805⟩⟩,⟨⟨Z885,(R Z5142 u114 114),Z885,Z885⟩,⟨(R (R Z1817 u103 103) u107 107),Z5745,(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨Z2888,Z6953,Z2888,Z2888⟩,⟨Z4150,(R Z7520 u52 52),Z4150,Z4150⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4527,(R Z7676 u52 52),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5296,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u57 Z2091 57),Z5869,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3445,Z7146,Z3445,Z3445⟩⟩,⟨⟨(R u65 Z421 65),(R Z4912 u107 107),Z7818,(R u65 Z421 65)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R Z5405 u114 114),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R u126 (R u110 Z2391 110) 126),(R (R Z6791 u52 52) u80 80),(R u126 (R u110 Z2391 110) 126),(R u126 (R u110 Z2391 110) 126)⟩,⟨Z3656,Z7282,Z3656,Z3656⟩⟩,⟨⟨(R u110 Z685 110),Z5048,(R u110 Z685 110),(R u110 Z685 110)⟩,⟨(R u28 Z1612 28),(R Z5623 u107 107),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨Z2660,Z6874,Z2660,Z2660⟩,⟨Z3841,(R Z7422 u80 80),Z3841,Z3841⟩⟩,⟨⟨Z917,(R Z5160 u107 107),Z917,Z917⟩,⟨Z1879,(R Z5768 u114 114),Z1879,Z1879⟩,⟨(R u57 Z2945 57),Z6976,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z4184,(R Z7555 u52 52),Z4184,Z4184⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4280 u107 107),Z7599,(R u65 Z29 65)⟩,⟨(R u28 Z984 28),Z5185,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5794 u107 107),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R (R Z3119 u92 92) u122 122) u128 128),Z7016,(R (R (R Z3119 u92 92) u122 122) u128 128),(R (R (R Z3119 u92 92) u122 122) u128 128)⟩⟩,⟨⟨Z296,(R Z4591 u107 107),(R Z7721 u52 52),Z296⟩,⟨(R u71 Z1161 71),Z5344,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2198,Z6715,Z2198,Z2198⟩,⟨Z3495,(R Z7193 u80 80),Z3495,Z3495⟩⟩,⟨⟨(R u76 Z481 76),Z4947,Z7847,(R u76 Z481 76)⟩,⟨(R u27 Z1358 27),Z5543,(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z2454,Z6814,Z2454,Z2454⟩,⟨Z3721,Z7326,Z3721,Z3721⟩⟩,⟨⟨(R u71 Z751 71),Z5081,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1701 65),Z5648,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6911,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3884,(R Z7464 u80 80),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4411,Z7617,(R u1 Z45 1)⟩,⟨(R Z1022 u92 92),Z5244,(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R u7 Z1993 7),Z5819,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3335,(R Z7036 u52 52),Z3335,Z3335⟩⟩,⟨⟨(R u71 Z325 71),Z4644,(R Z7780 u52 52),(R u71 Z325 71)⟩,⟨Z1203,(R Z5373 u107 107),Z1203,Z1203⟩,⟨(R u36 Z2259 36),Z6751,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3545,Z7239,Z3545,Z3545⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R Z5012 u107 107),(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5573 u114 114),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u57 Z2516 57),Z6836,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3776,Z7364,Z3776,Z3776⟩⟩,⟨⟨(R u65 Z849 65),(R Z5118 u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1763 u114 114),(R Z5726 u114 114),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u63 Z2836 63),(R Z6935 u80 80),(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨Z4107,Z7493,Z4107,Z4107⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4457,Z7654,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1072,(R Z5277 u107 107),Z1072,Z1072⟩,⟨(R u36 Z2049 36),Z5847,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z3388,(R Z7079 u80 80),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z361 71),(R Z4683 u114 114),Z7800,(R u71 Z361 71)⟩,⟨Z1226,(R Z5391 u114 114),Z1226,Z1226⟩,⟨(R u110 Z2328 110),Z6774,(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨Z3591,Z7269,Z3591,Z3591⟩⟩,⟨⟨Z650,Z5032,Z650,Z650⟩,⟨(R u63 (R u27 Z1566 27) 63),Z5610,(R u63 (R u27 Z1566 27) 63),(R u63 (R u27 Z1566 27) 63)⟩,⟨(R (R Z2637 u52 52) u59 59),Z6862,(R (R Z2637 u52 52) u59 59),(R (R Z2637 u52 52) u59 59)⟩,⟨Z3826,(R Z7393 u52 52),Z3826,Z3826⟩⟩,⟨⟨Z892,Z5146,Z892,Z892⟩,⟨(R u36 Z1823 36),(R Z5754 u107 107),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6959,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨Z4163,Z7535,Z4163,Z4163⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4546,Z7698,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1114,(R Z5301 u114 114),Z1114,Z1114⟩,⟨(R u121 Z2126 121),Z6077,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3451,Z7152,Z3451,Z3451⟩⟩,⟨⟨(R u65 Z428 65),Z4917,Z7823,(R u65 Z428 65)⟩,⟨(R u121 Z1279 121),Z5410,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2401,Z6795,Z2401,Z2401⟩,⟨Z3671,Z7287,Z3671,Z3671⟩⟩,⟨⟨Z705,Z5054,Z705,Z705⟩,⟨(R (R (R Z1653 u80 80) u92 92) u94 94),Z5628,(R (R (R Z1653 u80 80) u92 92) u94 94),(R (R (R Z1653 u80 80) u92 92) u94 94)⟩,⟨Z2664,Z6878,Z2664,Z2664⟩,⟨Z3860,(R Z7437 u80 80),Z3860,Z3860⟩⟩,⟨⟨Z944,Z5165,Z944,Z944⟩,⟨Z1903,Z5772,Z1903,Z1903⟩,⟨(R u121 Z2955 121),(R Z6990 u52 52),(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z4211,(R Z7566 u52 52),Z4211,Z4211⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34568 ok34568)
