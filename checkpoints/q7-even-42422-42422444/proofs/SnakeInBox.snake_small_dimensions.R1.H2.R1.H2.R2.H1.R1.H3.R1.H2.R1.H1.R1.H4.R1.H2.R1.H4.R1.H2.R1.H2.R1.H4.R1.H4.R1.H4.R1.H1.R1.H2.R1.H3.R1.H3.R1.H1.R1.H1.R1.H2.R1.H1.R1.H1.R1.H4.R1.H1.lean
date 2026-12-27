import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s27730 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 8412490002516081475612) (lf 90117) (lf 90117)) (node (lf 55528894308389) (lf 8412724220483030745172) (lf 55528894308389) (lf 55528894308389)) (node (lf 44535388872717) (lf 792721500716531744) (lf 44535388872717) (lf 44535388872717)) (lf 62129856913489)) (node (node (lf 42334217805837) (lf 954863182198259752) (lf 42334217805837) (lf 42334217805837)) (node (lf 1053944578930204834) (lf 1103469879031496716) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 48934106488855) (lf 972874283515314224) (lf 48934106488855) (lf 48934106488855)) (lf 1941725)) (node (node (lf 46731190509573) (lf 8412670155297269645356) (lf 46731190509573) (lf 46731190509573)) (node (lf 16376045732) (lf 1103500668712976446) (lf 16376045732) (lf 16376045732)) (lf 123710025162959) (lf 3342663)) (node (node (lf 15944730714125) (lf 8264979114614571089974) (lf 15944730714125) (lf 15944730714125)) (node (lf 13624729795) (lf 8781559983183671934988) (lf 13624729795) (lf 13624729795)) (lf 1108016365720846534) (lf 1026919677798285323))) (node (node (node (lf 1335431) (lf 8633895967397272535068) (lf 1335431) (lf 1335431)) (node (lf 8412526040113556504708) (lf 8486511197877514797142) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5436465223) (lf 747687705076613156) (lf 5436465223) (lf 5436465223)) (lf 974947)) (node (node (lf 918828891648401540) (lf 1008922871206674472) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 130304007577741) (lf 1103473178103300116) (lf 130304007577741) (lf 130304007577741)) (node (lf 66526963769429) (lf 909835983359918150) (lf 66526963769429) (lf 66526963769429)) (lf 3211529)) (node (node (lf 99516339626117) (lf 9150666019036560490540) (lf 99516339626117) (lf 99516339626117)) (node (lf 450613) (lf 8191029983444245594120) (lf 450613) (lf 450613)) (lf 123709890961569) (lf 85770966892555)) (node (node (lf 2214846491) (lf 9150548930943806783542) (lf 2214846491) (lf 2214846491)) (node (lf 15369609413) (lf 720658410730946582) (lf 15369609413) (lf 15369609413)) (lf 13282160193960349040680) (lf 1080976068271767563))) (node (node (node (lf 13221568645) (lf 8412724189696705167388) (lf 13221568645) (lf 13221568645)) (node (lf 22542605918217) (lf 9150612004428334268512) (lf 22542605918217) (lf 22542605918217)) (node (lf 12396716473473078771788) (lf 8781442903887011250214) (lf 12396716473473078771788) (lf 12396716473473078771788)) (lf 2007253)) (node (node (lf 1695879) (lf 1117015860944044072) (lf 1695879) (lf 1695879)) (node (lf 11879702699) (lf 1103472078994309146) (lf 11879702699) (lf 11879702699)) (lf 2040025) (lf 3162391)) (node (node (lf 118209782145171) (lf 8265060178308352278580) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015911211163) (lf 792708308187611144) (lf 105015911211163) (lf 105015911211163)) (lf 15504007363) (lf 1053928081825431563)) (node (node (lf 14966579355) (lf 8855392020763685584954) (lf 14966579355) (lf 14966579355)) (node (lf 15503777987) (lf 8191210135125922136086) (lf 15503777987) (lf 15503777987)) (lf 1062978719843958954) (lf 1026943869403299936))) (node (node (node (lf 1630343) (lf 1026915279751708712) (lf 1630343) (lf 1630343)) (node (lf 3837138962656239321096) (lf 1103466580228128776) (lf 3837138962656239321096) (lf 3837138962656239321096)) (node (lf 1728707) (lf 8781623050071129653290) (lf 1728707) (lf 1728707)) (lf 16577650871)) (node (node (lf 11879456909) (lf 8412526040109193527340) (lf 11879456909) (lf 11879456909)) (node (lf 91882494582086001678942224) (lf 1103475378200330276) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 1810589) (lf 3162407)) (node (node (lf 118757994446984) (lf 8412724202890844700724) (lf 118757994446984) (lf 118757994446984)) (node (lf 105015844126878) (lf 7453223273088327909388) (lf 105015844126878) (lf 105015844126878)) (lf 9003074083391570215076) (lf 918828887084204043)) (node (node (lf 2617548835) (lf 8634040108973627719756) (lf 2617548835) (lf 2617548835)) (node (lf 14497120392) (lf 6494019610548032061466) (lf 14497120392) (lf 14497120392)) (lf 7449960551) (lf 1117019160485757030)))) (node (node (node (node (lf 286727) (lf 6715425576528734748700) (lf 286727) (lf 286727)) (node (lf 88255274378863047984037892) (lf 9150593983432754987092) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 43985633050636) (lf 7969849211738563002400) (lf 43985633050636) (lf 43985633050636)) (lf 62129789796432)) (node (node (lf 86321394720901) (lf 1035927976698888232) (lf 86321394720901) (lf 86321394720901)) (node (lf 26941055131661) (lf 1103486371706159116) (lf 26941055131661) (lf 26941055131661)) (node (lf 4353827965996922093590) (lf 7969876249829001691198) (lf 4353827965996922093590) (lf 4353827965996922093590)) (lf 7919747134)) (node (node (lf 10537312403) (lf 8634040091381441675308) (lf 10537312403) (lf 10537312403)) (node (lf 4228309031) (lf 134703462613062) (lf 4228309031) (lf 4228309031)) (lf 1008928926440472734) (lf 3211601)) (node (node (lf 15944663597068) (lf 8412634131997808754742) (lf 15944663597068) (lf 15944663597068)) (node (lf 15235375299) (lf 8191075026037589147668) (lf 15235375299) (lf 15235375299)) (lf 1108016365720617126) (lf 1080962874132037643))) (node (node (node (lf 1597603) (lf 8633913981795782049820) (lf 1597603) (lf 1597603)) (node (lf 88859811084653856798556166) (lf 8486529212276024311894) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6375989323) (lf 7453277329477995986980) (lf 6375989323) (lf 6375989323)) (lf 811059)) (node (node (lf 253969) (lf 1080980466318344232) (lf 253969) (lf 253969)) (node (lf 1062944631225090188) (lf 1103489670777962516) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 136904298930391) (lf 972886378143219782) (lf 136904298930391) (lf 136904298930391)) (lf 3326217)) (node (node (lf 7822230220957683957892) (lf 8412535051706494795828) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8120623145) (lf 7969714090555602108424) (lf 8120623145) (lf 8120623145)) (lf 1153045214564941984) (lf 128651921014795)) (node (node (lf 2080595991) (lf 9150593966940080570422) (lf 2080595991) (lf 2080595991)) (node (lf 15369543813) (lf 7969741119849947774998) (lf 15369543813) (lf 15369543813)) (lf 60480320979018) (lf 1026937269984591883))) (node (node (node (lf 11074183301) (lf 8634103132980131954716) (lf 11074183301) (lf 11074183301)) (node (lf 2751782921) (lf 9150639026026098540640) (lf 2751782921) (lf 2751782921)) (node (lf 1728595) (lf 855775195645329446) (lf 1728595) (lf 1728595)) (lf 8121147495)) (node (node (lf 927837191354318982) (lf 1117018059967332392) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11745452199) (lf 1103500666297057306) (lf 11745452199) (lf 11745452199)) (lf 14967005387) (lf 3293463)) (node (node (lf 14563860629) (lf 9150503893848021368884) (lf 14563860629) (lf 14563860629)) (node (lf 12550750362) (lf 8191327221019652587528) (lf 12550750362) (lf 12550750362)) (lf 8634112179769926238370) (lf 98965106622504)) (node (node (lf 1318945) (lf 9150548933142830039098) (lf 1318945) (lf 1318945)) (node (lf 127008023044291) (lf 909809593470238742) (lf 127008023044291) (lf 127008023044291)) (lf 15906726093) (lf 1053965465221333003))) (node (node (node (lf 9740061023700435124228) (lf 837768490630152232) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 90067113590792198824411146) (lf 1103475376321282056) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 48384216547396) (lf 7969876242132420296752) (lf 48384216547396) (lf 48384216547396)) (lf 8121032793)) (node (node (lf 792721505079361672) (lf 7527091331768779194412) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 131953275027628) (lf 1103492970386636836) (lf 131953275027628) (lf 131953275027628)) (lf 14832804045) (lf 3244331)) (node (node (lf 10404098780955983101962) (lf 9150593965840568942644) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 516129) (lf 7969759128750899150860) (lf 516129) (lf 516129)) (lf 61029942616103) (lf 1035922479140667399)) (node (node (lf 2886000675) (lf 8486529206778466173004) (lf 2886000675) (lf 2886000675)) (node (lf 13893214411) (lf 7969849208440028119066) (lf 13893214411) (lf 13893214411)) (lf 132507192090831) (lf 1117021359509012586)))) (node (node (node (node (lf 548883) (lf 8264952078723155656732) (lf 548883) (lf 548883)) (node (lf 99517413499013) (lf 9150611997831264501844) (lf 99517413499013) (lf 99517413499013)) (node (lf 1062970472097464516) (lf 909815091028377632) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 132507192107185)) (node (node (lf 112710479126669) (lf 954865381221548072) (lf 112710479126669) (lf 112710479126669)) (node (lf 26391299309580) (lf 134699570298892) (lf 26391299309580) (lf 26391299309580)) (node (lf 9076798002144061571222) (lf 7969903271426765963326) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 17249018081)) (node (node (lf 117108525670547) (lf 8486529189186280128556) (lf 117108525670547) (lf 117108525670547)) (node (lf 105015642742935) (lf 16442523728) (lf 105015642742935) (lf 105015642742935)) (lf 53332689952801) (lf 3178857)) (node (node (lf 86322065875085) (lf 8412670160794827784246) (lf 86322065875085) (lf 86322065875085)) (node (lf 11953940561512599404548) (lf 855765300040679444) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 57731273498665) (lf 1008906381149601846))) (node (node (node (lf 2483101701) (lf 9150503880653881835548) (lf 2483101701) (lf 2483101701)) (node (lf 127005875298467) (lf 8855473100950141190230) (lf 127005875298467) (lf 127005875298467)) (node (lf 7449862223) (lf 8781442902787499622436) (lf 7449862223) (lf 7449862223)) (lf 2007267)) (node (node (lf 647199) (lf 1035945568885194792) (lf 647199) (lf 647199)) (node (lf 3288719399) (lf 1103500665894404116) (lf 3288719399) (lf 3288719399)) (node (lf 15101272277) (lf 1071967769371410506) (lf 15101272277) (lf 15101272277)) (lf 3293453)) (node (node (lf 10256777044238822162438) (lf 9150404814656219037748) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 991273) (lf 738665112659066888) (lf 991273) (lf 991273)) (lf 6913040483) (lf 837755296490422283)) (node (node (lf 6375596055) (lf 9150611981338590085174) (lf 6375596055) (lf 6375596055)) (node (lf 125908377182341) (lf 765694407004733462) (lf 125908377182341) (lf 125908377182341)) (lf 131407546245291) (lf 1080980467862077524))) (node (node (node (lf 1105927) (lf 9150620974244193681436) (lf 1105927) (lf 1105927)) (node (lf 26940786647049) (lf 9150639028225121796196) (lf 26940786647049) (lf 26940786647049)) (node (lf 5839151123) (lf 8781623047872106397734) (lf 5839151123) (lf 5839151123)) (lf 974903)) (node (node (lf 5435957261) (lf 1080992560946429992) (lf 5435957261) (lf 5435957261)) (node (lf 16040452263) (lf 1103489671583268896) (lf 16040452263) (lf 16040452263)) (lf 122060556353738) (lf 3178785)) (node (node (lf 10805747849) (lf 8486457135990288580660) (lf 10805747849) (lf 10805747849)) (node (lf 516151) (lf 6124985642184786214924) (lf 516151) (lf 516151)) (lf 57181383442468) (lf 125351036780555)) (node (node (lf 123705863954589) (lf 9150593969139103825978) (lf 123705863954589) (lf 123705863954589)) (node (lf 13356277897) (lf 8191327228716233981974) (lf 13356277897) (lf 13356277897)) (lf 16175177901) (lf 1053967664244621323))) (node (node (node (lf 1187977) (lf 1008905279020367912) (lf 1187977) (lf 1187977)) (node (lf 102815948431523) (lf 134699301863432) (lf 102815948431523) (lf 102815948431523)) (node (lf 9003002018649834406084) (lf 891809490222497840) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 140754200477940)) (node (node (lf 1812127763) (lf 9150404810258172526636) (lf 1812127763) (lf 1812127763)) (node (lf 3691421747) (lf 134701181108260) (lf 3691421747) (lf 3691421747)) (lf 6510338135) (lf 3244337)) (node (node (lf 10537361555) (lf 9150611980239078457396) (lf 10537361555) (lf 10537361555)) (node (lf 1597507) (lf 8781442889593360089100) (lf 1597507) (lf 1597507)) (lf 4353927054535982596134) (lf 819754097288069172)) (node (node (lf 11476983971) (lf 9150621000632472748108) (lf 11476983971) (lf 11476983971)) (node (lf 13893198019) (lf 6493992592248802672672) (lf 13893198019) (lf 13893198019)) (lf 131407411994831) (lf 819740897712603164)))) (node (node (node (node (lf 1204357) (lf 8855247889082935050268) (lf 1204357) (lf 1204357)) (node (lf 810742502000967812) (lf 8855491114249139077204) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 8707854107422429315212) (lf 972865487422292000) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 132507124990128)) (node (node (lf 112711552835717) (lf 963882476215304232) (lf 112711552835717) (lf 112711552835717)) (node (lf 97318390292621) (lf 1103512759985618956) (lf 97318390292621) (lf 97318390292621)) (node (lf 1777753) (lf 972881980096708670) (lf 1777753) (lf 1777753)) (lf 3195139)) (node (node (lf 14295474325) (lf 8855473077860397006892) (lf 14295474325) (lf 14295474325)) (node (lf 135252682399910) (lf 134705073422430) (lf 135252682399910) (lf 135252682399910)) (lf 53332622835744) (lf 3285391)) (node (node (lf 990879889489084556) (lf 9150539923744552026166) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 117111747289283) (lf 8781650059574266019860) (lf 117111747289283) (lf 117111747289283)) (lf 66528037642341) (lf 1035930175722176523))) (node (node (node (lf 4630814725) (lf 9150539909450900865052) (lf 4630814725) (lf 4630814725)) (node (lf 1035927981061849222) (lf 9150666042126304673878) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14966972615) (lf 7010555472807673069606) (lf 14966972615) (lf 14966972615)) (lf 1859795)) (node (node (lf 1433745) (lf 1026943867054456872) (lf 1433745) (lf 1433745)) (node (lf 7449468971) (lf 1103472078725873686) (lf 7449468971) (lf 7449468971)) (node (lf 16711885013) (lf 999917871512141912) (lf 16711885013) (lf 16711885013)) (lf 3293455)) (node (node (lf 14429642899) (lf 8855274923874838855732) (lf 14429642899) (lf 14429642899)) (node (lf 34088820293674) (lf 747672311913824264) (lf 34088820293674) (lf 34088820293674)) (lf 15772459235) (lf 1026906486007955484)) (node (node (lf 12819112095) (lf 9150639002936354357302) (lf 12819112095) (lf 12819112095)) (node (lf 12027736546106338197510) (lf 8191147084731138834454) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 129207851638955) (lf 1026938371845161046))) (node (node (node (lf 581639) (lf 810742494416699432) (lf 581639) (lf 581639)) (node (lf 3288670217) (lf 9150666053121420951658) (lf 3288670217) (lf 3288670217)) (node (lf 14295916691) (lf 909820588586516522) (lf 14295916691) (lf 14295916691)) (lf 16712130775)) (node (node (lf 5436088337) (lf 7527082324569524437036) (lf 5436088337) (lf 5436088337)) (node (lf 62125695672361) (lf 1103503965234642976) (lf 62125695672361) (lf 62125695672361)) (lf 122059885199514) (lf 3195173)) (node (node (lf 87970997764232) (lf 8265105214304626065460) (lf 87970997764232) (lf 87970997764232)) (node (lf 105015911309487) (lf 7453205258689818394636) (lf 105015911309487) (lf 105015911309487)) (lf 130307497435301) (lf 136347495235595)) (node (node (lf 123705863938193) (lf 9150666026733141884986) (lf 123705863938193) (lf 123705863938193)) (node (lf 118760544960648) (lf 7010483408616565243930) (lf 118760544960648) (lf 118760544960648)) (lf 8855504637150434525356) (lf 1053968765702455398))) (node (node (node (lf 614411) (lf 1080962874132037672) (lf 614411) (lf 614411)) (node (lf 129205167022243) (lf 1103512759717183496) (lf 129205167022243) (lf 129205167022243)) (node (lf 9003002018649834291348) (lf 972874282441506864) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 2105581)) (node (node (lf 10403111059) (lf 8633995055385167888428) (lf 10403111059) (lf 10403111059)) (node (lf 3557187621) (lf 1103500667370799146) (lf 3557187621) (lf 3557187621)) (lf 6376054815) (lf 3162439)) (node (node (lf 837756402579759250) (lf 8855491096656953032756) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 13356277955) (lf 891789699013197836) (lf 13356277955) (lf 13356277955)) (lf 135805726941383) (lf 963869285364187188)) (node (node (lf 1351717) (lf 8486466160781729382484) (lf 1351717) (lf 1351717)) (node (lf 1679437) (lf 7453232291282698944544) (lf 1679437) (lf 1679437)) (lf 1080995317913600174) (lf 1080949679992406044))))) (node (node (node (node (node (lf 155653) (lf 8486276978811053899804) (lf 155653) (lf 155653)) (node (lf 55528894341157) (lf 8486511196778003169364) (lf 55528894341157) (lf 55528894341157)) (node (lf 43985633099844) (lf 7969786161343779700768) (lf 43985633099844) (lf 43985633099844)) (lf 62129856913457)) (node (node (lf 80999653353768227677749252) (lf 963870381587218472) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1053944579064422562) (lf 1103472078054785036) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 52232641372183) (lf 8781623053369664536624) (lf 52232641372183) (lf 52232641372183)) (lf 140753864851676)) (node (node (lf 46732801187861) (lf 8486457131592242069548) (lf 46732801187861) (lf 46732801187861)) (node (lf 16376045716) (lf 1103492972534120516) (lf 16376045716) (lf 16376045716)) (lf 123710025162911) (lf 3195211)) (node (node (lf 18143888187405) (lf 8412553067204515938358) (lf 18143888187405) (lf 18143888187405)) (node (lf 14161600707) (lf 8191327223218675843084) (lf 14161600707) (lf 14161600707)) (lf 1108016365720846502) (lf 1053941277911760948))) (node (node (node (lf 1597575) (lf 9150404801462079504412) (lf 1597575) (lf 1597575)) (node (lf 1026919682631049348) (lf 8634085150467459645526) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 6376005711) (lf 7453250307880231714852) (lf 6376005711) (lf 6376005711)) (lf 974931)) (node (node (lf 918828892453732493) (lf 1026937269984591912) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 792728653582860428) (lf 1103475377126588436) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 123709622509781) (lf 108858631127110) (lf 123709622509781) (lf 123709622509781)) (lf 3227913)) (node (node (lf 117108525670533) (lf 7527091336166825705524) (lf 117108525670533) (lf 117108525670533)) (node (lf 8120623157) (lf 6272586614173472079880) (lf 8120623157) (lf 8120623157)) (lf 1153045214564942040) (lf 98965106622475)) (node (node (lf 2214846487) (lf 8486511180285328752694) (lf 2214846487) (lf 2214846487)) (node (lf 13758931077) (lf 8781370837496880168982) (lf 13758931077) (lf 13758931077)) (lf 13282196226605860044840) (lf 963886877550231636))) (node (node (node (lf 10000375941) (lf 8634085118581622439964) (lf 10000375941) (lf 10000375941)) (node (lf 57727112241189) (lf 8855473106447699329120) (lf 57727112241189) (lf 57727112241189)) (node (lf 12396644407632502292496) (lf 7453340380972290916390) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 2007221)) (node (node (lf 1433759) (lf 1035953265466703912) (lf 1433759) (lf 1433759)) (node (lf 11879702695) (lf 1103475377529241626) (lf 11879702695) (lf 11879702695)) (lf 14832787659) (lf 3211543)) (node (node (lf 7896026205551422750854) (lf 8412634130898297126964) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12752216234) (lf 8781442887394336833544) (lf 12752216234) (lf 12752216234)) (lf 15504007331) (lf 1080949681536499740)) (node (node (lf 12819095703) (lf 9150539925943575281722) (lf 12819095703) (lf 12819095703)) (node (lf 14430101703) (lf 855766399552307222) (lf 14430101703) (lf 14430101703)) (lf 1071985919098699946) (lf 1026943867054456843))) (node (node (node (lf 1122313) (lf 1035922479140667432) (lf 1122313) (lf 1122313)) (node (lf 1400875) (lf 1103469878763061256) (lf 1400875) (lf 1400875)) (node (lf 1728659) (lf 7969849220534656024624) (lf 1728659) (lf 1728659)) (lf 2039929)) (node (node (lf 10805715081) (lf 8486313016404165951532) (lf 10805715081) (lf 10805715081)) (node (lf 132503030849709) (lf 1103486373316771876) (lf 132503030849709) (lf 132503030849709)) (lf 15101305045) (lf 3227943)) (node (node (lf 118757994430600) (lf 8486511179185817124916) (lf 118757994430600) (lf 118757994430600)) (node (lf 105015575691422) (lf 7969732107153134878732) (lf 105015575691422) (lf 105015575691422)) (lf 1099008066820014244) (lf 954857684640038923)) (node (node (lf 2885984291) (lf 9150548943038434689100) (lf 2885984291) (lf 2885984291)) (node (lf 1663051) (lf 7305676349792728727578) (lf 1663051) (lf 1663051)) (lf 7449960527) (lf 1117019159478976523)))) (node (node (node (node (lf 155659) (lf 7527082315773431414812) (lf 155659) (lf 155659)) (node (lf 99517413499043) (lf 8486529211176512684116) (lf 99517413499043) (lf 99517413499043)) (node (lf 130305886871749) (lf 855771897110446112) (lf 130305886871749) (lf 130305886871749)) (lf 62129789796400)) (node (node (lf 95117487743109) (lf 1053942375476805672) (lf 95117487743109) (lf 95117487743109)) (node (lf 24741897609229) (lf 1103489670241091596) (lf 24741897609229) (lf 24741897609229)) (node (lf 135804116066455) (lf 7969885257028256448574) (lf 135804116066455) (lf 135804116066455)) (lf 7919616062)) (node (node (lf 12147925139) (lf 9150548925446248644652) (lf 12147925139) (lf 12147925139)) (node (lf 4228309015) (lf 134703731048522) (lf 4228309015) (lf 4228309015)) (lf 1843297) (lf 3244369)) (node (node (lf 17594132365324) (lf 8486421108292781178934) (lf 17594132365324) (lf 17594132365324)) (node (lf 8338874188302428700867) (lf 7453250299084138692628) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 9076870067985174806694) (lf 1116991672695062580))) (node (node (node (lf 873787397950718084) (lf 8412634117704157593628) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88859811120682653817520134) (lf 8634103164865969160278) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7449731147) (lf 792723699739787300) (lf 7449731147) (lf 7449731147)) (lf 679987)) (node (node (lf 253963) (lf 1117009263874179112) (lf 253963) (lf 253963)) (node (lf 1062946280693858444) (lf 1103490770289606676) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 15101272279) (lf 1071965570348154950) (lf 15101272279) (lf 15101272279)) (lf 3178765)) (node (node (lf 1237015) (lf 8486322028001467220020) (lf 1237015) (lf 1237015)) (node (lf 434217) (lf 720650714149552136) (lf 434217) (lf 434217)) (lf 1153045214564909216) (lf 810733703893778460)) (node (node (lf 4228112411) (lf 8486529194683838267446) (lf 4228112411) (lf 4228112411)) (node (lf 125908377247941) (lf 747680008495218710) (lf 125908377247941) (lf 125908377247941)) (lf 60480320978986) (lf 1035944469373550603))) (node (node (node (lf 13221666949) (lf 8855464061865049227292) (lf 13221666949) (lf 13221666949)) (node (lf 7046766631) (lf 9150666047623862812768) (lf 7046766631) (lf 7046766631)) (node (lf 5839167571) (lf 8781505954281794551846) (lf 5839167571) (lf 5839167571)) (lf 8121147479)) (node (node (lf 1187857) (lf 1053968763756265512) (lf 1187857) (lf 1187857)) (node (lf 12819226795) (lf 134700510019610) (lf 12819226795) (lf 12819226795)) (lf 14967005339) (lf 3326231)) (node (node (lf 10805764233) (lf 7896161325630509187124) (lf 10805764233) (lf 10805764233)) (node (lf 1564735) (lf 972852293282758664) (lf 1564735) (lf 1564735)) (lf 1876069) (lf 116557292929064)) (node (node (lf 6509830173) (lf 8412724206189379584058) (lf 6509830173) (lf 6509830173)) (node (lf 127008023109831) (lf 909809595080851478) (lf 127008023109831) (lf 127008023109831)) (lf 15906726061) (lf 1080987064931844192))) (node (node (node (lf 1188972292462395396) (lf 918833285130780712) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 90068884478223274941366282) (lf 1103486371437723656) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 48384216547348) (lf 891809488611885104) (lf 48384216547348) (lf 48384216547348)) (lf 66528373178456)) (node (node (lf 1204243) (lf 8412535047308448284716) (lf 1204243) (lf 1204243)) (node (lf 1080961229026328720) (lf 134701180911652) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 14832803997) (lf 3309867)) (node (node (lf 102815008792731) (lf 8486529193584326639668) (lf 102815008792731) (lf 102815008792731)) (node (lf 4228259873) (lf 7453277316283856453644) (lf 4228259873) (lf 4228259873)) (lf 57731273252903) (lf 1035922479140667403)) (node (node (lf 11208532131) (lf 8634103159368411021388) (lf 11208532131) (lf 11208532131)) (node (lf 13758980291) (lf 891797395594592282) (lf 13758980291) (lf 13758980291)) (lf 132507192090799) (lf 1117024658043895920)))) (node (node (node (node (lf 548899) (lf 8412526031313100505116) (lf 548899) (lf 548899)) (node (lf 125906229502117) (lf 8634112170965712289876) (lf 125906229502117) (lf 125906229502117)) (node (lf 990904631520952460) (lf 87967910199328) (lf 990904631520952460) (lf 990904631520952460)) (lf 141303419363505)) (node (node (lf 112711552868493) (lf 1026922976333217832) (lf 112711552868493) (lf 112711552868493)) (node (lf 24741830492172) (lf 1103500665357533196) (lf 24741830492172) (lf 24741830492172)) (node (lf 9076770979996205891734) (lf 909831585313407038) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 17248952545)) (node (node (lf 117110136283283) (lf 8634103141776224976940) (lf 117110136283283) (lf 117110136283283)) (node (lf 135802505322663) (lf 134706147213392) (lf 135802505322663) (lf 135802505322663)) (lf 53332287299617) (lf 3228009)) (node (node (lf 88521223348365) (lf 8486457137089800208438) (lf 88521223348365) (lf 88521223348365)) (node (lf 13758931139) (lf 891794097059708948) (lf 13758931139) (lf 13758931139)) (lf 66528037642343) (lf 1116992772206690358))) (node (node (node (lf 4630585349) (lf 8412670146501176623132) (lf 4630585349) (lf 4630585349)) (node (lf 127005875364007) (lf 9150621006130030886998) (lf 127005875364007) (lf 127005875364007)) (node (lf 13893198023) (lf 7453340379872779288612) (lf 13893198023) (lf 13893198023)) (lf 2007251)) (node (node (lf 81605370723245044590002182) (lf 1053959967663112232) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449485359) (lf 1103503964429336596) (lf 7449485359) (lf 7449485359)) (node (lf 15101272277) (lf 118754235842640) (lf 15101272277) (lf 15101272277)) (lf 3162383)) (node (node (lf 84023517546408279781031942) (lf 8264979113515059462196) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1405189058061565992) (lf 6272640657369000624136) (lf 1405189058061565992) (lf 1405189058061565992)) (lf 7181475939) (lf 954848891969896476)) (node (node (lf 6375858207) (lf 8634112154473037873206) (lf 6375858207) (lf 6375858207)) (node (lf 8412670172895966150788) (lf 7010555464011580047382) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 131407411962059) (lf 1117009263874179079))) (node (node (node (lf 73735) (lf 8855491083462813499420) (lf 73735) (lf 73735)) (node (lf 2751766537) (lf 9150666049822886068324) (lf 2751766537) (lf 2751766537)) (node (lf 14430150867) (lf 7969786166841337839658) (lf 14430150867) (lf 14430150867)) (lf 7986798679)) (node (node (lf 2214731785) (lf 1117021358502264872) (lf 2214731785) (lf 2214731785)) (node (lf 16040583343) (lf 1103490771094913056) (lf 16040583343) (lf 16040583343)) (lf 122060556353690) (lf 3244321)) (node (node (lf 14563942549) (lf 8634031088580233429044) (lf 14563942549) (lf 14563942549)) (node (lf 516127) (lf 6272586616372495335436) (lf 516127) (lf 516127)) (lf 55531914428452) (lf 126450682626059)) (node (node (lf 15100813471) (lf 9150611983537613340730) (lf 15100813471) (lf 15100813471)) (node (lf 14564253833) (lf 972859989864153110) (lf 14564253833) (lf 14564253833)) (lf 15906676941) (lf 1080989263955099748))) (node (node (node (lf 106507) (lf 1026919677798285352) (lf 106507) (lf 106507)) (node (lf 129204227498147) (lf 1103500665089097736) (lf 129204227498147) (lf 129204227498147)) (node (lf 9003002018649834406036) (lf 8781541988576371720240) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 136905708437720)) (node (node (lf 10134659219) (lf 9150422824656682041388) (lf 10134659219) (lf 10134659219)) (node (lf 3959857203) (lf 1103512761596231716) (lf 3959857203) (lf 3959857203)) (lf 53332690001951) (lf 3277113)) (node (node (lf 12550643867) (lf 8634112153373526245428) (lf 12550643867) (lf 12550643867)) (node (lf 4765294659) (lf 7453340366678639755276) (lf 4765294659) (lf 4765294659)) (lf 131407143526599) (lf 918833285130780679)) (node (node (lf 15235080355) (lf 9150639015030982262860) (lf 15235080355) (lf 15235080355)) (node (lf 15772278987) (lf 7453223284083444187168) (lf 15772278987) (lf 15772278987)) (lf 131407411994799) (lf 963856087935942684)))) (node (node (node (node (lf 1335429) (lf 9150395794262824747036) (lf 1335429) (lf 1335429)) (node (lf 1026919682631049378) (lf 9150639019429028773972) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1062970472097415308) (lf 8781623044573571514400) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 1153054011731837104)) (node (node (lf 112711552966797) (lf 1035940071326973992) (lf 112711552966797) (lf 112711552966797)) (node (lf 95119232770189) (lf 1103464382010146836) (lf 95119232770189) (lf 95119232770189)) (node (lf 53332287348821) (lf 8781623061066245931070) (lf 53332287348821) (lf 53332287348821)) (lf 3293443)) (node (node (lf 12147925125) (lf 9150620983040286703660) (lf 12147925125) (lf 12147925125)) (node (lf 135252682399894) (lf 134706147213416) (lf 135252682399894) (lf 135252682399894)) (lf 53332220182560) (lf 3252619)) (node (node (lf 990878240020267148) (lf 8486466144289054965814) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 125907840311491) (lf 5903651740395191353366) (lf 125907840311491) (lf 125907840311491)) (lf 62129454227497) (lf 1026932871938015243))) (node (node (node (lf 9463472261) (lf 8412679153700431380508) (lf 9463472261) (lf 9463472261)) (node (lf 1035927981531652230) (lf 8486529217773582450784) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 16040714439) (lf 7453277330577507614758) (lf 16040714439) (lf 16040714439)) (lf 135256306630866)) (node (node (lf 1695889) (lf 1035951066443415592) (lf 1695889) (lf 1695889)) (node (lf 4228243495) (lf 1103475377260806166) (lf 4228243495) (lf 4228243495)) (node (lf 16711950553) (lf 1071975465952804952) (lf 16711950553) (lf 16711950553)) (lf 3326223)) (node (node (lf 12282224791) (lf 9150422829054728552500) (lf 12282224791) (lf 12282224791)) (node (lf 34088820293658) (lf 7453250292487068925960) (lf 34088820293658) (lf 34088820293658)) (lf 15369789635) (lf 1026906483658555403)) (node (node (lf 14966595743) (lf 9150666024534118629430) (lf 14966595743) (lf 14966595743)) (node (lf 12027736550504854511622) (lf 792716004769005590) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 1071986469458690250) (lf 1053959969609433174))) (node (node (node (lf 1122439) (lf 819749693805658152) (lf 1122439) (lf 1122439)) (node (lf 7046832169) (lf 1103458883646619656) (lf 7046832169) (lf 7046832169)) (node (lf 1761491) (lf 8191264189316566958122) (lf 1761491) (lf 1761491)) (lf 16712130743)) (node (node (lf 5436219409) (lf 7822230229749414133804) (lf 5436219409) (lf 5436219409)) (node (lf 3288702993) (lf 134700912672800) (lf 3288702993) (lf 3288702993)) (lf 1843421) (lf 3227941)) (node (node (lf 972865490509791368) (lf 8412679166894570913844) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 105015911309471) (lf 7969714092754625363980) (lf 105015911309471) (lf 105015911309471)) (lf 1099008066820260036) (lf 810742494416699399)) (node (node (lf 15100813457) (lf 8486457149184428113996) (lf 15100813457) (lf 15100813457)) (node (lf 13289160840) (lf 6272631660065350516762) (lf 13289160840) (lf 13289160840)) (lf 1957999) (lf 1053968763756265483))) (node (node (node (lf 1155085) (lf 1116991671687872552) (lf 1155085) (lf 1155085)) (node (lf 837765199746654370) (lf 1103463281961631756) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 1761367) (lf 999895880608383024) (lf 1761367) (lf 1761367)) (lf 2105565)) (node (node (lf 14161240211) (lf 9150503889449974857772) (lf 14161240211) (lf 14161240211)) (node (lf 3557187605) (lf 134701986218032) (lf 3557187605) (lf 3557187605)) (lf 15101321431) (lf 3227975)) (node (node (lf 1286173) (lf 9150639001836842729524) (lf 1286173) (lf 1286173)) (node (lf 13624713411) (lf 909804095912099852) (lf 13624713411) (lf 13624713411)) (lf 135805726941351) (lf 1008905281637974068)) (node (node (lf 55528894275619) (lf 8634040113371674230868) (lf 55528894275619) (lf 55528894275619)) (node (lf 44535388921925) (lf 7969741125347505913888) (lf 44535388921925) (lf 44535388921925)) (lf 1080995317645164718) (lf 1116978477548240924))))) (node (node (node (node (node (lf 286725) (lf 8633850931400998748188) (lf 286725) (lf 286725)) (node (lf 55528894275589) (lf 8634085149367948017748) (lf 55528894275589) (lf 55528894275589)) (node (lf 43985633099788) (lf 792721502327144480) (lf 43985633099788) (lf 43985633099788)) (lf 62129856716849)) (node (node (lf 81000833945388945089052676) (lf 1008906378532012072) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1417261) (lf 1103473177566429196) (lf 1417261) (lf 1417261)) (node (lf 4353854988144777773126) (lf 999895881279586352) (lf 4353854988144777773126) (lf 4353854988144777773126)) (lf 7449862207)) (node (node (lf 10182836931262867980292) (lf 8634031084182186917932) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 134152566636692) (lf 134703328395332) (lf 134152566636692) (lf 134152566636692)) (lf 14967038159) (lf 3342667)) (node (node (lf 17594132414484) (lf 9150422830154240180278) (lf 17594132414484) (lf 17594132414484)) (node (lf 15235342531) (lf 8781623033578455236620) (lf 15235342531) (lf 15235342531)) (lf 1071983720075411622) (lf 1053941275965161483))) (node (node (node (lf 1335443) (lf 8264979100320919928860) (lf 1335443) (lf 1335443)) (node (lf 56628540153895) (lf 8855446079352376918102) (lf 56628540153895) (lf 56628540153895)) (node (lf 7449747535) (lf 7969759141945038684196) (lf 7449747535) (lf 7449747535)) (lf 974899)) (node (node (lf 918828892453707908) (lf 1035944469373550632) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1062946280693907620) (lf 1103478675661520916) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14564384981) (lf 1071965570347958342) (lf 14564384981) (lf 14564384981)) (lf 3260681)) (node (node (lf 117110136348821) (lf 7896026217641687826484) (lf 117110136348821) (lf 117110136348821)) (node (lf 450601) (lf 6051252706886319079432) (lf 450601) (lf 450601)) (lf 1013431976714764448) (lf 116557292929035)) (node (node (lf 4228128799) (lf 8634085132875273601078) (lf 4228128799) (lf 4228128799)) (node (lf 15369674949) (lf 6125057705276382412822) (lf 15369674949) (lf 15369674949)) (lf 1925227) (lf 1008922873824018516))) (node (node (node (lf 11074117765) (lf 9150593952646429409308) (lf 11074117765) (lf 11074117765)) (node (lf 3288670247) (lf 9150621011627589025888) (lf 3288670247) (lf 3288670247)) (node (lf 12396716465226540220432) (lf 7969849215037097885734) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 2023543)) (node (node (lf 1695903) (lf 1053967664244621352) (lf 1695903) (lf 1695903)) (node (lf 12819243183) (lf 1103489671180615706) (lf 12819243183) (lf 12819243183)) (lf 14832787611) (lf 3227927)) (node (node (lf 10805764245) (lf 8486421107193269551156) (lf 10805764245) (lf 10805764245)) (node (lf 12752216218) (lf 7969849198544423469064) (lf 12752216218) (lf 12752216218)) (lf 15772442819) (lf 1116978478555529244)) (node (node (lf 14966579351) (lf 8634040099078023069754) (lf 14966579351) (lf 14966579351)) (node (lf 15503843527) (lf 8781505945485701529622) (lf 15503843527) (lf 15503843527)) (lf 16175177963) (lf 1035951066443415563))) (node (node (node (lf 9740061023700435124228) (lf 1116987273641295912) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 58827026571307) (lf 1103472077786349576) (lf 58827026571307) (lf 58827026571307)) (node (lf 46734814781461) (lf 855780693203468336) (lf 46734814781461) (lf 46734814781461)) (lf 8121147497)) (node (node (lf 11879456905) (lf 8633886968994110799916) (lf 11879456905) (lf 11879456905)) (node (lf 132503030833297) (lf 1103489671851704356) (lf 132503030833297) (lf 132503030833297)) (lf 15101305037) (lf 3260711)) (node (node (lf 1269787) (lf 8634085131775761973300) (lf 1269787) (lf 1269787)) (node (lf 860289795624386718) (lf 7453232280287582666764) (lf 860289795624386718) (lf 860289795624386718)) (lf 1892455) (lf 1008900880973791243)) (node (node (lf 3422855203) (lf 8634085144969901506636) (lf 3422855203) (lf 3422855203)) (node (lf 99740291179273090748661770) (lf 7453250302382673575962) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 7449960495) (lf 1080992562489983082)))) (node (node (node (node (lf 548875) (lf 7822230220953321111580) (lf 548875) (lf 548875)) (node (lf 125905692565667) (lf 8634103163766457532500) (lf 125905692565667) (lf 125905692565667)) (node (lf 112713566560397) (lf 7969885240535582031904) (lf 112713566560397) (lf 112713566560397)) (lf 62129789599792)) (node (node (lf 112709673787525) (lf 1080963973643681832) (lf 112709673787525) (lf 112709673787525)) (node (lf 26941055082509) (lf 1103490769752735756) (lf 26941055082509) (lf 26941055082509)) (node (lf 9076798002144061571270) (lf 891817186803892286) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 7382745150)) (node (node (lf 14295408787) (lf 8634085127377715462188) (lf 14295408787) (lf 14295408787)) (node (lf 3691307031) (lf 134704670638160) (lf 3691307031) (lf 3691307031)) (lf 53332690018385) (lf 3342673)) (node (node (lf 88521223397525) (lf 8633995060882726027318) (lf 88521223397525) (lf 88521223397525)) (node (lf 1613893) (lf 765693307493105684) (lf 1613893) (lf 1613893)) (lf 62129454243941) (lf 954863185621057590))) (node (node (node (lf 872488965) (lf 8486421093999130017820) (lf 872488965) (lf 872488965)) (node (lf 88859811120685952352403462) (lf 8855464093750886432854) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6375989319) (lf 7969786163542802956324) (lf 6375989319) (lf 6375989319)) (lf 64877763379250)) (node (node (lf 385035) (lf 1008923970718318632) (lf 385035) (lf 385035)) (node (lf 1433647) (lf 1103492969312894996) (lf 1433647) (lf 1433647)) (node (lf 16711885015) (lf 111057654382666) (lf 16711885015) (lf 16711885015)) (lf 3195149)) (node (node (lf 10256632915856606773254) (lf 8633895980591412068404) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 991285) (lf 6125057697579801018376) (lf 991285) (lf 991285)) (lf 1153045214430691488) (lf 810733698323546123)) (node (node (lf 6375596059) (lf 8634103147273783115830) (lf 6375596059) (lf 6375596059)) (node (lf 117111747289221) (lf 8781397859094644441110) (lf 117111747289221) (lf 117111747289221)) (lf 60480320782378) (lf 1053958870097805396))) (node (node (node (lf 13221798021) (lf 9150611967044938924060) (lf 13221798021) (lf 13221798021)) (node (lf 57727112241161) (lf 8855473108646722584676) (lf 57727112241161) (lf 57727112241161)) (node (lf 5704933443) (lf 8191327237512327004198) (lf 5704933443) (lf 5704933443)) (lf 974951)) (node (node (lf 1140957193) (lf 1080990361923141672) (lf 1140957193) (lf 1140957193)) (node (lf 16040452267) (lf 1103472079396962336) (lf 16040452267) (lf 16040452267)) (lf 14966939803) (lf 3162395)) (node (node (lf 14563942551) (lf 8265096207105371308084) (lf 14563942551) (lf 14563942551)) (node (lf 4228341815) (lf 8781623031379431981064) (lf 4228341815) (lf 4228341815)) (lf 57731139018789) (lf 117656804573224)) (node (node (lf 10625756950164884652048) (lf 8634085135074296856634) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 8486466157489704943750) (lf 82470352060438) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16175177957) (lf 1117015861950873696))) (node (node (node (lf 1188972292932182022) (lf 954862082686615592) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 102816082665643) (lf 1103489669972656136) (lf 102816082665643) (lf 102816082665643)) (node (lf 46734747664404) (lf 7969885249331675054128) (lf 46734747664404) (lf 46734747664404)) (lf 141303956299993)) (node (node (lf 1543675923) (lf 8486322023603420708908) (lf 1543675923) (lf 1543675923)) (node (lf 131953275027600) (lf 1103500666968145956) (lf 131953275027600) (lf 131953275027600)) (lf 14832738461) (lf 3326251)) (node (node (lf 10671595675) (lf 8634103146174271488052) (lf 10671595675) (lf 10671595675)) (node (lf 401441) (lf 7969786150348663422988) (lf 401441) (lf 401441)) (lf 61029808365639) (lf 1053936877918584843)) (node (node (lf 11476967587) (lf 9150611993433217990732) (lf 11476967587) (lf 11476967587)) (node (lf 129206375243971) (lf 909811792493494298) (lf 129206375243971) (lf 129206375243971)) (lf 132507192058063) (lf 774704900767809564)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8486313007608072929308) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125905692565637) (lf 8855473099850629562452) (lf 125905692565637) (lf 125905692565637)) (node (lf 1062962225558880396) (lf 1071944679627030560) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 140753663541484)) (node (node (lf 95118293049477) (lf 1116994970222805032) (lf 95118293049477) (lf 95118293049477)) (node (lf 26391299260428) (lf 1103503963892465676) (lf 26391299260428) (lf 26391299260428)) (node (lf 9076798002144061472918) (lf 104460584615998) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 141303889133792)) (node (node (lf 10537312389) (lf 9150611975841031946284) (lf 10537312389) (lf 10537312389)) (node (lf 135801968320663) (lf 1103503968992739416) (lf 135801968320663) (lf 135801968320663)) (lf 53332622901328) (lf 3309929)) (node (node (lf 121506840682637) (lf 8634031089679745056822) (lf 121506840682637) (lf 121506840682637)) (node (lf 14295802051) (lf 81370840432660) (lf 14295802051) (lf 14295802051)) (lf 62129454243881) (lf 1116992771199516683))) (node (node (node (lf 4630618117) (lf 8486457122796149047324) (lf 4630618117) (lf 4630618117)) (node (lf 819750800901554310) (lf 8855491115348650704982) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14966972619) (lf 7969849213937586257956) (lf 14966972619) (lf 14966972619)) (lf 2023651)) (node (node (lf 1187975) (lf 1080981565829988392) (lf 1187975) (lf 1187975)) (node (lf 3154468903) (lf 1103512760522489876) (lf 3154468903) (lf 3154468903)) (node (lf 16711885013) (lf 1071975465952673872) (lf 16711885013) (lf 16711885013)) (lf 3244303)) (node (node (lf 10671546515) (lf 8412553066105004310580) (lf 10671546515) (lf 10671546515)) (node (lf 1531963) (lf 6494001586253917896712) (lf 1531963) (lf 1531963)) (lf 7181492323) (lf 963856091224653852)) (node (node (lf 10805829787) (lf 8855473083357955145782) (lf 10805829787) (lf 10805829787)) (node (lf 1630279) (lf 7305703369191469744150) (lf 1630279) (lf 1630279)) (lf 131407411962027) (lf 1117009264881107028))) (node (node (node (lf 188423) (lf 9150638988642703196188) (lf 188423) (lf 188423)) (node (lf 7046766629) (lf 9150639029324633423974) (lf 7046766629) (lf 7046766629)) (node (lf 1745107) (lf 7969849217236121141290) (lf 1745107) (lf 1745107)) (lf 7986798647)) (node (node (lf 3288473609) (lf 1117024657037197352) (lf 3288473609) (lf 3288473609)) (node (lf 1450033) (lf 134700912476192) (lf 1450033) (lf 1450033)) (lf 122060556288154) (lf 3277089)) (node (node (lf 14563844233) (lf 8855392017465150701620) (lf 14563844233) (lf 14563844233)) (node (lf 34638576148527) (lf 7453178237092054122508) (lf 34638576148527) (lf 34638576148527)) (lf 57181383196708) (lf 136347495235591)) (node (node (lf 10805813393) (lf 9150620990736868098106) (lf 10805813393) (lf 10805813393)) (node (lf 14564237449) (lf 8781623039076013375510) (lf 14564237449) (lf 14564237449)) (lf 15906676909) (lf 1080989262411497483))) (node (node (node (lf 221195) (lf 1035926877187244072) (lf 221195) (lf 221195)) (node (lf 129205167038635) (lf 1103503963624030216) (lf 129205167038635) (lf 129205167038635)) (node (lf 9002984002601856041108) (lf 7969903263730184568880) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 140754200461528)) (node (node (lf 10403094675) (lf 8265060173910305767468) (lf 10403094675) (lf 10403094675)) (node (lf 3959873587) (lf 134701315129382) (lf 3959873587) (lf 3959873587)) (lf 6510338079) (lf 3350935)) (node (node (lf 12550660251) (lf 8855473082258443518004) (lf 12550660251) (lf 12550660251)) (node (lf 5033730115) (lf 7969849200743446724620) (lf 5033730115) (lf 5033730115)) (lf 131407143526567) (lf 918833285130780683)) (node (node (lf 15235113123) (lf 9150666036628746534988) (lf 15235113123) (lf 15235113123)) (node (lf 15772246211) (lf 6494001599448057430048) (lf 15772246211) (lf 15772246211)) (lf 1080995317913796814) (lf 1026906483658653724)))) (node (node (node (node (lf 1597573) (lf 7822239228152575868956) (lf 1597573) (lf 1597573)) (node (lf 1026915284114751620) (lf 9150666041026793046100) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1695823) (lf 1071944679627227168) (lf 1695823) (lf 1695823)) (lf 140753663541424)) (node (node (lf 774704907479523460) (lf 1117004865827602472) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 130303739125901) (lf 1103469879568367636) (lf 130303739125901) (lf 130303739125901)) (node (lf 66526426882133) (lf 1071961172301643838) (lf 66526426882133) (lf 66526426882133)) (lf 3318163)) (node (node (lf 14295408773) (lf 8855491092258906521644) (lf 14295408773) (lf 14295408773)) (node (lf 135252212498582) (lf 6124949611188743929864) (lf 135252212498582) (lf 135252212498582)) (lf 123710025212065) (lf 3187075)) (node (node (lf 990879889489035404) (lf 8634040096878999814198) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 125908377182403) (lf 7010456384819777716246) (lf 125908377182403) (lf 125908377182403)) (lf 66527500738601) (lf 1035940071326973963))) (node (node (node (lf 10000343173) (lf 8634040082585348653084) (lf 10000343173) (lf 10000343173)) (node (lf 26940786663461) (lf 8634103170363527299168) (lf 26940786663461) (lf 26940786663461)) (node (lf 16040845519) (lf 7969786164642314584102) (lf 16040845519) (lf 16040845519)) (lf 2040053)) (node (node (lf 1302663) (lf 1053965465221333032) (lf 1302663) (lf 1302663)) (node (lf 7449468967) (lf 134700241387542) (lf 7449468967) (lf 7449468967)) (node (lf 1843417) (lf 1071978764487688286) (lf 1843417) (lf 1843417)) (lf 3195157)) (node (node (lf 14429708439) (lf 7822338320538517733428) (lf 14429708439) (lf 14429708439)) (node (lf 34088820228122) (lf 7453277314084833198088) (lf 34088820228122) (lf 34088820228122)) (lf 15369789603) (lf 1035913683047514123)) (node (node (lf 10671579287) (lf 8265096210403906191418) (lf 10671579287) (lf 10671579287)) (node (lf 13893165251) (lf 8781442895090918227990) (lf 13893165251) (lf 13893165251)) (lf 1071986469458690218) (lf 1080981567373705302))) (node (node (node (lf 1237127) (lf 954857684640038952) (lf 1237127) (lf 1237127)) (node (lf 57727649128457) (lf 1103463281693196296) (lf 57727649128457) (lf 57727649128457)) (node (lf 14430134467) (lf 909820590197129258) (lf 14430134467) (lf 14430134467)) (lf 16577781975)) (node (node (lf 9731940489) (lf 7896017206044386557996) (lf 9731940489) (lf 9731940489)) (node (lf 7583703085) (lf 1103512761327796256) (lf 7583703085) (lf 7583703085)) (lf 1810645) (lf 3260709)) (node (node (lf 118757994446996) (lf 8634040095779488186420) (lf 118757994446996) (lf 118757994446996)) (node (lf 105015844192430) (lf 6272631652368769122316) (lf 105015844192430) (lf 105015844192430)) (lf 1099008066820260004) (lf 810742499986800684)) (node (node (lf 1008894837821505680) (lf 8634031101774372962380) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 118760544960648) (lf 7453223280784909303834) (lf 118760544960648) (lf 118760544960648)) (lf 7584211051) (lf 1080990363466727526))) (node (node (node (lf 42334217707533) (lf 837769590141796392) (lf 42334217707533) (lf 42334217707533)) (node (lf 1053937981860438178) (lf 1103464381473275916) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 52232775721031) (lf 96764003221552) (lf 52232775721031) (lf 52232775721031)) (lf 2007277)) (node (node (lf 945840594210685075) (lf 7896161321232462676012) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 3557072917) (lf 1103500667773452336) (lf 3557072917) (lf 3557072917)) (lf 15101321423) (lf 3260743)) (node (node (lf 18143888236565) (lf 9150666023434607001652) (lf 18143888236565) (lf 18143888236565)) (node (lf 14161584323) (lf 8191264172823892541452) (lf 14161584323) (lf 14161584323)) (lf 131407143297191) (lf 1008905279020367883)) (node (node (lf 29140078370853) (lf 8855401042256591503444) (lf 29140078370853) (lf 29140078370853)) (node (lf 44535388921869) (lf 747685506053357600) (lf 44535388921869) (lf 44535388921869)) (lf 1076488969238724782) (lf 6641602571436743295004))))) (node (node (node (node (node (lf 548869) (lf 9150359765465805717532) (lf 548869) (lf 548869)) (node (lf 88253503491431971867082756) (lf 8855446078252865290324) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 42336164282380) (lf 8781442900588476366880) (lf 42336164282380) (lf 42336164282380)) (lf 62129454063665)) (node (node (lf 81000834017446539126980612) (lf 1026920777309929512) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941055131685) (lf 1103475376589717516) (lf 26941055131685) (lf 26941055131685)) (node (lf 4353854988144777773078) (lf 1071953475720249392) (lf 4353854988144777773078) (lf 4353854988144777773078)) (lf 7919747166)) (node (node (lf 10182981059645083369476) (lf 9150539918246993887276) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1499191) (lf 1103503967650562116) (lf 1499191) (lf 1499191)) (lf 14967038111) (lf 3178833)) (node (node (lf 17594132414476) (lf 7822338321638029361206) (lf 17594132414476) (lf 17594132414476)) (node (lf 14161633475) (lf 720657309608706068) (lf 14161633475) (lf 14161633475)) (lf 1108012517094375590) (lf 1080962875676033076))) (node (node (node (lf 1597587) (lf 8412553052910864777244) (lf 1597587) (lf 1597587)) (node (lf 88858040197222780681601030) (lf 9150593984532266614870) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5302214727) (lf 7010555471708161441828) (lf 5302214727) (lf 5302214727)) (lf 811091)) (node (node (lf 139275) (lf 1053958868151468072) (lf 139275) (lf 139275)) (node (lf 1062946280693907596) (lf 1103486372243030036) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14564384981) (lf 8191327255104513048646) (lf 14564384981) (lf 14564384981)) (lf 3293449)) (node (node (lf 117110136283269) (lf 8264961099116549947444) (lf 117110136283269) (lf 117110136283269)) (node (lf 991287) (lf 6125039683181291503624) (lf 991287) (lf 991287)) (lf 9445746397716005191840) (lf 125353386082315)) (node (node (lf 6375612447) (lf 8855446061760190873654) (lf 6375612447) (lf 6375612447)) (node (lf 14295801989) (lf 7010501420816051503126) (lf 14295801989) (lf 14295801989)) (lf 61030076604459) (lf 1026937272333533268))) (node (node (node (lf 13221601413) (lf 8486529180390187106332) (lf 13221601413) (lf 13221601413)) (node (lf 26940786663433) (lf 8855491120846208843872) (lf 26940786663433) (lf 26940786663433)) (node (lf 12396716473473078771728) (lf 8191210143922015158310) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 991351)) (node (node (lf 1695919) (lf 1080989262411497512) (lf 1695919) (lf 1695919)) (node (lf 16040468655) (lf 134700509823002) (lf 16040468655) (lf 16040468655)) (lf 14832722075) (lf 3277079)) (node (node (lf 10134659209) (lf 8633995059783214399540) (lf 10134659209) (lf 10134659209)) (node (lf 104466155389082) (lf 8191246156226359771144) (lf 104466155389082) (lf 104466155389082)) (lf 15772442787) (lf 94560953106443)) (node (node (lf 14966841503) (lf 8855401027962940342330) (lf 14966841503) (lf 14966841503)) (node (lf 15503909063) (lf 891795196571336726) (lf 15503909063) (lf 15503909063)) (lf 15906726117) (lf 1053965467167572064))) (node (node (node (lf 1188959098322862084) (lf 819754091852234792) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 58827831877675) (lf 1103473177297993736) (lf 58827831877675) (lf 58827831877675)) (node (lf 48933972254741) (lf 8781505959779352690736) (lf 48933972254741) (lf 48933972254741)) (lf 8121147481)) (node (node (lf 11879587985) (lf 9150395803058917769260) (lf 11879587985) (lf 11879587985)) (node (lf 97318457409680) (lf 1103490771363348516) (lf 97318457409680) (lf 97318457409680)) (lf 15101304989) (lf 3309863)) (node (node (lf 85231410240267290920763402) (lf 8855446060660679245876) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 516145) (lf 7453250294686092181516) (lf 516145) (lf 516145)) (lf 61029942616135) (lf 1026915279751708683)) (node (node (lf 6644080675) (lf 9150593979034708475980) (lf 6644080675) (lf 6644080675)) (node (lf 12175328513094792527882) (lf 765696606027989018) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 132507192090855) (lf 1080992560946429963)))) (node (node (node (node (lf 286739) (lf 7896017197248293535772) (lf 286739) (lf 286739)) (node (lf 125906229436579) (lf 8855464092651374805076) (lf 125906229436579) (lf 125906229436579)) (node (lf 130305886871693) (lf 891800694129475616) (lf 130305886871693) (lf 130305886871693)) (lf 62129386946608)) (node (node (lf 95118293082253) (lf 1116992771199516712) (lf 95118293082253) (lf 95118293082253)) (node (lf 26391299309604) (lf 1103492968776024076) (lf 26391299309604) (lf 26391299309604)) (node (lf 8191327264458147414166) (lf 909831583702794302) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 17249018097)) (node (node (lf 99516339626131) (lf 9150593961442522431532) (lf 99516339626131) (lf 99516339626131)) (node (lf 34638307581975) (lf 134705073340496) (lf 34638307581975) (lf 34638307581975)) (lf 53332690018337) (lf 3318163)) (node (node (lf 88521223397517) (lf 9150503894947532996662) (lf 88521223397517) (lf 88521223397517)) (node (lf 55531042086981) (lf 792714905257377812) (lf 55531042086981) (lf 55531042086981)) (lf 66527500755045) (lf 963870384875814966))) (node (node (node (lf 1409359877) (lf 8633995046589074866204) (lf 1409359877) (lf 1409359877)) (node (lf 100617059360931) (lf 9150611998930776129622) (lf 100617059360931) (lf 100617059360931)) (node (lf 7449731143) (lf 792723701350400036) (lf 7449731143) (lf 7449731143)) (lf 2023669)) (node (node (lf 647179) (lf 1026938369496236072) (lf 647179) (lf 647179)) (node (lf 3288719403) (lf 134700107169812) (lf 3288719403) (lf 3288719403)) (node (lf 1777879) (lf 8781623067663315697738) (lf 1777879) (lf 1777879)) (lf 3244301)) (node (node (lf 10256777031044682629126) (lf 8855256909476329340980) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 8120606761) (lf 7453223270889304653832) (lf 8120606761) (lf 8120606761)) (lf 1859683) (lf 819740903148535836)) (node (node (lf 4228112407) (lf 8855464076158700388406) (lf 4228112407) (lf 4228112407)) (node (lf 125907840311429) (lf 765694405394120726) (lf 125907840311429) (lf 125907840311429)) (lf 58830449360938) (lf 1053958868151468043))) (node (node (node (lf 7231862348606289805445) (lf 8634112140179386712092) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3288670245) (lf 9150621013826612281444) (lf 3288670245) (lf 3288670245)) (node (lf 5704933395) (lf 972868785957175334) (lf 5704933395) (lf 5704933395)) (lf 974935)) (node (node (lf 2214731789) (lf 1117019159478976552) (lf 2214731789) (lf 2214731789)) (node (lf 12819226791) (lf 1103475377931894816) (lf 12819226791) (lf 12819226791)) (lf 14161633435) (lf 3195163)) (node (node (lf 14563860617) (lf 8412670159695316156468) (lf 14563860617) (lf 14563860617)) (node (lf 516155) (lf 5903624713299868942348) (lf 516155) (lf 516155)) (lf 57181383442500) (lf 123154362794024)) (node (node (lf 10805829789) (lf 8855446063959214129210) (lf 10805829789) (lf 10805829789)) (node (lf 14564253893) (lf 1071939182068891670) (lf 14564253893) (lf 14564253893)) (lf 16175177933) (lf 1035953265466703883))) (node (node (node (lf 1122437) (lf 963869282075574312) (lf 1122437) (lf 1122437)) (node (lf 129204361732267) (lf 1103490769484300296) (lf 129204361732267) (lf 129204361732267)) (node (lf 48384216432660) (lf 8191246178216592326704) (lf 48384216432660) (lf 48384216432660)) (lf 1153058410315284696)) (node (node (lf 1812111379) (lf 8633895976193365557292) (lf 1812111379) (lf 1812111379)) (node (lf 131953275011216) (lf 1103503965503078436) (lf 131953275011216) (lf 131953275011216)) (lf 1826911) (lf 3178801)) (node (node (lf 102814874558611) (lf 8855464075059188760628) (lf 102814874558611) (lf 102814874558611)) (node (lf 4161142816) (lf 792710507210866700) (lf 4161142816) (lf 4161142816)) (lf 61029808136231) (lf 1080958476085461003)) (node (node (lf 15235063971) (lf 8634112166567665778764) (lf 15235063971) (lf 15235063971)) (node (lf 15772262603) (lf 8191327230915257237530) (lf 15772262603) (lf 15772262603)) (lf 132507192058031) (lf 810733698323644444)))) (node (node (node (node (lf 1106053) (lf 8633886960198017777692) (lf 1106053) (lf 1106053)) (node (lf 125906229436549) (lf 9150621005030519259220) (lf 125906229436549) (lf 125906229436549)) (node (lf 1062970472097464460) (lf 8191327234213792120864) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 1153054011731837104)) (node (node (lf 112710479093893) (lf 954875276826345512) (lf 112710479093893) (lf 112710479093893)) (node (lf 97318390292645) (lf 134699570495500) (lf 97318390292645) (lf 97318390292645)) (node (lf 9076798001593970114710) (lf 1071961172301447230) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3187075)) (node (node (lf 12147990677) (lf 8634112148975479734316) (lf 12147990677) (lf 12147990677)) (node (lf 104465886920854) (lf 134704670769240) (lf 104465886920854) (lf 104465886920854)) (lf 53332622901280) (lf 3342697)) (node (node (lf 990879889489084564) (lf 8855392018564662329398) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 15369543875) (lf 972858890352525332) (lf 15369543875) (lf 15369543875)) (lf 66527500754985) (lf 954865381221548043))) (node (node (node (lf 2483200005) (lf 8634031075386093895708) (lf 2483200005) (lf 2483200005)) (node (lf 1035923583015338118) (lf 9150639020528540401750) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16040714443) (lf 972867686445547556) (lf 16040714443) (lf 16040714443)) (lf 2023635)) (node (node (lf 1302673) (lf 1117010363385823272) (lf 1302673) (lf 1302673)) (node (lf 4228243499) (lf 1103469879702585366) (lf 4228243499) (lf 4228243499)) (node (lf 1777877) (lf 130849266532432) (lf 1777877) (lf 1777877)) (lf 3260687)) (node (node (lf 12282159251) (lf 8633913994989921583156) (lf 12282159251) (lf 12282159251)) (node (lf 34638576050203) (lf 7969741112153366380552) (lf 34638576050203) (lf 34638576050203)) (lf 15504023779) (lf 1008892087498440732)) (node (node (lf 10805829783) (lf 9150620988537844842550) (lf 10805829783) (lf 10805829783)) (node (lf 12027664488512300269574) (lf 7969786155846221561878) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 131407411765419) (lf 1008923973335646294))) (node (node (node (lf 319495) (lf 9150666010240467468316) (lf 319495) (lf 319495)) (node (lf 57727112224777) (lf 9150666050922397696102) (lf 57727112224777) (lf 57727112224777)) (node (lf 14295916739) (lf 891806191687614506) (lf 14295916739) (lf 14295916739)) (lf 16712130791)) (node (node (lf 5435957257) (lf 6715425585324827770924) (lf 5435957257) (lf 5435957257)) (node (lf 3288703017) (lf 1103500666699710496) (lf 3288703017) (lf 3288703017)) (lf 120960373571738) (lf 3178789)) (node (node (lf 14563942537) (lf 9150539922645040398388) (lf 14563942537) (lf 14563942537)) (node (lf 4228341815) (lf 6493974566855176880140) (lf 4228341815) (lf 4228341815)) (lf 125909316706469) (lf 136348502523944)) (node (node (lf 15100813469) (lf 9150639005135377612858) (lf 15100813469) (lf 15100813469)) (node (lf 14497136836) (lf 1071939182069088278) (lf 14497136836) (lf 14497136836)) (lf 15906480301) (lf 1117018060974129252))) (node (node (node (lf 352267) (lf 1053941275965161512) (lf 352267) (lf 352267)) (node (lf 102816082649251) (lf 134699302060040) (lf 102816082649251) (lf 102816082649251)) (node (lf 9003002017000365523092) (lf 909823888732012592) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2105589)) (node (node (lf 14161191059) (lf 8486421102795223040044) (lf 14161191059) (lf 14161191059)) (node (lf 1482805) (lf 134701583564842) (lf 1482805) (lf 1482805)) (lf 6376054863) (lf 3195205)) (node (node (lf 12550627475) (lf 9150620987438333214772) (lf 12550627475) (lf 12550627475)) (node (lf 5033746499) (lf 7453376395475658784780) (lf 5033746499) (lf 5033746499)) (lf 127008828350631) (lf 954862082686615563)) (node (node (lf 1017906985415508131) (lf 8412679184486756958292) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 1053955576194228418) (lf 7010510433512864399392) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 1080995317913796782) (lf 1035913683047612444)))) (node (node (node (node (lf 1204359) (lf 8412535038512355262492) (lf 1204359) (lf 1204359)) (node (lf 1026919682161262724) (lf 8412724221582542372950) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 5436465227) (lf 7010510435711887654948) (lf 5436465227) (lf 5436465227)) (lf 140753663525040)) (node (node (lf 918820095555379332) (lf 963886874261880872) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 97318390243469) (lf 1103472078591655956) (lf 97318390243469) (lf 97318390243469)) (node (lf 66526963769431) (lf 8781623064364780814404) (lf 66526963769431) (lf 66526963769431)) (lf 3178761)) (node (node (lf 14295670933) (lf 9150638997438796218412) (lf 14295670933) (lf 14295670933)) (node (lf 1107989974220062870) (lf 7453115184498247565320) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 123710025179297) (lf 3219847)) (node (node (lf 1302559) (lf 8855401025763917086774) (lf 1302559) (lf 1302559)) (node (lf 14295867589) (lf 7010483406417541988374) (lf 14295867589) (lf 14295867589)) (lf 66528037642281) (lf 1053954470104891403))) (node (node (node (lf 11074084997) (lf 9150548916650155622428) (lf 11074084997) (lf 11074084997)) (node (lf 2751782949) (lf 8855464099248444571744) (lf 2751782949) (lf 2751782949)) (node (lf 62128917192781) (lf 792724800862027814) (lf 62128917192781) (lf 62128917192781)) (lf 2007269)) (node (node (lf 1433735) (lf 1080987063388209192) (lf 1433735) (lf 1433735)) (node (lf 7449600047) (lf 1103469879971020826) (lf 7449600047) (lf 7449600047)) (lf 16711950553) (lf 3277077)) (node (node (lf 14429905047) (lf 7896125296833490157620) (lf 14429905047) (lf 14429905047)) (node (lf 32438948806682) (lf 7969786148149640167432) (lf 32438948806682) (lf 32438948806682)) (lf 15772475619) (lf 1053928083772227612)) (node (node (lf 12819095707) (lf 8634031091878768312378) (lf 12819095707) (lf 12819095707)) (node (lf 14430036163) (lf 7969849206241004863510) (lf 14430036163) (lf 14430036163)) (lf 1071986469458493610) (lf 1117010364392734806))) (node (node (node (lf 1368199) (lf 963864884028997672) (lf 1368199) (lf 1368199)) (node (lf 7046766601) (lf 1103464381204840456) (lf 7046766601) (lf 7046766601)) (node (lf 14430134419) (lf 972870984980430890) (lf 14430134419) (lf 14430134419)) (lf 16577781943)) (node (node (lf 10805715085) (lf 8264952087519248678956) (lf 10805715085) (lf 10805715085)) (node (lf 7583703081) (lf 1103473179177041956) (lf 7583703081) (lf 7583703081)) (lf 1810637) (lf 3309861)) (node (node (lf 118757323341960) (lf 9150548929844295155764) (lf 118757323341960) (lf 118757323341960)) (node (lf 105015844192414) (lf 7010501415318493364236) (lf 105015844192414) (lf 105015844192414)) (lf 1099004218327990436) (lf 810742494416699403)) (node (node (lf 1335331) (lf 9150539935839179931724) (lf 1335331) (lf 1335331)) (node (lf 14497136776) (lf 7453232287984164061210) (lf 14497136776) (lf 14497136776)) (lf 7584211047) (lf 1080990361923141643))) (node (node (node (lf 42333143932933) (lf 918834384642424872) (lf 42333143932933) (lf 42333143932933)) (node (lf 1053944579064430763) (lf 1103466580496564236) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 52232775720983) (lf 1071953475720052784) (lf 52232775720983) (lf 52232775720983)) (lf 2007261)) (node (node (lf 1220629) (lf 8265096202707324796972) (lf 1220629) (lf 1220629)) (node (lf 29140413874196) (lf 134702925742142) (lf 29140413874196) (lf 29140413874196)) (lf 15101321375) (lf 3293511)) (node (node (lf 18143888236557) (lf 7822257256844736544822) (lf 18143888236557) (lf 18143888236557)) (node (lf 15235326147) (lf 909804097522712588) (lf 15235326147) (lf 15235326147)) (lf 135805189808295) (lf 1026919680147488820)) (node (node (lf 55528357437477) (lf 9150548947436481200212) (lf 55528357437477) (lf 55528357437477)) (node (lf 42336231399437) (lf 7453250305681208459296) (lf 42336231399437) (lf 42336231399437)) (lf 1974385) (lf 7527046286976412385308))))))
set_option maxRecDepth 524288 in
private def p27730 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17a62f480c8820b03cc0a14037806e0bf40824dc7887a36e2672c2d319c9371629c85c09b8717142e04dc185e60ce26dfc401010936f62b58b7e9b77144c0e646d18e1e1b426dcc2d30bf536de1fc844486f30de41e646b18d62020a6c3cce90441335666a86e89afb172434146c7861a1c0c3638d409ad7172c1534d3b80ca34ec6a04d4f85a60d8a66dc68f19b91b6e10386db0dd1335637187028e3f353c1dc46ab8d460192111c0730d55015e02b822280d30164034471d82363352113c423044d0f9e03c83e68e3701cc6b5471981ce336a38bc0731b0d0196029806480d7014c035416780ea059a043c073010d09ae03b826a82d301d40b443b980b20ee2041c07301050f9603c83e4876f01641db43bb80b20eea115c057045508b602b822c8453015c114413380aa04ca097c055025d04c602a8130825b0154096408580e6021238ac43f080519be31e866e8e271c6c38946db8e361b6a387c71d1af91bd637a87168e1b1bd438646f78e1e1c5236fc70f0dbd1bce38c86f28dab1c6436a40158e3e005236cc71f0ded1a6638f86d8802b1a6400a470380ae1c0a6a0c0f100aa35026b0c05f1ac119d631e867486ff18f41bf455d8c7e157211ac05f046908e602f8238846f017c11b423b80be08ea239c64108e5050e02e81428ab718fc2ad45638c7e158a2afc63f0abd158631f856088f3190423c44758c8211d2238c64108e111de3208476860b190c18246718c7a19c26dac6571a290c0632183009b6715140154db18d2a1a0a6d7c5d7054919be25686590cdd2fe61b58bf89b5b175c20843cd80c20f326d5c5091b53116c26b4da783520c3400147058dea1c12366c71d0d99369601383b29b4706dc0644da180520eca6cfc1eb0439367609e84929b370f1c2494d99859a17f26cbc4bd0a591aae35580869b2b039406446bf8e321afa6a4c6e50d3d34d625e85228e070ad469a46fb8e3e1c0a35ac2c101911ace17280c88167011c04f406781663524097400781661acc35a871d0e361a7c37d8067000e0eda6c9c0e11b1d364646685e111a1363e02f82c30191363602280a49b170c3c0014d8981760bb26c3c02d010d361635186e89a9b107c0298d4c8e0f02cc359871d0e0e11126c1c2cd05051aee35d80b29b03011c04e43e78b4e0f9a6bfc6a30e1535f635980b280db014c0364223844608a26bdc34f10f934f638384428dcf014c03346c980a600cc03342278a22111a001c05300061c3c3738227001e001469e400380a61a9c36480029af30b1c2fe47018dea1c02355c6ab016535de0f6821899af02cc2238cd70d6535d616386149ae703841734d71809235be0f582189ad7014c0668d6a9adb02dc1734d6b8106019c6b4c6a30d5d34b602f8d2c84d301dc13446eb8932149a358c6eb0e1e1ac26b3c34f13993596070829f05cd1bfe070829f0dfd358e0f882c905051a6e37580150e1e1a6a6b0c2c3046934b61618d2c9abf176c2c14d5d85e60cea6adc32d13ad35663278d5789e21a2a1b2c1bf06c9355616983609aa70bd41ab833a9a67037c699469d81ba1a7248cc61f0bf11b8e38d86e28d471c6c35146ad8e3e1ab2377c6ef05c11bfe022809c8d571acc38e86aa8dc3011c050469d8076027234bc5dd123101a637086e70d2e1a7434f86ff00d1351e35a80b280d3351c0344d518e361bea6a7c6e70e1e1bfa6a6c3770771000e03280030259352e0dc83608d6f1adc05946c58e361b126a4c6c50e361ad235bc6b719da04b26a3c007077135162f088e29a67064c69846c18e3a1b0248ec0b31a661a7a48bc91d0bbe245a6a1c1bf06c135060d4812c9a7f1c7437046cf8e3e1b3a694c0b71a511be615581ed05051b9638e86f88da31b440e646c78d8e1c643724d3d825a019469dc6c10e3a1a7a35ec71f0d791b5e36b8d3983c634de17e8037040d1ae629985a884471b9c059869d0d71086e10d801b044534d60f482268ddf02cc3778d338e3a1aca698c043013934be02f82cf1a5b07ac11a4d2b80be0b3c0f582369a5302e41b04d278c8e1a22692c01d005208621afc3a108210d761af80c306b9348e3308d21827e0c6a68fc641073e13a42384d1d83e618ea68dc13f06393466323868a9a2f045c181c643060519ce31e84ad0ce5345631e868f0cdd344e31e86729a2333a40154d0f8c9e1a2a686c6510d15342e08b863d060534263208453094e13ac08c84729a0f190408f83029a0b012410e4d038c7a195c3384d0181ce0b9a67fc63d0cdd33f6276809103b2066267dc1f5059a09f267cc2c904f933de2e484df07de104267ac63f0ab61a042384cf383da0d22678c345069207b4165827c8ceb1a4433a4cef8dfa33b638c86c699d703040154ce983de18ea673c6150c3e0b1c672c43d0191338e272841686ff195c339437d86fa0dfc31d4ce189ca106a66fc0b5017a077266ec63d0ce9336e1768cd98186077266bc71d0e0d3356085820b0055125616385fa891f125431b848e99a7117422f86330602334610b820f0055333e27686828b6316c4666c2cd04fd332e0f8827a999318cc2eb8a2589ca1a0a503c6390c6e161c2c082d1046927f64fe8a07093a28924fec49f094227f222cc45708b200aa663c21310f1331616e860e869b0bd41a6833899870c9c1988885093e220a660c3270662223265fc2dd051d) (q (ReplayFast.packedGroup 6 0x16c12e8b2704862c9212ec24d04ba2fd2793c29705cd3c9602f805d06393c8e29b8586968709245a14f219c020aa2114c5b70b72160202bc2b100ad01a603482289e3f0d141414f1d857a08a2221c4430d571aac3854bfd980a091c5fe4f1b817602e42fe451f81ce077428f815e9bdf06bc0768dee9e33117478bc3890c753c5605a837b009600aa116c2b50459186630c86790c3937d626f83e91be916ce21b85b31e270e241fb4f1188b61894269816506753c3e02e80c89e1b02040c546498c9219aa785c6610c753c2625a8d1e9e0f14cc2a74f0583723a9a781c6470cd5119631384650aa53c063408199032e010c0504eff8a6e156a204c08108113bf6330848c9df7177435c4ef98a6a16a277bc397075200aa6d2c0191b493bd60ff82d705293bce2598e889de3011c0524eef85aa182a776c4f11dd13bae0168222983f0c2c60f4bad978a0c245d64ee997820c346234ee7887e1452772c2d505293b8e25d8cfe895312a47464ee18c4e0c1476fc0ff08d93b762e686829db713b420b4ed9896e11ca76bc5db0d113b5625783c707b93b4e0818a9e9da314cc2a84ecf805a0192766c267067d35a65f48c0902fe2dd238bc02d0dce35a438b4ecb859207c411b4ec985863b1e0f582369d8b178475a4ec384ce0ce2760c6771d7f07d431d4ebd8c7607d41a4442980f210a43874ebb848207841034eb982360c1275bc1bf068205e275ac64d0d113ace0738eb183720322757c0e703760322756c2c1052e30fe0f6827a96833ab45a08249187d3ab612d824504b22ce2755c45b1c7d3aa629985529bf737ec1db40839ad2020a753c2cb01913a962e485bc80cf01540334ea3851207a41344ea1809a00aa74fc1e3051609a274ec5411d37197c31d4e9981260a9a2b3c42f0ace0ee274bc1bd01f2050a74ac5ab05df0d2c131834285430a8407080a085d30bbc05c82e89d2713b404d819c9cdf39bc749887b0b3625c2749c59f0b3221ca737c97d10f216744b74e55897e19d25d4c30b1751392e29885509c5b112c24d846a9c3f177c3444d0d86a2343270bc59d0cd51f8e27186828fb7138c23847c58cb61a3c33847ab88b6134a3b5c0f502f11d4e2ee86888e7b1d4c3f1873d0d221eac3e2473d8ed61cf403a8073030e07243ed87ab0f8a1f7e26d852c8fb71dac39e87db1c1e1f123edc753097e1f8a3d5c76b1c3d1e761c684688f3311c431c855a8ed71eac3ef807300ee38b4725879902e61d4c3f184e10c7a1dac34186910f8a1eac3ef879d00ea01e403980770fb62d4c13a8e549c230b2c1b1476b8f561f7c03c80770ed6172c72a4e0b89fa0fda3e7c45508e11dae3b587ab1c661f7a3d5c4e11d251e7627087530fc618f43ce8e0b0fbd1e7627087530fc618f403a80770f3a1a0c708819b02e60cf43cc479d8f561f1470a8e170f391eae03c80771caa1d4c3f1807900e6171c2e487cf0f3a101c1c787ab09763a22708c7530fc61a443e28e330ed6026c70847db89c201e403b81911cde1f6c7498e530fbd3a4e3a987e30c7a382e3478e0b0d0539be3a987e30c7a39bc3478e918b8a1a0a737c07500f201dc73783ef0b92135c26a8be50c7216ec166843d0bf5384603c80731c221e72747c68f0d053a3632c8cfe9d1712dc744c4dd08aa11ca743c3ef1bd13a161c784069d0713c46ac8e8186d2145a73fc173069139f622a84769cf7026c20d4e7984260c1273bc4df013605cc0cd4e75827e39ce33084969ce3198418d4e6f8f3a38543ef475386621d4a736c3a508f139ae07385230376339a734c6930d05399e349852c9ccb13bc3434e6389de3462730c4b108e1397e1d585609cbb084c1804e5b84ea0d2272cc4990a45395e24e846a9cab1f6c729c5dd0b59394629c85ba9c9f0d2c726c1730689392e03a8077067b0d3c19e4e4986960d12723c4df07de1342722c4e11c7d390e330813f095e1242720c44908d538fe0b984d299eb0e9467a4e3d8a7a00aa71dc3690d1538e629e853b005538de1c6841a9c6b11542684e3380e601dc71546b385c61aca718c62f0d051bae0e486ea83b307640e880c89c5f04642394e2d8ed638ae16e82909c53040c0c44e278b3219aa712c4b10a45388e13a85bc9c4318fc3414e1f9c1e1cf270ec2750685386e179833e9c3307b413e4e178b92174c3ed8e130f9d385603c80731c21384e03c80771c11384621f84049c1f01d40398e0d8396061a705c07900ee17342e287cf0fb6382629985ae86cb0b2c1a083649c0f037c0644e0580320862701c4df09ad35261dc8d4900c93806321863f043d37fe29f85ba9bfb00cc1dc8dfb9a921b9a6fccb810ade2dda6fbc03b013d37d6282845b09a137ce0de80f902f137c62eb84189bdf0c2c096452b897a1496295867b0a4937b633a81dc9bd718ec674802b0a7608826f4c45b09b613ec2684de781ea06d40c68178810f034401a8401010d379633485a29b8b171c6e24db382f203ec26845798a8e36ca2b9c5730af218ea2a4c5490c750e161c283830c75378e27284109bc303bc01b4ddf88720f326eec05d038603226edc24900d9021601684010dce35a40424dd98b9217026ebc5390ab5375616382e69b4701746d14dd38a62154a6e8c02d0dcd373e2748682866f0cdc0d581669b9b0d241b04dcb8606087a672c1c719c9372625284531a3d) (ReplayFast.packedGroup 6 0x2d9c03a8b550cf2029c5c0861d0d6a06fc3428b72800b01cc03b807916ce174467c85cd0ebe001410d8b60800b0ed45b285cd0ba201e40398005163e016c0538df90b121cf2053c5d100ea01cc03c8b5500ee2d9c30885b1059a0d0406481b50e8d00162c280a7015e02b403c80731b7a0012055c75f0eca09443b083f90ad202ac2ec479f87ee11541bd84768edb0fdc01483871c7e0a02055c0ab000201cc03b875f0eca15a42e6821b048e2d72370c01b003a1aae13e823d818e0fda055c75f0eca15a467c82510ec20fe411e80c7059a0fdc1c080aa847b33e43b083f904fa00a41fb8437086602ae03c80770b123db439e40898ade0012000c75f0eca0904128876107f21b843cf85d901561a0433c80df0a52037407080b904a21e7c3b083f900f201dc2e68001011208f462d8c5917fe144470987c2847b02e467c827d04fe07b411e4001814e000403c8077014a006c022827d18b6308c59d8c5917fe16143558226815709443cf876107f217643b085cd07f20284022803b014605ec0538001015601d403c807300ee1db462d8be518462cec0c7858517fe019435286d5039a1444202476d87f20284022801b014609f416582c10eda091e2c282468edb01d403c8bdd185230cc0c7836b17e51d9e0b984d48dc31d7c3b2876107f21b8405d80dd07ee0dec1c083da8dc31d841fc85690dc2028400e803b07ee10cc1ed4585840207f43b345698f3e0946039807704a10ee60218e7c854302e405d827d00520fda120c7650ebe01cc03b824104a31f9c3b685cd1ed61f42120c75f0eca01cc03b825104820a840fc82930f410a8603b8079184601cc5b387610f3e0fe41dc80a500860a821dcc07900ee01d45f2807316ce0644150c2fd17150906128875f0eca38542e6879f00f201cc67c83b9017209f413f801b03da08f40708b7f16ca2d841218246847b173403c807304822d9411e8b60848317343b083f900ea01e406e80a504820d0415043b98ebe1d943cf8cf904a238542e683b90ad2086c597456980ea01cc03c8b55038233e45b2861105822dfc5c0827d0ad200840fa873d0d6a10e42c24b2f80e601e45b08b650b9a08f65b5823d048d2c8e21e8751859a03223a3c07900e62dcc5b5836b16b10ee667c85cd0ec20fe403a80790146028400d803b008a09f416582c1054209065ef8bdd0482091a150c07900e601dc0c782a104821d1c14982478ea2080c3a3424184822cbc1238c28848308f41208b3c8543310c5fc8c3a84a31d7c3b28e150b9a1d843cf83f9014e003400080af00ea01e40398077086a0fdc014801d070213341108f6916a62f6c5f180a1054203745f08b2304a2019434f86e507723db629a85ae9ed30a04719c27d05960d1270ac7610f3e0fe42ecc76f0bb201e403980770526101c2d781f9071a14bc2af47a18f3e1dbc2e68e130ecd1e7e2ea85d10eef384c3ea476d8fce17443b647658ebe1ddc3b0807900e61e842e5879f1c2a101c3b2838d071e12f47b487ae8f431ddc3b0807900e638cc3d08e15080e1d941c6838f1ee21d8a3d0c79f0ece171c3b6479f8baa172c3e8476580e601dc3e485cb0b8e1d947b587c28f3705cc7a7477780f201dc729476180e601dc3bb85d50b9a174c3d08e2b0ec11dde3bb807300ee1e6c2eb85cf0ece38ac3ea47779eda1ddc2e585d71c261e7a7b6c07300ee3dae10182928eef1d842e48e130ed91dd62608cdc8ebf1d7c3c087770eea17247b747778eee01e403984048eef1d7c3c08f6d0f1201e40398f6b0eea10fc3be8407071a0e3c7b887769ed73dac7b687890c0a01e403b85c90b5a1e123afcf6d0f123dac2ea875e9ee7193c343475f85ba1d7a7b8c4b11ed13dbe70987849ed73dac3c48f6d8b8a17343c28e130f013dae03c80771ed6394c3c24f6b80e601dc2e582910ebd3da622a87da9ecf12bc2474f65858608ea6fdc0250032087a003c007000200346fd4f6383d608e27b0c5390b8e15726b7c03f1add01a60828162800b0014034422d83d208b27afc04902513d761c78ea88913127422584889eb7138c23949ef9c96154429989ee9eb3197c29b85809eaf03941764f55942e0e3c4f84083805a020a7a9c513088d37de06e8df69ea307b410e4f4f88aa134a7a6c1c10ed53d2e31d837d1e93150c0154cf983e233e2041c0cd010601922dccebf0c7616e41414f4781a601927a2c5c90a8a0fb42dd4f4385ce174417645f783860d8a2fac5f5018e17da7a0c27505493cfe79f87a5093e1e8a79fc4a1093a1eda78ec56f1e393cf6276819c83c3063c04f405783c2015a5b2c07300f22d9279dc1b1090604ba79cc4df082d3cde0308017004238045734f3580c2017c32e85869e67007c00b84b30251125e030805d0c7218d424b4f318bbe0d4475a4f2f8ba21a0a02bc23d00ad002e37e8d5119da351c005812e9e5b14dc2ae4f2b8c86333a794c5310a9d362e15d8d8a8b13162431a85849dd3191c3434e7b87de16ea6fec5d71cf535261a78d188027030401185cf0b8a0fda002c013000a3522623c4c116912ff61fc83b28db317342ad439187221b643504bf5889611a25a4c06100b60f7a5a3c3731bf92c9606080bd00c2017459285089643018402e805b16922c842408b4696570d446234b2786a23ba2592c45b0925097602f805b04ba2ff4595425d80be))) (q (q (ReplayFast.packedGroup 6 0x1f720d9cab3154e1a1455a40078e6e137c1f483eb04c60f8c34180070f8606cc138817709be20920d9c63f002e2d9c59d876e800f137c341827102ee1cdc1f483eb0a46001c028c0b501262fcc01540078c7e0d0413183e31232014402d805d00be01847998b670e72040c5598aa715362a845558a5d155e06cc15d842d0906035c003476f80be18c431780610b1618fc3e987390fca1f6408185df15691cde0b284df04c60f8c39b8e210edd0cf619e8938948f0cc443c49cf8bbe3ad2499cb3d0a5206d40bc8025003e0a0c35a8b5c8e6f137c1f483eb04c60f8c0bb82710d061cdc412c9190056024c294841b01ce2f920dec16507d20f8c0de8b89104a1f046f98b3d1ac6206449989cf065a0c8418b89a8939f1a3c4e7493387c6098c49989650b5e18a419f47c187d6098c1f187c1148e1f1c3bd8b991ca61f2a5ccc68f065a1f32523c27102ee137c01583af08351f06138817709be0fa41f5826307c62e643e0891900562fcc5f08bf3147a2f8c5234bf385ca106c5f2c04d05552f8e20d88bd071a08042cd855497c338247298a3e9733098c1f18adc93970cb452447c18f8e38243e048259712137c4128e211395273e1318b991c36394c4e74bdf874215824e5c3e313952f767048bdb865a29024e5c26302ca2b744e58b999c3627324e5ce091c36272a5c5c96112ca3bec4b34b89837a16e25c3ce0917030cb45084b7f865a286a5bec165163125be7048e5312dd2dde02e805b02b12dce7048e53141d1f4e7048e530fa516e62dc84df16e6106a37cc6f90c323ab42ae46f98c260b3437c4b7396aa2cec59e8df304ba1cfa413ce1b104d2dae166861896cb386c4eb473f82ba0f540ac45b989be106c1f5826302ee09c45b584df08360e84138817709be106c1c683eb04c60f8c1d18b3b005602d412e85b90e72040c5b281cb171214345c347398e72382439f4b6b87c60e841d1802b16cf1eb470487a696cb040c2374b61864e20225aec2cd0c2d2d6670d89d896ab006c00c8283018605e259ec0b9016e0a0c0128178967703d40944b2f864e24b258fce1b10512c660e58184904b06f426f83eb04c60a140bb834104e21a0c412802b162b0e8c20d4aa595222a542888a80937b2b6c58c85111621209631783e3002e017402f8129063e018402f805d00b6014431e83f90e6e20944de8aa502061ed4191878c954b017c02e805b0b621cbc5358a67061e297a4decab3155e2a9c5508a5d084603440d982bb1dd520965448a5b14f62a345488a9514fa2a140d980d7085a03b424182bb00cd1cde31f85b98efe38243c141bd899e059426f83e907d6098c1f1807b05360a642068099012620640de8aa50cee1cdc48c8df3137a158431a85b905920c7c41289331aa6249a4decadd104b26f47148824954b059413183e30d0618fc39b891915ba2a944dece1b13792a960b2873704c62a9408188259c362092552c819162a030c3b581dd15492c5640c8283019200940da8129154b2a74553836b15492b764b08e0912c92466136817501911cde3bd87371c521e920dec29b00f606f42b1891895b30cb441c491982ca098c1f189191c12383441949c19c36394c4e0479b8f3614342898ad89233383441b481985963adc0df801f01911f7670d89be8f7b253c7048952837b0a6c2b181bc8e871d0c3ee87bd020617842788b98837b01ec0de816504c60f8c40c8e291c3620a470488269033059413183e304da05d406488191c52382439c48199c521cfa3f3c32d10991f5619688548f870b342fc41bd853201ec267816504c60f8c0de802502ee0a0c16686190f86383472988188f87205c0e58187102d1dbe3e885af0c5214cc19f8934837b0a6403d8165037a1dbc33b86190f8600ac75f86950cb219b432b83cd07ad1f4619e89368f87383439547a18942126c4af4777864e1dc23b7c6830c360974317863d1d6e098c1f1876f005607c41388df3063e1ddc3b383271e0624a42cc892e8f372b5c2888b148eef12843b3476f8e561e0c3c381cb0bba2b720dec299053606f412ec1b503b906f616685db1d6e098c1f189190cee17e42fe868f04ba00ac06481f11d7e09c40de865d0cbe1dbc49d895f12620d3c776476f8b5a1d26198887684bb1cac0e5825d0e911d9e4be8e5312f5110e06b84428ecb09246d3476381ae3d4a3b0c67d1e411d7e22d8e428913192c24447478b963d0239ec0311d751c6e0688dbe8c3b0b1475945d98d26187a215c5cf0c3d02160688084844f036411343e788560f9a2d8c02d0e3516162718e608ad313843b344a989ba1e6a1dcc4ed1bf909fe0e38d4e84a3138475542478b8e3942120c691095102be2da8cfa815b0b2466540ab813e011c1dc40a7814e01cc03b82930ec5029e3b182030f5101e62e885c50b9e001403c80bb1cfe028a03cc5d10b8a173c00283f71cfe0074052400585421b840504001800217143b285c70faa1d7c2e5876f040601cc03b82930edd00063b2875f0ec20fe412880010bb217543bb4001800201d4039807901562d5403b8b6704822df42e88cf916ca0014063827f06822dcc05386851701029e03c80730bda10ec5bf873d0ad62dda002c001015609040028073000201dc03c80ab16ce17442e6875f017209f40f6824716c1001603c807316fa01cc03c800516ee0184039807700f2) (ReplayFast.packedGroup 6 0x26401587230e4a38a439045b98b7206ca393c1b302ee137c1f483eb04e2001c13183e30e4e00ac48c80990836013415580e70e521a0c2dcc5b90f811ca6039863d154a1f245ee8adc8e4f1c9c7048728982f072c60b4dbd8b5e369e297855a9acf03141b14d5b865a29426a7c4551a3f12dc68f4d278656235267dc33110d9332e78f8cc986961a2a62dc63d0d221a0a621c45d005530ee09f8f66986719441a886889853073c0644c2387420ee25ffc65d09192fe632c848c97e708fc2b84be587120dec2ad4b5d85822d723e5c1f50f952f8e32f831897c310dc30a4bdf88be00aa324c5930c912f6e32e858097330d2c78f4b8b86961a225c4c3a11dfd2e1e08185af0a5e189c31482ff08da07e41c6856096ef0c9c4934b73864e24ba5b2cb650b5d2d9e24c849d091a25725b2c62708d52d6670487e696ab072c0c54b3d8a6216342a74b1f8c9a177c34344ad8cb212b42464ab586b60c6a555c6570b012a6e19583211119273626083d6938f17742f08a42938b17742f08974937f19ec30a496f86a2356249cc45f0c7524d63498614926721c419889689053117c0a08e728fa30cac19688d28e870cc4439473986621fba39bc68f0c3d1be631e8e8e8d6b1a4c294466d9c1a2812003c00700a30fac1f484df01361be435a817100a21d0c155405180a20fac1f484df01361be435a816d099e19b420d873702ca098c1f183a11c360cb470489d28e6f059439b405187d60fa426f809b0df21ad40b880510e721d0e0f6874312651ce639c809b05560b040ec852a8d6b066c0cc84d308c61ad415581ed009224ca35ac73901ce073c35a405180a21be426f83e907d605940b884cf02da1f423eec74912f51f4604d826307c61f4441487dd055520a639c86b501ce19b434a86830c7e39bc4de8b8a8cdb18f433686828fbb098c1f181ed126608544b7466d8e720b0435a828301ce0394760866d0cb619643e9c06902c11ce601080bf05051be604d84df07d20fac136817304e239dc0cc84d301ee051431b834503721be439c476f86421e4a39cc02b0c3a0124155405187d20fac3b780510136137c0cd819909a603dc08a8933039e1ce23b7c3eb07d2014404d817102da1ce4141893305820aac3a1c04d07711ce601081ed0d660aaa028c09b09be09b40b982711cee066426980f7028a18dc02883451e0a06e437cc05f0ecd001e26f826307c6001c26986330c72118c0d986f90e861f4c3b783eb04c60f8c39c8b728fa7254c729895486730d3c19c474387d6098c1f187430fa60cf43478b870fba24e449947d384c61dbe41489be8e87098c1f187390f791be600381b309be134c23186390c661eac1f583e30ede1f4c37c87390e85212e1a789c68e87098c34187430d22212a37cc4df07d624d43ee893303da158420686f90d0524d613183e3067a1a4c3478e0917b61a3c49a832d1ab20d3c4e94935865a28ba3e9c3eb04c60f8c3e9873912dd1f4e1f5833d0d26098c1f189350fba1f4c49cc1ed0ac2103437c49359c122b7449a895b10a70d3c6ac482789a61ec631986828edf001c0d984df09a61eac131876f104e1ec434888528f63137c00387ab09a606cc3b782630f611ce63ee87391265214e6ad8829869e3702413c63306791ec63d88829104e24dc42948299ace24dc1a78828926f040c7164933850602fc01547b1938a0d3c3d844bb8976148a429cdc11051209e6e089cc8f6337044e2476f9ac618e431b83e9126e1dbc4b28cc90d261ec23e5c1ed0ab91ec63e18979069e273c2c189728edf0d3c0de473983da2f7a19ec4df0d0506ce26f84d308c618e431b863308921eac1f5826307c609c41a2868303660cf434986910e721ec45bf473989be0fac1f187390ede00ac3ee87428f7717746934743865a38247298a528e731ce401580990fba1d0c0818853107a215441388488e8738dc236433d84e209b41f482630f761f0c3dd834b07d60f8c19e87430f632dcc3ee802b1ca61ec23a1ca051ab227ea19ec7bb09be0fac1f1833d10961f74094802b00be01842c58e530e861f2a425ce0917c224cc71681031ca6212a499ce091ca628b219ec34b067a00ac04c8b14904b0c844dc47bb8d1e0fa41f584df00a237741a583e30f7600ac3ee88251c122f6c1968d59145d20964e5832d0f8f356451b47bb80be02f43b3c31d06c50cf63e38d590f7506ce26f84d30c661a0c1a2827108c618e43d583eb04c60cf4412869107c606cc01587dd0f7a1d9c4b7897912ba25b4413c647093a389a412c3eb06960f8c0d9802b0fba2b744b781bc867b137c26986330d060d14138826d08c618e43d582630d261a3c19e83eb09be01441f483e31c121f4c00b80c906b61f7440cc9710fcb0c9c49447dd875e1f6610a85608fa704a4015878799be2dda3c1c3a107b50cf61a58965037b35644ae400784c60f8c0b281bd000e1a4c348842d067a1cdc729816504c60cb45ac4737865a098c5b2433d87c6098c3e88e5304c60cf2216c73704e205dc1f480070d261a4426f83eb07c610b413187390edf394c19687ea8e730cb43f44737800e1a4c138817709be0fa41f5826307c606cc216c9190056024c58a41b38f06394c3c340078e6e001c5aa8b3b09be0f8c131816507d224cc59e88190f861a0c31f842d1c12209c0d98103138110b658f81b30206)) (q (ReplayFast.packedGroup 6 0x2044f6484187c6382439d84d30f5618dc31c8387123221041fb84370b152d6639489331c1216b42d787310bb614bc5554b3b840627ee0408292928f001c3558787065a251a396c49907c61eac39686930a45251e1f1873b04c61df467c89331c12258426d8e090b5a16bc4b087310bb614bc3498e310b151df60bd877c8d57009401386aa8efb0cb43be893391ca25b44a38845871e1f2e04084068f0f1b845f283f70f9633aa3bec32d0f0e1df241dc8e5128e02040c3477d8a160cb43be44ad808a027a003c4ad000e1be439cc4c7069101466de8362800f1ce441d800700a21ce44228ad9101921160038739095a1cec1f18845065a2e6450489950c5e18c431f8a110d72176c2f08581142d21165cc894d132a18bc318863f129e1ae42ed85e10b022542408c32113511ce625680070e7220446ad873b170e2654317863f0fa225ec5b3878090231ce40038051095a0f8c4998811132a18fc422832d13f5211659d881a902320444224933800e12b4499869309b626541a4862f0c6218fc0b2834306962d640818185039214a25acc73b07c62d6432386890bb61784198858110e924ce39c872792660cb43934739800e01445ff87389b7b02e406382e307ee0a9c00e809e9ab7133c1a447398e72332e216881a8e730cb439c4bff895a2e660e58349068605941a58e0d06de01ec16a82a6927f072c28b84f11cea24fa5c3ca49065a2592408c32d10211e063c08f0293f721344fd883097030d2c56e4b5992e225244fdc38f080e27ec7544b3b9026202c299838f0a9e16743f74add85aa0dba552c6b9140b176c30a49fb83f201ec15447e989e234623e3c58f1e051eb64a189450f3b178435c44ad895a001c3e3879d0f5a1fa441dcb7f12a51fa6138883b0f8e098c3f447ad800e09c425687c70f3a098c33d87af13961fa43d689fa8fd30f8c3f4832d1eda285a3f4cf6d12a11f1e347861f052e15742d986148f3b12b431f899504e209b4003879d0fba28145528683098e29243f4873b17321f1c19089b9105227ea552c7e90cf61ebc4fd4a058f3a0cb43ee49fb9dee156c2b18389042a00aa3cec4ad04e2001c028879d140a20ec1f1826313f520ee4e58f2d004e0a5c41d83f694470cac44e4a0584e2098c02883e30cf61ebc4e589fb970e0cb47b6885093c305943d549cb8a6e15742ad821506f633ac1fb479d87c6001c39d826304da09c4256863f132a1e724e0c33110d52656349883d89b61a0a41dc4370c351e767b685ad10761e742ed82350b1120ee7b685ad0bb63d643cec5af0c4e25dc4b184a10f3a36f23f3cef70ab51ebe231817709a51d2624c849d107a116c5ff473192da3db44b544ad84c6001c39d83e30e621d2422d87af1076382419684ad14351ebe3a4845b0e6209b413180070e7601441f187af1c121f9c24c848d091e3bf431786590bee0d140b284c70d061a4c4ca838f0806270442a84a11085270608181850a26272a4cac9f3094227923f3c4ad0fcd1ebe3a4845b0e6209b413180070e7601441f187af093212342478efd0c5e196432e85f7068a131c3418693132a29442508a3c932b3db41968a4e8f5f12b46ad85af0c4e11ac0818b588e931cc413180070e7601441f187af1076382441b89fb0e9212644e08a1b0df2136c50284f11a2a343432d89949383126424f887714091d261968a1b0df2136c3a48a04907728347b68a0b0b5e16b429785db15562e023d7c73104e209b4003805107c61ebc37c84db098e20ec24c8cda908321047b68a2b093628f2420ca3b093628a241dc26310763824420883d0f2e20ba420ce0902061f244f0874913c920ee41d8a2b147a1d24424483b84c62464420883b09e2193c665491982062d923d7c73104c6001c02883e30f5e38243f3891910aa27cc51b8103071e112c236491989321cb443bc69309b6148a3f3ce090faa040c19689f30f930e3c23747af8e62001c02883e30f5e1a4c26d8e590f92040c3f347c9865a28bc3e0c44b08d51ebe6ad826316b20cb45208937145d1cc613180070e7601441f187bd0e621be426d84c3095a1df63be8965102e25743d4c1cb09361d023bece0912c2256c24d877c8f2f112c3c4c38f08d11e1e2d685af1c12176c297853517b625aa3c2c4a11e051e064b6859d10ed1df6704881312c2256c3a4c1cb0e8313c428b473b870210cc1fb473187c6098c39487491c121d0a396c4a1093a288c7048a1e8e5325c4704897a80830f5c02083de80a313840b984d30692118c1c3827107ee33ac04a81150335001e0038e7f00a11c9e19588c08e4b0c84411472390f60c94498472186b60d0a2dcc343037e0d22216c32b0ff5014600383e909be0d240ba8051085a005c59d8786885b001c1f4834902ea10b2028c6930d0618bc1a1805100ba017c05f876680a31acc02882d30c3510b63598051068606ce169861880a31acc74c80c8800f01442dc84df000e06cc390807504c60f8c39187270e4a10b2393c63f1cd11c8e13187228e4b1c9c39289c08e4701d439187270e4a386c3cb472780ea386c398472580ea01cc71447238e5a383c3be45b9800e1c8403a807304c60f8c2dc8e090f5238a439d472180ea01cc3c287411c521eba2dcce090f0110b67298788836716e421681b28b7309c4003807500e60fac26f81b302ee1c9c31f86830b72) (ReplayFast.packedGroup 6 0xfa41f583e30dd6382435c826306920d0c0b284cf069604044b4822311cd0406131834306b20d2c39082b90d2619dc1fc810104461dec2f080c912c6197c31d854300561cb60468b148447072c706828906dd04061a5875d0eb6237c06485e31a32383458c80cb09ea040411146eb8e8625c2337c321130d130e19088ea85e3130c73f82f10cde203441b873b07c6237441a86eb10662f941fb8437169d1bae1f1883711ba20d439d86b90bb60cb437588388cdf0bc433789530e5a2f941fb8437128e2dfa396c00705e219bc48289dd0102254c5068203052a0b541968737143519be17884c30e76001c1f1866f17ca0fdc21b8b4f100223744ed808117c21a4c1a4872d1405200646e89028cdf0bc400383e30e7619bc42788009213340c505484f87c62374427890904061ae42ed893f0102263249fc73b13b6277c375caab0dd63c4a484c73b1422282c31e86eb07ee0e1c1c48e9d155624fc4c8484f87c6240448489069003253c48489568cdf0cb433747d5852a176c16a86188cdf236c49e894f01021ae42ed85e112a2101c1c686190b120f6c16180e505cd0bc62618e7f0e76001c178866f100220bc402874910922f941fb8437128e1f523a4c203071e1d2442a882d8aa6189c2988469109e12646da47498aaa163c2a9884f0c4e1d242344801800e130c73f82f10cde1cec1f1880117ca0fdc21b8b4f128e0cb4415c8dd10a1207e46e882c9003001c2618e7f05e219bc19688010e760f8c415861b109a237431e86eb108e0fdc32b838707123a742c0881f127f176c619482b8e760f8c418882b0dd61ae446e83f70bb620b41c48aaa90030f8c400880712131a3c552466f8e760f8c3fe88170cde1ce65f283f7086e2d3c46e88148cdf205c1f1880b1026186e1c78e09080e0a2c7ae42f18986001c30d873905e22f941fb8437128e0cb44f98b65123d0bc600384c30c361ce419681030e760f8c47782f101023a14528868f080e0e3433783d7145612643e042f193d627cc178863d0cb61bac1fb88f9870e3c5a477c8f91226247c1c7846f08da1264224844b17f22422191c10311f2244c1c7832311de11bc2368499093a112477e89088e731cec1f188e512662f941fb8437128e24fc4bd461b89861cec003861b0e722f941fb8437128e2d3c1f1832d16ce2d945bec8dd12352d9e46e89f096cb02047148b5982ca0d225a7cf2d0b1218647ac8d2c8e73186c2618007065a1ce45a7810307c62d645b28081154a38a4202818b02ca0724269852908920e1c23583f70a261bac5204b6587c6237455289e993da340c4f44b5d8cb619c25acc1030d261a3c1a481651c52020458c89e6969f040c59d83e3154a245446e8d0312212cee349868f06922df448749bf893a128450f48f584063b4417f862b0cd211aa420c1cb11e9186e26180070c362f941fb884117c21bac349894911ce0d244b480810e5921065f283f7086e1cec420893f937e24fa420cbe507ee10dc4df8840927f18fc1f183490d06133c349893f0102101c1c6855b0ac616cc0fc898d9dca186249fc94109420c9c49f8922908318fc39d884091af0c9c46b48dd8a6a17842d4484186921a0c267869311be12840e58517064e13c446b8e7511b9186e26187390c351e1e33889708c37186c00383e30f0e1ae42ed8841071e101c04088e7128f1a3c30a484192921eb43dec68f1a051e1e37c89708c37130c39c861a8ee73b5c30a46db8db6382230dc4c3000e186a398c7ad0d72176c2c0461b87c61cec30d83350e621dcc36dc38f0a661ae415c84071eba153c040807f03c63a7c2ce86da8ee71cc41f1873b0c3601dc46c82650d72176c2f186150ee617fc34983491282059425081cb0a2e146c27a8e0d0efb034438347319286238404087310ece0594269838717c20fda3b3ce0d030e25840e486b48e631a4c1a489610e5b0594706461b8efa38242d6894311c225842ed80810d260a4416a861a8d57001467c876d02e6066406380c509a6066c1a28637028a1d9a261c0070d561e1c261872d0f7a1cc441b84e10df22dfa398c32d19f2098c39d83e3169e1cc23dec0070d561e1c37080050e762034270876d02e606641f8819b076605440a983d88e5b130c00386ab0f0e098c3de884119f2098c39d83e30e591ef61f1800704c61aac3c384c30f79210648289dd16762832396ce091eda16b450585db0b110bc647c898d04060bc417f44c3800e1aac3c3800519f2098c39d83e3169e130c396873110aa27cc52884e102e6066c1c784d301fe112423647319c1216bc2d6884d0a5e14d42ed84e102e62104527472d8986001c3558787000a33e4131832d0e760f8c398881709c205cc0cd84d30e5a03fc72047318b5a16bc70485db0a5e204c39884e102e621062c5863709a5130e0038947169e1aac370817b02521e1c131873b07c62d642618840969f1a3c37583f7005224665ae827c9083247c4f98b3b14a11bae3478be08987098c39d83e31c12130c37584db17ba16bc2d68f6d0a5e176c5558a3a8dd7040c13183e30df2382452089190d261bac5b244c387c6098c70481030396210433f84c312322d3c7b68b65093236d40c5808112212d3e7048321131216bc32d852f0c75246648a8f0d13d921060e5850b07c6098c704810302f600141508cf91082097437c8b4f122a)))) (q (q (q (ReplayFast.packedGroup 6 0x40600980070ba2173c37581010b9e19e41f181fb065a340c41841fb8b9e207a080c01300fe001c2e785cd0d0219e41f181010406040c7048263069223d417f81650c5618940c2846b0686072424c834b19ba149c345850f13cd04061f188dd065a27a203fc01304460a8403f83e3066a0e3c35c8e090bca3d742038403040a3a7c06886b080ff088c150838f000e17442e786eb002604042b280010bfe0cd41f18103080e01fc1c785330d7238240fd85e5001209a47ae854f08de1ba410087131bc907ee1c786b91c120ae40fd42a18446001c2e885cf0dd6004c34086790ffe040c1f18e0904c60d240b28185039221041968527097e23ea111c0070ba2173c37580130202173433c84c30cbe0cb43388914820300042e883e30202088c15088dd10050a861c785d1066a0f8c081840700fe0e3c35c8e090bca17843b481fb9eba11b40fd8e9f089a113c34d42238b9e17443ce88f6820317342e888dd1221004e00385d10b9e1bac2e6867907c6040400982a10f0e186c2e7880b0b9e0f8c704835104c60d240b2822312820c9c25d8948854313d430d82a089eb173c2e687ac8543173446e896a8027040400385cf0b9a0f8c27a80131246186c49440138202001c2e885cf0dd60f8c009861b0cbe173c39d85cd07c61cc42d983888027173c2e68943102602042e785cd00261744340876702ca0e241a48345086e0a841ad8ea689eb13d4080c0070ba2173c37585cd0cf20cd41f187fd0202238446c86db1a06239a383c4f10d0d1bae34086ab1cfd13d600385cf0b9a0f8c27a83e3000e1bac1f18ef88dd7173c2e686ea89771a0433c84ba8dd7178427ac9450c3625aa1c4c65f0b9e1cec2e885810b120e2411983f705e302ec1738618820317442e688e10a6635142d440a7865a208a003c2f109be1ebc0038101014e13d44ce880d15b21ccc1f483eb13b60b6c34784df128e187c4f086ff0bfa106c29b8657075e00ac0f583cf0b0d13d6053810105e2137c1f184f50dd61a3c41383210ce2196c40e46eb87c6040405384f516fe0f8c08080a709ea0cb441c892d142113d64a9880d125a253a053c2f109be1ebc0038721014d0b6e2b1855d075e38f2053c10105e2137c053869309761a4c1f182db16fe0cb45528a1085b7254c552894e814f0bc426f86f9014d0996480879d1205029e1f1800705e204045288b7f014e099424c817b09be0cb450882031d520e34416426589322404482890711fe1ae424f85e111fa1bac48140a787f217fc5bf8aab014e0cb450887b31412382435c81cb0a2e09942f1851b09ea1a1438382db06dd2aae196890694a3254c4a7894d12ae072c35c85e112a2281424c849f12961bae22d86ea940b176c28b868515ba1862080c00705e2040426f87af0e4127866ba861e93b71a3c6da8947134b35e430f499d89be0fa40b98e7f09a618e467883450ac20b2c206827d03321d740108f048e43137c1d087210ac605cc678498d8cbe0c7249fc6591a291c861d0841b0d3a1e0c0308720905b106c34e83e0899f133c31d47218c7e0e8420d855b0ac618e431a80451bd5040608082f109be1c844168693104e1a4c29183e3127e263425f8854931b1a4c552493f8d26148c25f884c905b1c8408082f109be001c49f898d105a05cc12886f9146e2674524482d902e201442a82030d1e20b41c6842b08360b5403d8294931b1be4528493f8e42040417884df000e0f8c49f892d07c626944ed8203154a137c1f483e30d1e1d1470486b904c6176c1a483211d5205d4411838d131a0d0a4edc8070d1e1ae42f08d031005269640d868f0d7217846818814927f24fc0b982510df228bc520899d8c9e13c46648344927f213434788dd1a06211a390c32d02020bc426f8721102e05cc12884d312ba18cc34183450d260d2c3f489648e43040417883e9000e0f8c390893f0fc9209e0b98826927f14cc3bfc5af04c639fc5b047218efe24fc29985af0e42098c0ff8e7f0fdd1c8629984df0b5e1ae413185db1d5239fc3908343071a1cac4c6c359083603244c3c0e10c3124fe3fe892d9cfe213e1318e088eff137c409877f02e639fc1a282cb06b62066064875d812207540cc410185e2001c080875d065a213c08184df125a34d426f8103125a206419089a50ce21964716899c925b1a4c3478818909f137c42786931a69213e08187c5103329240e58e2d030a278451b48018cc204fc24847c780f6062a3aec00705e204041f1875d1032200408184df07c61f1c19089b111ba340c4d5480187c6200440cce0904c62a9408184df06922cec0b282031c523aa403d8e369003137c08187c706562d7446447c78d261a3c5208e2d16322784517475d800e0bc4196810182021d744968b2f12f61a3c5028c328ebb25b43ae87c716ba25ea3e3c4df0c8e1f1c32f86150bb63ba4344834b100234d44b2480189e234844ae47c792e61f1c24e875f12b91d76349868f12ca25ec250878082030f8c080875d154a24a41a88ec512d61e1e19389710cae1e1a3aec6930d1e0f8c40c8e090d72098c1a481650eba24c4473896906a2088a3aec75d10020d4449348018942072c34285168ebb235c1118b768dd719741e3848c82030404375475b8cbe19c2375c3e3154a1baa39bc5e112c51bae1f188dd12d6197c3a1878682031a3c34984df0f5e) (ReplayFast.packedGroup 6 0x19b616c828e892f1eb433686950742125a35cc53d0899125e2e986b909da174c3bf8497099a104224bc16f09da174c31f80010832025c2ad85630c7218d424b8dea8f5b05cc3d6869b09da174c28483a107d210423d6c5d3133a15a23cfc4350a111e7602d805d02c11e1e01081f704ee03223c0c05d00b6057a3bfc3a509d61154254817308e2135c34d8435094a1422092c12506051da633c855a8ecf06e40cb4749805605bc226473983aa067406e815a8e6f174c2ad4733865a1cc619087298656223a392c2c104f902be1a180af0c751c862ee8ee88e0f18fc29e863a8dd713c47b946e98a6a178474a8ec48dc313ac08c8e7c8db719e433846b999e2158a35ac44908e11ac61d284648d37071c1a2466f8ba62e22336c63f0ba6333a2d4c5dd0b52188434445e589c2066c0cb800507d2381a25fc4c106fd12e632c8d12880b10fc04084048713138473f86ab0ba62672178c2030aa9062632685df0e0d02ae00084dd097e000432084dd01561a3c79784550712134c0b284a9000e0f8c0c4881712ca072c41d41898d1e137422a84d302ca0624178832116ba20821c4c0ab0bca0002178cb1901fe12e474440ab8712000426e845509a6059425480070cda25ec40b896505e202ac3c042f1800e000425488170396137422a84d302ca1ebc178883a8cdb001c00084a909ba11542698165065a21545248b1901fe3a2a0c4c9e510860624486461b8b9a158a003c001000e1a3c25a8cdc8bcb115478445b38c520bfa2c5c1cb06dd13d632f85430c75130e1b183448977010c070809c80a318e431b8050889f0cc4437444d9c660d22111c0c71acd0146118858a800f000422a84dd09a605943d784a900a2001c1c484bf07c61134227882b089e0f8c1788222889b1cec2e683e317ca0fdc21b8b4f16ce088c5be844d1055001e0008d4f000d11962e68efe800f0144003832d000212a439d85cd07c61ce2003c32d0002115426e87af09a612fc0288165000d113e2e6844e800f1cec2e6854b07c611945f284bb07ee383421b8007169e020446e88e288cb17341f182f111ba258c227cf2d041a272a178c5cd163203fc23b879f07620dec67581878a7a08342ae40518002115468f844f000212a4028845509ba134c178818708ca201c10184c31d511196000845509ba12a426984bf00a20bc40c383e308ca243c4f38081080e130e1c684b708e1119622a84dd09a60594232444f8002137417884bf0952213422a84dd09a6059452081cb163203fc239844f09321d020c3c16507c6239c25f881b12e225a439481cb030a061c07f828b08ee0e34754444d81023832191c65d0c750bc619680510002115425483231026347c00084a907c6237440a86b90bb614cc00084550c820f8c17883f71d3a1dfa178c0c705e10c8e028800108aa13742698d1f02ca0f8c25f84bb0396383458c844d01fe0c8c35c44bf8d26389225dc8df12820626040840703120e3407f8476889b250c04088e080a301441c4cd4f000102ae58c8499071101462e8800109ba19044ca845509a605943d784a900a2113426e845501562044392846583962c6407f847308ee12641c6851709e2113c17e8ea8889f129c51740ab8c8211541f1844f04c602ac1118b99105502ae26e84550c82197c74e863b07ee150c05d80ab19d5113e7048f6d0b5e293c2978e9a889b0cb4028438981fe3a221c3c65f1e9501462e880010c82265425483e300a21ca44b4881b04c62e62028c0010952137422a84d3070e05d43f285d107c63824131805106850e1e2e8800109ba19044ca87af095211541f183870ef6258435c8e090e6e098c32f8e9d0c760fdc2a180bb005602ae055840305510e1e39d85d10002137422a84d302ca12a41f18389070d100e26e8455009a012423b438989521154704826317320d0c1a58d59101e129477e43878ba2204c0e58b991632098c07f85ad064711cc24c8a04854317344a3429383920dba134c5d10c2909963e887dc84472374522420585f618b20fdc2fb08ca18b2080c07b04c60aa203fc6611e31015e1018ed0802713942914007928623745a789448003000400385cf0b9a174434086eb0026015c4ee8837120a020450682030526098c1a48165030e072435a866c80af004c00385d10b9e1bac00080570b9a20cc1f186b900fe178441a407f8b9a20cc1f186b90bb60c841c4881c80f3176c30c405780f2004c00380010b9a19e41f1807f0202080c02b85cf13be173c33c8b5d0cdd04062e685d10cf20f8c4838d0304c901fe50888dd121101e6196801280af02043ea86b88027001c2e885cf0dd6000439d85cd07c620344a7801312ae17344a7895307c61ae42f087bd12a1004e46d893d0102191c203838d07ae126470b886c8003001c2e7873b0b9a17441f186eb0002004c4248817100a1d2441740138b9e17342e886810cf2004c499810300ae080c42282ff0c5218ac2a8846b093219a466e89f280af040c19188ee802727ac4b689130102040c71481650f56062c51581c91c5a1ad451e400187c601fc080861b000e17342e885cf0dd60004009867907c62374423832d1a062132000c101002601fc00385d10b9e1bac03c80010d02020408187af07c638a40b284050316134c1a481a101b20e1c1318cf90dc20fdc7b68291052604a420e805716a1)) (q (ReplayFast.packedGroup 6 0x1eec19689790ae22dcc2ed89c511b7197c2c147bb8f760cb471588e491b312f473345058cf21042128c4fb04a1103e282840e904b001427381d703311d263b7878a881f1d24412800502e60d243b68707081e1a4c355c00509ce05cc226801b0faa0d2467c80290d56075c27e852d07ee052426b86738c6e0c72207c67311b228dc225840e91b305cc1a48cf904c611340fa8029000a139c35584fd07ee135c31b85710bb617842ee858314ad1db600284e7018a13fc3b685688ce7286c00284e702e611341a4801b04c633e43ea85710bc2177450b8a1d0d2619cc4ab81d7064214b44cc81491319209672a80048e931d24412416b82d61a6a416c4bd07c120964168173068a11341a482770bca0d6c4128d1712f521160e38ce6904f173c002869302e6209c010844c906f193c32889a0904f139c0b98827068a0d2467e84fd09fe3a9a416c00502e60d141a482630596179427f88450ad11d2600287490f13196c3488ee28e930014273882d18b517960028173089a33f401080c907d213f42b4440f94361e244f9400783ae365a002c007000a103c3a488d91481103e28288db000e0014207832d11ee127c4ad440f824a05cc2268021081e0d141ad8359069620cc224834909c2001400388db11ea20dc23580ff032e17940e488ef0ad123de4ad84f1101923d64df88e3893e27da424c1191db11e1e32e863b037b15047a440078f0e001c19687870379211e27a802a8f0f190422a8173109220d43308786837b06f468b894d108e238c24e89590a0b14143c348e3837a345c42386471c2e21c235ac38d0d69211e0de874912d20494003481981fe238a0dec1bd081e14160b9845b04a213841a2844d09ae141c2828359004200a440c83f6837b06f419688da837b236c40a81730692098c1a2834b09c2346427788470379103e3c38849081d1e1e0b9878704a1103e40a874902e61384419834506921c1c319869b0372135435581990002103c6d848ef89de145a471c38d08f1236e003864111b6238c229866102e620d2471c849000d236e0b980070e0e1a6c25447878a0e1c1a3aec327110101461b182d3059e1622003c0050e92001c52087d702e613841a28349089a0d2c0148d59145e094422d869b0a0a135c753875d07ed001e3a48051121e20544b482031492236c0038f5d13cd188e2e7861480a31d2440a8173068a0d241a58cf900a225ec1908d59137228dc261c6611a3501460b98349089a07d400d8cf904c60d14165834b0e92236c27080070d561f54277869b01fe15c42618d590bb61784028838f0d16188c236405193c627c43308582800f1d2440a8173068a0d24131844d004207d467c834b19e213843ae800706b61e1c1f48df51c0615a42778ce5087215c402885e11a1e28ca003c4e102e61d24383882d0d36135441380070d2923862e7841a91bf11742a083228ddf17742cd86ee91b71d2440a895702e6286c190899906921134374826319f207d450b85710cbe357a46ccd17065a258246bc8211da121fe19688d68ddf3b4430582870ae10ace06d860505661bba433c58f0b3a22ea04bc0971e79212622a8832908f1354422c3e31c111d6e347875a8a3710fc28d484385be166c30548418cb61304689483b85ba0dbc1778821197d1be62e786f88d2f178434b48359d7a11323a4c4e102e618f43a488350cb2094422d850509ae3c641fb483589c205cc00288330c6e1154230844d0692006c67c84c10faa0ecc355869b0e0e142421c831d028e0f62355c4e102e61aac26a483389c205cc722879f89ae1a6c3cf474989c205cc31e84c1106a20cc32c825108b62c9470183eb1d7a1d2241bcd5913ed20ce41984c10c6e344a41ac115012e066a419c1731c0639141f4882f8d361422416c4e102e60d14383869b0372135420781988ae314cc2d54225844a15c2415c39f0dc120860fc8300903f0e3436c4005902a001240bc0bb0a1100160b98004902b05cc339481188ba3342405c1ed06011ef6198887e8eff0b643054389871211aa339ccf106010e2607f8302800b0e2434d870702e6001432d86728e4317746194707869238441a246db85ba182a35cc3a90abd19ce36d87bc892f177c305435f8cb219ca175c5d306bd001635c800505d625a2002c7070efe05cc24b880b0d72138431f838909de1a54341800503921c842508516800b1a6c0cc8f01017202ec1a28dcd000a36aa390c9530e422552383c80b0d72259c4b2881107111ae6196881505d7125c40583890c7e138434a868302e61a6c27782eb0d721c1c21f851903923c0405c84c28e0f263c1a888208d7334344dd42eb8efe205c0b9869b09de1ae431f8349068a11341a582cb103e208421f851509361c1c51b85091216177405d843d05ba0bac63f470788b61984383482193e61774346481f9ab21a2c51c8645103b116c31d48179436241c4ef8a1d05ba10fc2ee860c902b0cb44058a4b149205cc1c484ef0bba3924346480b82e6202a409c43507ed0e260b984e107121352408c4ef0e41203e29b87fe901b3a0468c480b8b9a1ef23eec65d0fb9201e29b8322900b0f1c1ef472583da1c92401c5370abd1ffe1e38bda8ffb0ff430647e58b9a3cb23eec3c70b0d1f560cb819b01be02823e8c62308d11ef635c8cf10ab91ece31f85371d351eb6193833110cd) (ReplayFast.packedGroup 6 0x2e760d28b9c86770bd419d4d15838205e25a9c07700ea2d4a5d2c3091749340e01f821f0432337e2ea855a859303646dd41f183e20b2411a4a3b9476282c2508a4e886710cc1c083cc892b0b1c6c484948e57171c3954cb987de380a626c4fd0a45305e09f816097df107c2224221809a08825e8cb2b00552e0e2a083c90b0d2dce2258e5696772cec4f44b2b82160c0a590c66b0c4215423cec11f096e11d23c8c6431d391dbe29f85828e930f1c2474705897a24b2376c5331a06154235dc04d1409145628a86010d0d0f9e0da81788013036c2d382b9083e01d4004870507cd002637686bb001209aa3a2c1eb046905f601780ef02fa034c213c16916e61b9a1bbc42706ee0eda395c5390b7915be26e8f4e861f0e942ea8efe817b02f4187805f00ba0cb4193831d0ee1103e29f8cc8817b0c3c05e805f00ba0c743a440bd8982017402d815f018202f4284877b003e005c20781290ade13c45908c47197201745e8805f189a016c0b08249061a06340c98bef170603340168d3a8adf0c3c3bc805f00ba0c74190878e881f1dec06080bd0a1211543b78c47081e15bc3c5849f194e1cac66f8c168adf311c22a832d0ade329c3a2440f988e103c3df476f8ef61dbc2b7c17b00ba016c2b7476f88aa13c46538734861f311c187440f865a1de2187c40f19be0c3c24c879c881f0c3c20786370ede1dde24c8ca71e7d1dbe3bd830f081e128433083271a121e32207c30f0932017402d840f0adf337c0b0440f861e18dc68a8499194e32e2187c791081e1ddc62386450ade0c3c3db87b48adf1e443bb8c47081e030423d80bd0a1215bc3b7805f00ba1dec6ac834b062d1dbe05f80bd00be1e4c1b18b2a8adf1ddc623840f0f161dbc322865f0fc215bc343430f881e1ddc3c884b7018211ec05e8509188e0c3a3c8c40f188e34523bbc40f0ef61ddc68a865b0cb21e4419087789a2b1e2c3df86610edd1dde278877a881f0cb4207877b0eee19842788778881f017c02e832d064e103c3b8445181da11442434ca789d638ba424c4eb10911ede2258484861f018402f805d189a2f4465386450d161a1c187856f0f26197c3f047a5874a1b623c8c4f10f1d1dee3bd87b70f4a1e443308f24997712dc65d4d0d80be01743e6c63506391e9662383270f991dee62387cd0ef634343d281531a291e96686849900ba016c0ac80ff023e1f043d24d1580ba016c0ac8d1719bd343602e805b02c2057c686811719bd343662387cd0ef70cb43bd4d038ae207e413182a499fb197c18f4cfb8cbe3c92664c5cb1c4532ee1d286b6997311ec79f87b509361f32614c57d12a52b662e28ad89203026c480482589c22092592c5d31cbd23be26d8b248f9f138447741878baa061a35bc4dd0f9d147e0dc851e882b015435b400b80aa002a209c4150d02104a38fc56f0e3e3c72612c03f1a21300e1e384af07bd2ffe2598f5a97f30b1c75749a5934a18525f2c46b08d20bec1c68da70c59074634985230a5a07446734bdd826e0c721e5c3cb0bda2f6a5c4c5ef0c312e1e31b80fc96ff0374050439d8a760e742ad49299252318c1b68c0896fb19842494b778c6a0c6a5b9c6cf0d41209e32388268af715ec31d4b6d838e0d825b4c65f0b0d0a0e2f385ef05052d9e29e8aaa96cb00ac0b7834496c70aa415582e305052d86278851496bb06345a8c34503721c1a511ca2312912d0610c8b3b83d6130a597c267051d2c9627d87aa962b04647794ad98bce16f249cc65d12712aae2e6855c851b3c6c30c428b82de043c0cd4287850e314c5b6828b18590a1e5558287051a2da2555cb6305123092552c34f067523be0b888ee94a3116c785495b8a7215744ad8a3d809a156a515c0c31ad91c6e78d8dd4806b00d438d4a0d804a3812502c37b005504be076812e902318fc785863f128a20424f9c5db0b7927ae467832b12ed209e327882693d304fc2618e7113cb0b3c11b49df85a617f24eec3eb082105b60b684d292db25b4668496186a235ea123c5cd0502258412349db92be272e19588b6933b0cb467d497f98c630d41438c5492db043c18149618b8217ac13d495b8a7217046bb855c92ab04dc0ad48ff88b623fa342ccbb19321a1465c495385a208da4a8c18f0322058a4a7c32d089d21a6196833110d1251e0b681cf032d251633089389287026c76d4941827e0c5a49ec117060924ce250897e925b075c292491198662444344492986ce0da4601492391560cac4ab491386a224461a78984921b2d0412f825b04962cd2484c0f70c7520de3238836920b06ec284490383aa30a2480c4ed1be123fe27084d091fb071418b48f7869e273a47ac08f033123be23184d28e47113439148e584ea39fa398c325125d1c8e39887228f5b25f416f887a889b0cb43d6416b82d6126422645e586961d4a226c1730692113447282770bc92396002869b03a21492254ce190685103e18b834b1a3105ae207816b095116be13185ae904b05cc26b44a9800a11540b9844d005220920b5c00502e612a41a2844d069233f40b584fd00423a9a413c64d1465209627384a91c16135a2d7c3e30b5d205605c80b706c51dce101820110c91db60eb852c8d57191c3b9440f881e00143498173104e1aac1a4876d0e0d1eee1628362881f20542078173068a11341a48825069607d41318cf900f6))) (q (q (ReplayFast.packedGroup 6 0x57a51dcd1509a1289e14c82c5069206fc0644a0f941609c41a14a0b805605dc1a247d987d213f426843b18baa0ec43ec49cb84ea1d1c3dcc2a901c2027a39cc3010606012432a444f8a461a0430a41cf893e073a0eac739065a1ce417e81970c7a0cac0ea8aed095e22da0eac44f03aa1ce419587b90c7a190432189228f7303fc33f810313961ee40ce49cb8c7a1fea3dcc63f0c860a7c10d444f8e720bf40ea819701fe19fc31e8a0b141e12bc25e87b9144e0674227807b147210fc4f18e9312160b7414a473983aa18f432189cb0e72257a507cafd06da2b5a4e5c9cb03aa1ce607f863d0c861ce2505cad506da2bea39cc723027e1ce23bbc38f1e0d1ce6257815c8cfb0a6434e41d5941618f432181d50eee257a0eac67703aa19f430f8a0f032e1ce42578b0c8a4f149c4ab4739941607540cb84af15fa181c39c4a0f832e12bc58b4a0b865a075433b867d0c860cc4505861f10f1282e0ea8197139612bc5868afd0c0e2c5a4e5c643129d113e33b867d0c3d07560ea844e90d70e3c435444f8c7a190c3bb844f12bd1e8e1a5836e8eef18f439ac32d1395149e1c7894883ab039c07f84af01c718bc31e86430e46346c02f8d230a4e038a0cbc0ff0932073c51d87350eee038e0cb87a30c7a190c39181dd027e038c0af41978c5e18f4321863303aa1c8c09f8d231a36200424982cf0872065a3bbca3b0c7a1d3e3218a0b141e1c9c25089ca8e6b28ec24c863d0c661d3c39a87770f7d283e31e86410c86283c4a54e0f8786124a706c0ed026128ee0e781db093218f43218a3b0e46149c6914e0b942208044554a3b839e075c321894f0f71287e31e86430e45283e3d08958941718f43208643113e27fc197894a839f073c56d84990cfe19dc31e86430a5a2c444fbc5130e4d251e2898aea90cf18fc320864314022284100894c8a1f12643cd8ad50a1e144c58747f5881a0eca097c1af025d1ee631e86430f71149e293862f0c661d3c4008d1b0a020b3c06445278cfe19dc0e981c70a4d1ee64af863d0c8227fc081883e8f4f031433b867d19cd065e48180c90382065a3d1c62f0c6606ec0db84908ef319fc33b852c8edb12641ef474f8c5e18cc02e806109251d2e33b867d0c2a10ec1ef448d8cfe19dc33e874a83a32fe430a41cf893219fc31f863d0cfa190c0e7848d0e9e1d3443788b7115e040c25085990fe622b40e888b48e9f03fc33f863f0cee18f433e86430e9e257c51787bf020616442cd883f146628e44f086150c3e17b44a38a0e83a31de40e8474f893219fc31f86770cfa12842cf859d143e28b43dc874b8bb239ac733448d8c7a19043d189fe839f12643a587a7039e1284246874b0c7e18f4321874f020639bc43989f70b1e21d23a7c63f0fea16642c787f913ee1fda246c67f0cee1db431f874f1172282c43341cf8f4e12643a580ff0c7e18f4321887b0eae040c3fd8a3b1a8a073c705862f0cee19f431980bb0786339c2464e0b8c7a1d5c33b867d13c219dc33e8a0f0c3d28ee31e84990e96190c43d81030ff61d5c505c0ff0cfe18c43178633078e124c24685810b0e04f450547a789321e9c3a585910b3a166c07f862f0cee18f433e86430c661ce44f086150c3e27dc4bb87e1020621440e78a0f078610f42464a0f8cfe240c06480e1033927de33b867d0c2a18c479a8c030bda01c44fb47398c7e18c4317863d0c661fac6a283c71806124c24685810b0e01c409e843d05a203220e7c62f0c6604f40e78739092127de318862f0c660f1c2498581027a17bc06447a78f4e27da505c43d05a23c3c50589030339282e06e83de93ef18f431f864312e30cac4b847398cfe1ce433b867d032e070467347a789321d2c25085970b3e1e9c4fb80610932165c31f86770c7a190433e83c7147635143bc850319cd27de24c867f0c7e19dc31e8641078e148c51d47a78c6618bc24c848d0926071402e867f0c7e19dc33e83df029614b451f807119cd1d2e31f86310c5e19dc31e86410cfa18cc3a58e0d14221e9c2cb859f141627dc7058a0e9c1b18c431786770c7a190433e86330b2216742cd8a170f6a383450e474b8c7e18c431786770c7a190433e86330e96228c45585990b1e22a44528e0d878e382e2498581091a071421e85ef0192187c07283de93ef18fc32083c714151e8e31f864113ee167444f47798cfe19dc0ed852c8e6b190432187a30e6a040c3bc4e0985e63b32702c65106ae1a226fec5cb0a7e16f232ac27504f20872112c65504491bb616a86ec9bf3099c65f4df183fe3b426f5c909005537967a684d09bab09c41a44dbf8baa084c7964dbd8baa15721d5c4e9075611c25fcc43d17f136ee1f785688d37070434d4db188a6198409f849296ff1a04153403b80762dfa6d3c04b08e136262ee85aa899f133c1a44d7b887a348256cc53f15b135e62e985629aeb179c6ff41978cfe065a6b6c3eb0715302e31b831897cf30141b38c0a80eb01dc03a8be69acf07ac18882cf046902262178088872300cc1ba83ff0722357e06680649ab713a423c471f885e0dcc38f4d45919a351446488d50b1a233a6a7c8c910f6080c4324a4d83fa07fc4b848cd949a23344638593118523362c78599119929362cb859d0b3e29326a2cd4514a616545274d458b22166c52b4d3580621b9a690c2d30bf1347e0df83411b65) (ReplayFast.packedGroup 6 0x1b9c0cf8423056a24721bacae10c6216f4579873b084a2ba41ba817c84d30b9404f802300c205a4054829f0066005433b85d10bfe0f9430a842317f22bba011c16901520a7c0198063002a0b942ff8ae704d2008c1ed41ad808604a2011c421053e18fc320804707ca0ecc059802302f6063c0c98bf915822a7c57780ef005e06b421343e58c82190c1fc809b088a04a43858a9f0d4600bc37342698cee09a20bec3fb0dae169c38486fb07c905a614f8aea81530a7c06b8aea80670b8c01980d3019a2b346b28a80806700cc31f864105c60a140548aeb160a359414b804d15221d84058cbfd0e2d02a601980150c82190c14280a902d202c45688a8b0b6205ec0c18f5f155102c614b87610c7e1904142804d07660fe40588717150102c631f8643009a087c0f580210c820a5c3b083b307f2005414285ff0daa3d7c38b8a7b005e1b9c354870d088a15ac058817d14fd1b5631f86410ec20ecc1fc867f050a05ec0cc85b1150a15ac38586a31bb515ae2ff8227088a2a5420e81c10d6505a63208643159a2b9454185b102f6060c54f8135809604a2054c0330c7e190414f8ae5008e02a41bd87f4815300cc14f8ae5008e2b3400a867f0c82190c31982e30bfe2ba405486e7005e2a7c094819109ad02a620f869f0d521b943868763088a2bb41fc83cf003e2b9c6a68af10aca15ac11b8ade80670b8c14285ff006604d4054829f15d61b9c35186a90e1605a436b8ae882d30a7c57580150bfe1c341138aef099a2b040d086410c861b9c0be869f0d4a2a7c36686d5008604a40bd82c902d22bb40788149157102a614282e3026a00cc00a867f0c82190c2ff80a915222a0c37386a90e1a089c54a86d7151e133453f8199034205f47af8a7a8daf0fec5f745a38c622a642de8425102611141fd8a8e8153005414280330b4602a457545a38066190432186e70b621a840bd81830d5a3d7c0438aae826b00cc5668ad51aca2a04054c0871c5a1aba032c32d10e9007e31f86410036368200ac0a901e6190c00f862f0c7a0b943918109063604d436b82e3004a18bc05480f30c8618f4391831d046e159418d830701ea0054031863f1bf6007c33b82e50ba217fc0b0824310ce00c412980650d4e1bdc12985650696190c31e86770bfe12f4393861519ca26f435585a290cf18fc3208ab915822bac5738d4108422d1c3658ae50e1a36dc6d246d78c5e02a407986430c7a1c8c18d8307021203d400a863f1bf6007c17280d3026a2adc55f8acd1a8200c412981b599da1a9403541358372054c24681dc815300540318633015204d407e81b502b1090e61486148153190c31e824301d6190c31f8dfb002a219c00f86b30152107401380190cee19042e885ff0dae2bac54f8ab9005e29b43738ae70d3e1aa4360870d1e76111457783f9086a0ecc57483fb15c91b5e07586430c7e37ec00a8867003e1acc05486d7002a00c420e8063004e006431f86770c8217442ff8a6d0dce1aa4386844507f22bf236bc01501d6190c31f8dfb10ce007c35980a90cee0b942e88abd0dae1a7c3608a6d16123cec7188b0e94db10ec30a46d79a6a0052054c63d0c860a1405480d701a603345578ad51522053414c8abd15ee1c8c183812d0d822bac12986d690cf0054031886694cf04dc0af4a5b81ae111c6bf86e690cf190c31e824302bd1dbe31e86410c861dbc433849b093e255a433c76f0c7a190c71b88668edf18fc31e876f10ce1274520820111811dbe31f863d0c82126c24f8e0a888318bc31e86430edd005617280150c86007c33b863d05c6174430a84410bda032409a8a6714b61c8a533c6770c2a04d42f6801f004a18bc6b08a67091a0c6c00f863d0c86339430e850f8f36143c393479b8c7a190c586879b0e4d299e09a862f0c66055418d81bf01f9296e317831c88830b8c0128237143e18bc18e863d0c86090e09b8722836328cc2ce88b0802b005453840398c3a0c6a00ac6410c7e00546d283f91c660b9450f813714be0c1c075801f0cee17442ff861517f229d421181b1025a1b2c3868445088203442868a5b14e6026c0a98e2e802b38cc50f813714be015418386430c7e37ec53280eb003e009433b85d1050a29b401c8a770c2a15345fc8a75036204b436186ad0d32021c52d829914d201dc0f1801504120dcc1218a6f1852299a719ca6301b2287c18382e501d60b8c2ff8e3f01e603d40848a5f14c206a409686cb0e1a38cc53a81091c8203cc06c801f0c5e18f43218445083a03240e38e4386361c8a720c027003218fc32083f90766027c536840114b538fe17285d11c62298c33f86770a5229d42888e3d8c7a190c3934e37893a25a2719c423004e006431f8641044e11141fc809f07662a042008ad09c63007c33b863319ce07140e080fc9c5f007c3198e2b036e06d407e4e2d8d461b9a715c1dd097a1232610cecb1d920aa23b0c029003a1d8259cc3070e451dbe18e872280cf179c3b7401180ce002c00883b6965b2ce4610825f16592ce612982551671074e0e9852493030d3c1a889809c4f32541b48c129c4b114c1914e2389ce075c46c4d79874235e25f2c44b17c938861d288029c2f138c2588e6c9c2b0adc20a4e138bae333a708c4db09ad346e30c8f430c2934562ed8570962f05fc0e64afd87660f6a16dc5d305b52bee0868139094e)) (q (ReplayFast.packedGroup 6 0x14b402f863d0c861854672850e815310ec05440b18c7e190c0f5821e815330a42be80290799014e029872680d70724000867f05ca110402e806b143e04ec35988d90c7a190c3938a710a221e9c53a40878002072431e864314e61de44fb8a7080d711040e4863d0c86051c0a7877900d62ac43938513155d01ae0e48441029e1de4317863d0c861c8c3938319069635640ea40538c7a19043218197039e00ce24d892280433394577401781da1052007c0771c2900063218641002a005c007802d0532008431e82e505c60a143918253000205346d181b7027e00cc0bd818f03ae008c57c8ab11592078c69b8de10d7e1b72019c41d04a600c433f867703ba142c291843900a602cc1fc806b08861a8434c803280a7018c1ec40018c8618f43918641005a018c33f862f0c660c6c18e81b91b1e014c28f81dd09a20fcc3ec83f10001014e0dc818f1b9900de00d809e805b064c0d6400f801e19fc46c400f802e0a64010803100c6005431e86410c860b9414285ff0e46094c393800f035a02a40ac805d02761acc20e806b0d421aa435e86990e1a00cc06b844507f202cc0e58a9d00a62b42007c6430c7a1c8c183802104a6005c14c803100c60a140bd809b005a1264007815901fe064401b81e3010e2afc55b81b51a81021e12980310c7a19047a386a10d320824103832d113a1f24455403795862aec56780d31a75003e1298031029201ac34f86a11a7e1af434c8087154634dc0078036810f0c1c12981e30e0634dc5508a9d06220da4553403395ee34e4557402d8c8618f40108723002e0a6403182e312a205841a4813b027e008c56b836906c22c02011c63d0ede1d3a00bc021006219fc33b863d0c860b942e8801701ae1b9c34f86c1005a008c1298087152602a40198a810a5a27da019c1d7006502a631e86430fde0cb43fd40338c8618f439183070e4e1dbc28681d5152a29ec0dd814503ba29f40c68032810f035c01886e70d521c3435086bd0c8612bc25e80bd010e2a040a9814d14f629f40768036810f19dc2ff822706d22a544228a888067350453f402382f600b400b80d7004200c437386a90e1a1a8434c86bd0ba207e415480150cfe19dc32086430c660a142ff825300660e3436b841b151e014c53d8129003a008a029c63f0c8634dc17e800f10e621ac083403382f618f43208643151604d453d8d3705fa0754007810710f6112c24e8468805b005c06b802100621b9c35086990d7a1ab431e8643050a1c5c2d8808707f20ff40bd8253006600b469b82fd03aa003c0f381e5020e21ec225864b0c5900ce32185d103f20aa400a867f0cee19043198129003a012c0118b02805b0a142d8817b002e035c38b83fd07f2008401886e70d421ab404385d103f20aa400a867f0cee1904321863315522ab41bd8023800216dc30a40178ba200840fc82a9002a190432182e505c60a140118017005a04a400e804b0152033438b85b11ba21a7c0298eb7016205fc56d803315a102c656280331595014e1fc80cd00e6014c33f86410c8618cc57f8ad501de06940bf8001158e16dc2668b13161e0afc218870e806718fc31e8643006502a631f863d0c862a2c54b803384ae1534464802f865a21ca016c67f02f606642d88a81005a0da4544402d837e0d041b0401782a60514017801702f616c454840178c82190c0948017009600b2017c62f0c7a190c721402d8cfe19dc0dc8ea703ba2a4429180cd0e2e10d40774023955e008417282850c7a19043218a910b6205ec0c1818115aa2b1c12e82fd03aa094c43d886d097a12745864021805a035c011802f052e1d8401982e30ba217fc05480b100422a2c36486a90e1a111420e842308422a5479b8eae8043174405486770c2a008c017863f0c86013410f81eb150a1744016867f0c820a5c3b083b3082e008406b803305ca0b8c21b8a971b461acc30e824d14fa067c6c58a88816318fc32083f90162059e02683b281630fe406b805300c617fc54583fb0d922a3c34f86a90e1a02c43728a8700ee18c42de8a990b461cec21282b9152a2a34223870f06e613cc1db40b1886e0f6c1f083f7095e2b641e640a9805a008c01782970ec2190c0198063002a19041728285015202c420085b102f63d7c5548181158a20b412e40b181ae1c5a054c0d70c7e190402680b0805b008c01782970ec218fc3208285005a01341d983f91522033438b402d80462a4414280cd0e2e008c54883f9004600bc14b8761002a0a1401680a901df2c2c1ff8b04815319fc32086430c6600040bd85b0805b00b414b82850b4a2b647648af516222bdc0f482b5049a09ac6c28d5e80030fdc40980c5000205e4269402f95d6008c541802d019a1b9c354870d050a16c40bd871707f200cc31f864105ca17fc1fe840115d22b941bd802f07662b9c0258421153e111c0c0850b04ba2b02017c06100462a0c01685d1006619dc2ff83cf0c2a2bb45fc8aef0846143452d4023804605a4054829f05322b8403b803305ca0b8c2e8826902f6063c0c98ac1153e00bc077806100a619dc30a843b17f21b9c7038da30c3a2bbc34f819f15722b8c21186c10d9a1c3c0b38355025909a6011806102d202a414f829915c201dc0198053002a190432182e30ba217fc0d68a9f005e09a400d8099008e2b941ba843b17f230a47038aef15be) (ReplayFast.packedGroup 6 0x1b5625b86d4849b175c1264775858608da3b7c03f1b3d1d8e2e78de28ec3129c6d847518cba2e0a3a7c4dd1c6911060c984408e97171c6eb47178b8a35d2039c07316a51c3e02d8c248e1b17445b142b3884a0aca385c4df13b91c262728d968e0716ec2e0843b0ea11bee06f80b283c3037c0f0441580923442067c0cf162d08e611c8237060e0ab420a41238b9a17b41e28b4e8223048c08881bc85d7139417540138d26004a11dc2cf04751bde2758119096e39b236fc4490c72207c23446cd84ca1b7c3ba868f0d991b9e70980048dcb08dc764853d0ab91b8e31f8edc8dbf0d7c4ae408f80e2023c074437987c20de41ef46dd8d1e1dd2366c9790d9a25940c484bf12e51b5e22a88488dab04741d384748d7f14dc791858105a21afa0fbc23103ed1b363668e5512f51b3633182648d930e5423846c18232058a35fc43d0bf11af61b3860a8d7312ac24742998c820a62356c8bd06622922353c2dd0d2f1a5c48b46a38d46295c2f08a588d4717742ef8a548833137c2e983eb07361062249c65d09251a865e8869f82360c0a00ac50700291a6604082948cff18f432c881c8c5f14e4309c3a10db10b362e085bb059a17ea0e8c1d10c3d184627484708c1328347af42ff85e60bfa008c31b063a0b3c00845eb837e0d8a2f4c5c9199d16c61958864858f04fc1638b408b47093c768457d86060c0408d8d9e8af714bc3108ed70b7915ae0ea8639197106ee0dd85828acf126c3cb44278af2370a11fc427047d147e30986110d05028e06f80a28a1f0e3c236450581ee310a279cd9913be0d0a223c791108d11161df866108a619041d383d115f6130c68e802a888737946d4417f98222fb40bf8b7a8883037c04fc043013d10e63498e908863190c31d4429895e366a213c24b165908fe5968249047e2cc2211c5c91cf509ee014827b05020b347a2441d8a8e07521ffc025003208721fece390abd0fee2e5827505510fc621f860887cb173c3498a2485331a4c3f1412182420a621e9c13b15690f262f3840e876f17ac2f44375871e153a1b9c5370d710d5609f84ab098608c4180835508ba0f242494355856e0b1e024803f02bd0ade015810b1b950ad61e38f22853f34a46ee429984220c12141c1db0a5509ae3008605190909a631b831a84bb017c006418185e6080c70482671ed6060417f4257821e39e2126c4df0487190c341422d873e356a113c6350c6e33d2104c5c704f23bdc6eb42078b3a22b20f4c5cb1bfa0a942ed8eee83cf071c28441e58032043c3ea41e38b9609d42e041d587de37620e7c67b0a0907362eb8942837718d418c41b585a63ac20cec67b033906b632f831a834f17246ff419f8dc608b20cbc2c11e4d063e0f88d2d055105b636f86a68023347411b400d83d6014a005c42103461204005800d0021038e21b80e28017068c240800a82d30b146804157834e10a20a6c3f709be134a077c46301dd04ce23180fc820f04cc677837681e303e4188834481df15d42bd40e3858e02f2005c00b076d034e36587010775021e0d78086817b016c6ca408780ee0adc6a3405386fa3a8201cc1eb1b9500b6047819c80470d3c448402186a20d3c4c1401f869e26041a88932802b13840b640018c5e000400f8a1f002a0c7402e802114c606dc35980390e95005601c80210002007c5318a1f002a19dc17282e30ba2008c118824300a5008e539867f0cee19043218c211d9200b4532815f01c6008c6268da280a7007c1ef8039803e00040108a63143e18bc33b85d102a6053452e831d0636297c02f81b90d6607545368a6f090629d421e86770c29007e31e86430e46021c010863d0c8600e400f814b0ef22a740298ad6803f00e4043862f02ba0c7418d805b0cee174430a81b90d6618cc17285d10bda034c21b8e2b12a6250c00f40398072021c02d80210c5e19dc17285d102ae053c54e8ad3156e0c7418d80ef159a0f540ea861515b6120c0c74039810e016c31786770ba20f4c30a843b0d6604ec01c815c810f016c010867f0c5e18f4321863302a2051c0aa88d915ae1c8c18e831b01de2b34011849109260f0c0e386b2804318f43218b39004101ae1b985668043072405e802102b2000401080bd14be29c450f808700d6017c00a862f0cee0b9417185d10636041c0b48c21046e03c4014841d032312bc1e641698462090a083c62f017a00040108a1f0636297c538806b00be005417285d114de10840788c210462041c0248e00820f01ac50f85d1184208c402f86770552041c30a40f1834603643208643053206b40c88a6902f6298403b80f11a82105436282b90da629e40e68ce50a2229d2010c08702aa18f4321872300d603bc04380bd00be18bc17285d100420c6a083c5ed05060d6c3594021839219fc33b88d907a60f5430a802119ca065c71e8169020d065e31e8643137a1c9a0c7cce5020d05a62888aaf157a2c2424181d4820f095431f864315662c1c17e854d10e5008631e864315d61c9c288802081df00fc05840bd810e01ac000814f143e0c441b48a6a810f19dc0e4867f0a5a021c035805f017a041c31e864300de02c4391813f01dd041e33b81c90cfe14b41728a1f0f3604ec3d386b2817b01ac317863d0c860b942e88e43039202f2077c63d0c861c9c011894681a7017c67283d7100202a205ec6770cfe))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7ac7ac8581043e1504350400f83d6016c06986bb001d034e06981eb01dd003e1e881eb01a600fc10f800d07aa016c503849301e20034085800f01f903c66968d2f03d600fc10f81f11b3e0d0c038805b00560e4c0788117013e2dfc37340f183d608d406380c3001e03c2077c03f043e016c0138bd081a70f440f5805b046a0b442ab8ef701a61602005c7ef0c0e18040058c8281a7003401c810b01a500e60078b868017181c3008bbd001631ca006c3d103d600fc02d8147001a03bc0f882351ec6281c06180c705a200e42ab808717b603c6708850909b103be6e581371ded014e1bf88411ec5003e0f5805b007e0c0c10f83a10ab2155c007800d07aa02c40ae81e101a6014c3ba8ecb054d03b65d78bcf1792169c132405980b2329206dc84b146228d42f08c9681a70f547b1837f0e45033e46a82dd10c901d663c8c7f00b319a4351400f83d6016c3b78d6f007e0e5c5e8400d83d600fc02d80588013003c004800d1799016607c8ef71b9500360a58c131ace0da464a40098012295400681eb007e0e5c1688156801b016403a800f00120f5401f80b103d6016c30c80cf001a3b2c6e588410aae0e943958ef7128a04dc5e98bcb17762f5c5d885a70c0a296451a849d1431033e0048f6307aa0dfc181872280eb07ac01f837b00ea033c0f882351ec6031c0438d9f1bfa0fdc206840b054d021e1bd8086819f0dec00481eb007e00347658237018e372c043c3a10e560fda03ac03f00b607ac50280b101dd016600481eb007e0b0c02c400f80120f541e881eb00b604ac03a81f11a5a08d46978f63140e0b44249808719462e4c6558c7118ae3234076842501b606bc185800e810f18642b2805501a6108406780f109020eec6a8812f171a2e3c0438b90825f38340978c9d18ca18141bf8a39065222d2078cb971bde3262067c4210d961b1438080cf09020eea069cb951966325465b8481025e10bc069407580120f541e8803f016207ac02d830700ea2e546598ca3090238346e586cb072e0e843808377195a281407880ef1eb21cac11e823680eb0c1c00483d507a207ac01f805b00ea1dd4765823713ca254c0638dcb072e0e843958ef707ee03ac0988cab18e2315c646842501b606bc0074131834604c40968481035e32620d1c42100aa1b2c3628701019e12041bb8c5d18ee021c64940cf80aa320462f8c99010f036c04340758466002401f81eb00b3372c1cb815680a73bdc07d8e9a801b197c00483d507a200fc7ac8a2d0b02367c34085d70c72150423983b2801307ac01f815100b20024006807713ca389a006c00901ea03ac01386fd001a068c02c830707aa0f440f5803f00b604b436286d300a632a45f585130592033c0bd8b790d3a037404f871d0742087a029c0eb0346036407a803f03d6108403b8ecb00ea08e2004c05b03d600fc058805300b200fc02d81eb0d761bf400681a302a20f541e8865f062606b4765823712a6030c1568ef70056367c10f8371050a0d0c08b876b1c4e0c54004836b14b500266558c57194200245f5431594ba31c2006c0590dfa0da401f80b103d6016c0068bc313ca0c4c029807781ee042c3d9821e801b00fc058805b01e60c5400640598dfa0f541e881eb03e234b411a8d2f028e0ab41688a5f17ae2f345e38bc312f62eec5d8842501b2181402c81a500ee335a52fca5f18e20dac6464a5f94b60dac52ecc7d0016320252dcc950016326237ec1510dfa34b46978be68dfb0f540a88c1907a2303c0a38ba10902304c210803f016207ac02d86fd0eea27945f346fd860e159432f83bb0dfa33b409880eb00a528b65168a5583d600fc6e54a2d9eb214dc1e8855a93ef27dc5164a3b983a0da464e4a2d993a28b41b48c1c945b35bc4fec151060527de6978b1b0ede07ac4f28d6f0606197c7ac8537070a25ca0d6cec9028e06b24efc2531e8d277642282cc8c931274324443783c610dc66449c183b603a2241c9fd149628e424d8a1c883f28fc2788a2c835731ec2418c6a8353172c2a382730b7906860d081a9034606bc5ec41a1883e06840d58b9e883f2e745cd422984ea35aa0abc05f005608dc11a84630f6503be077895281e307c4765865f0452358c07881770265033620f80d902ae34f2044c0cd011126f63208dce8e9f02ac3a747f7937a1fec2c787f6937b16442ce885093030c3460f497b97a6144c5e64979861a2f0a4b9c05b007a37aa248c45b0921180e65a860318f125c6383835c92cb0e4c385495d8c760c0c07b8052928f221444784a11101250e34984e51267187c20b80e1122d207e2ea881f030e3bda48ec1ff0aa1245e20b8d81082121ce1f781a687570eac31c8b24845b12dc1164847887e183a22fc4af027e211c012845f085227a2435c3a10e95219e1e38760903f207c2ad484984de16fa423c13f02ba305c01e8128908b17cc6ff481f9c7208542b147e7830e1f9a404c269059e19ca053c0a7101120060668ece8fb7114c3ed47f5869e1a2c3128aa48fdf1fbc600860318291fbe3038601180d1f8e19687428fb3349c4be47d592e223223e4c32d13811e9e27d80128f370d3c6ae43e79e9a0f9c29246e79476135a1abc3571ab10476086811d00550e1e09b8386819f068406745e98bd21b9a214c65d08511e5e1588ea28017036400547918c8238923bcc4db1899) (ReplayFast.packedGroup 6 0x14fc75245f18be217cc06446cb808a087a362c0b919b1014e1c6805285530a9415486c381c20bb235dc1bf0ecd016e02d8b2281db016c07640db80b6036a07bc05b01ed03ae02d80ea882b016c20a411d80b60472359c05b103d0e1e02d83868d4f016c38146a180b61f9a088c05b02211a5e02d86a083a3016c0e8442780b6109a222c05b0889082602d820887fb016c1fe435580b60d52282c05b0a0906f602d81bc8d0b016c3c3444780b6111a1dbc05b076d18de02d86ba836b016c0da461d80b6289a303c05b141d181602d8a0a8c07016c71c448d80b612322bfc05b17a115e602d8b648a23016c48144b580b62812249c05b12d9120602d881085b7016c16d447580b63bda22cc05b1e0910e602d8ea6885f016c30e442180b61aca206c05b1c0d076602d81d88817016c67243f980b6339a1eac05b0e390eee02d8cd0875f016c66940c980b60322015c05b00550dee02d845886ef016c50343718c860f921b5c5d704850cde0be8cc88653112c24e8388862b059426a430b9b661352164c5c9197e1544131852f0b790af62eb809b05510ade376860a8567016c29c83ef1bb209e415980db075e1d2a159c05b07de14e46ec8279055a33dc1d7839b14150ab602d8cb902ee391c1f785c50682109c2df8ce504d7023479c423984720d0465c423d887a36aa11cc5c907de07542df853f1b8d06be7238dbb0c72137c1f781d51a3e13520d0c63b02fb016c2bc4155894e3a2207ec12101f904c626f8d7c820f172c34140fd80b639fc722827101b5039e66a8796819b039c16082ec818308c446d40bf93022e945d34089857a022205ac2130555018626d843880bf137473e405d8136175c155405b80b60c9c196805d0ee2017c68b872e80bf017402d8327065a1dc402f84b7023e1e0202fc05b064e01743c68b4900ba016c19384bd095e1dec3d4878e80bb016c198805f00ba0c5c339834b00c22d2425e877b0fd21d32030c06100ba12bc5be405b988e03f43f580c1017e02d402f805d00b61d5c176832505be1e4c18b8cfb0fc236e406640fd988e041c07e87be820f12bc5a440fd988e018402f81070c9e03f43f08ed70b11041e623806100b6041c3eb81310f2634343d286d90f6a0e34225876d08d104c61928756820f311c3ab832b0b221e2c4108e4a81fb017c02e834b062e0d443c940b18d2602c2068c30d187103362ef8b43188102c62e88242810f0c2c1848baa80eb25e46244073884618e47234055874a12d467f86790cf61e62029c4eb08f100fe31a8637096a33d2006c53d03d61572004c10702aa0544058812b00aa00240f58053001a1dd47b18ecb046e27944a980870186031c156880916ee340c08f810b022e27a40bc80fd07ae10cc2e18e110a1200fc34e8df704260fe46a28239196e32c460e8cbd0a22033201fc107001a3d8c058812b03d608dc00489e516ee340c08580c3010e045c0bc89e902aa0f5c219815112a63b2c2e180fd00b600fc01583710eea014c03981a1047a06bc09886a300ea19a4212860118ea314c63480d102f908f6058810702a20554029800d03d61dd44f28953046e00247b1812b16ee340c08f811713d2042c061808702f203f476583d70866170c40480c71c2201cc0d0850913ee08e67138685090609ac28689c70d59068609581a100aa0a141098d451476389c351823918ca0da4602423986620aca0d7c1af06da306c334825b019d06be6338369180d003601f810703d60024006810b02aa016c01583c107ad06b6193885a82ab055408341318d4e1a5c16b8d90820f07ac0838f6313ca02c4095813083570b5c16f892081a3034406c8b5a83470b7c16e87ec82ff17442ec41578962138c23c414b890211fc637412f825e0c9c19288b6825f220c19889a0820f00240f5812e816300240f580b1028e04bc0a381eb007e016c7b181371b9638e408340b1801207ac07e80b10eea3d8c4f289531082055c0a8815502962e8c1b68bbc8297052c6a2874b0d4619a4494415781623d8c0f589e502630024098414b97422f0c1b58bba82632ddc083c3031a0502c600481eb001a27f4004810707ae07ac01f8107016215fc2bb83c112e60572083c1eb001200340aa830281fb00240f580fd02aa041c097c3030019041e0f5877512a6186207ec00903d600fc02d83d718521864764800d08ca0f0415b40f7823a11d2078c36906da2eca076c63b01b7118c06d40eb885211745ef40db88c200aa069c0d313620cc444340d3864e0c944644039894222a2007c00f064a0cc4411400f8fe20c9c3fd400d807e087c29b8d028017175c6704009801207ac02d800d001e1dd47b189e512a618644208d451dee002c0a880390635021e0f5805993ca3b2c1a1400b83d6016c004800f1ec621044a987750c32351477b803f0aae02c44f28237018e3b2c1d283a1010e0ab4061800d07aa0f4407e800b026606841a380eb128a351439583070216042430480f701da37dc708812d0a121b0c36780db0c060164240810702fe034a06dcd4501b603c40d5400b928a210430c83d507a2002c39f80f71c22120c49440fd81ea057207cc1b91b99034e5f68c8f066e3162007c00f01a607ac01f83970466055a078c25b11aa0cb466340ef893a128445640d380b600fc1e8800f01a615d432f80b103d6257410f40d38cbe)) (q (ReplayFast.packedGroup 6 0xbc2e6865f0c7e14dc03686a10c2a1f94065c137063a0024484815e80db00bc30a86b10fca173477f83a9024614dc32f814f0bfe152c77882191aee18240ef800d01823c8c2f783d102be04ec06480cb0cbe1594183831902c605a448685a10e221c4c37a8d3f0de21aa4115806d16662c7459a82af05120b8230ac02f0b9a3bfc1d485370cbe18fc1e78f23046203b20a7c6130a7618d431c83a11af218fc0a783e100122f74387414f8c2635e433785cd09d612bc309853d0a7619bc1d08137029e00ac2c0c783008a10cc20944ad895a0a9a0acc23700121b140ac4577873a156c31c853d01ed13ae31a84ea8aeb0eec29d848085b7158c1cd82da89d70c7418d800d13c912164f4800d098511c605d80c503b900ee778803b07c1115e00483dc88a312dc74487710d6d113e7278d58863f036c26c425d860e191c03540419a96348a017c3310cd2010412e802f06020c0c6838b3b01fe228c3e0831e84bb01042c7859d005e0c041818d07167603fc4528b7304b901962e884210c3d00be032874d0b2e00ba032c58f0b3a01921dac4a111490e1e014801d04390c7e457859714510976331858f0361005622d8014840f115426e86e701ea135a0e2c63909a1056e05b8816825717142f38614808304ac32f80bd008204ac2a18541009d02f632084550c75013e0898302808304ac1da88670082013c0e38207038e0c7c05e404f876a04ac020878b009d02a60e587f2809f12dc054804f016e18647a186150cf613ac0dd80c10389013e25b80a90cbe0d8430c80bd009e160429f874e817b12dc05486190c82197c2818583085e02f431c85430a820f8436a8387023a056a054c65f04660b142c1861709d5010609584b710ce0974054813b0f02010467e82310aea0712054c3b50256219c12e85ed0bde12dc32080c900e20f7c1f080a90f020e9c605838684bb04ac25b83b504ba08cc118844f016e18647a186150cf613ac0dd81c4889f097418fc4b70cbe1864027858109ba13aa027c23104660f041e28577023a10846c980bd038a086c1d3804e84bb197c2c18639063e1b5409b81bc838b19041bd8e9a83770e9c1f0803d08f104ae1da848904ba04ac0dd81c7038a081e2f6878c838b06ec0e381c5078a115c28141c588a208cc23841bb8cbe0c6c18c81c50466121422885ed08ad04ae12e83b5091206ec119812b038e081c2f68450840f0ed40dd823304ba04ac18881c70c32122432f8b6d08a202ec1e284350eea3d0c2c083f90c7220cc33d81dd09ae05dc0de806f07b604d40ac412b84ba13bc09585db1dd104ae1da84890c8e06ec119825d09de197c22783c50eea1604103899d129e2ddc225812b090d113e1da84890c8e06ec119825d0cc6114405b86191e8624d4103844e837709741da84890a0606ec0e386c10f1b17bc22846c184ba06ec0e383b50a06122430c82c508a106ee1da850304ba12240dd85ef11fa114628480c90d2612f40ed87de8377197c0dd425d8cbe11443608233076a121422b85ed04ba1e2e1a586471dad097618d813b019201c412e46c188a2191c32f831908e20d2c76b451780120f6a238c65f08e2160a22bc2310cbe115c2c0448584620f0434b425d826e190c1ed83df04ba0524182444f8e4e2674227894e88a30ed44ce8489129e1b0432383b5025a198c393844f860e01ae278868b0a2e069403586ea811f14440648421011d04b634984bd089d01ae5b9844b17ea11442428487025a33bc03546c18932081c349844f8d8217b42274207840e1c342ce88e314011c3644f849f1141081e4df849d0942081a360c693097a0a0c22781d30d810d6e0de8211060a010c386435986b20d6c064478780960c123c0c0a919f911c62a184578a821a5a1d6c5cf1285044e0938112873313a41d6847308e20e6408e43ad89d2115c1bd811d075a11e2275c5430f0104462758639022211ca3c0c6390a82047423947758d2602ec68d408d89be3ce4268808d01b51b2e15286cb054d188e34986228edb369c23947578d26173c376c01303a21bb230bc6810cf6185a360c5ef0191140e2f683c50b11100e22a8402876b198c6a283b5091304fc22d8428876b0ed4466441f83ae1b021dac663083e16642ce88b50a060cb473783b51a0e22a21dac643097a197c18083030236042c0de83b504ba00241f043b58cbe0c745b4812b076a1222281c503083e16742cc8663117e22d43d488a9065a341c7374503883e16742cc876d0ff1107e331841f1a8906d60ed81b4883f107c3ab8501827e10a41e3863918762da42818501046603240388c028227044c01547578eae1dd4466477b88960e223bac59f115e107c2cf86630eea228c19683291cdd1dd625e864108aa3bcc35b84f50ee30e5408e476f84622da2099c17102651db668b876c880719042018d86883f107c51f859f1171107e334876f083e20323b7c8cd0eda0c0418180490c8619a42cf8d070216228c223844907111db6331832d1cdd1d9e1a7836e8bf3197c2c18b69078a17e23afc4f10a29107e277875f083d1d5e19888c687ab0c0c1ea83008e9b0cb44b543238a0a0c8a397c68108e11c7622e86848e070fd40f147018bba0fc237ec1731c9a03f40e387068947128c3ed449189f61242376c6930da7139429646cf84c615ea15bc5dd056d0dae272836a8be7) (ReplayFast.packedGroup 6 0x844b0412d801a198c069859d12c2398c096439b94560c0418180491ea21eec1a1439185aa0e42010c59d00410e46006866301a616744b083270b3a00342c588848647003443e859d13050c463138552856b197415a42e7801a23ac2ce885a85c300344c8859d11010b6e00689ad0b3a222a017c1f9005d0b061938888855f12b41524207840e3a22134c5d7137909764b08688846f1a4c2154227837a0c8a0dac1bd0b050646006844c824717342bb40fb87361cda07ccecb0621032e0498416814b04fc35c406d8ba60b6a017c55f0ac618e429d853d0d02047423b401d81b61342006c02f003a003470b83a509620a7c11383e10012051c18e400d80da03ec006801d005e152c1808d17097a084c10b8b3b0246171c2e985590606029417483310bea032c07c8c9f19062e141b68c1b02a20f745a68433072232ba091c00d005e0c0410b820f0d62009c34b40fb805e197c006801d00da0c04107821701f619e434085c70f660c0c2bf83830d7e14a40a9852281f7003401785370602085c107865f003a156c25e86b1029e042c533400d8662003207cc1910bba3642072c7531b221a22006c06d001a0aba065c06b0b262294060c49d116101ae454849d1169003607c802f001a156403682e7105a0072006c0f9003a12f401785370cbe01b431f800d01961a82006ceff009a14dc32f863f0432003406080e500d63c8c18c895b0ae606d4264852a81e73cb4340867910063d8429680f30a5103e6017806d0a6e36f44018f610cbe18fc74d806b08ea04dc5ee890901f61cfc404826919f203e2035c65f046203042fc82d306310076017801d074a08dc1604039828e19ca00ec06b005e0b04091806d05c2167c2cb8a151486007400480390892097451842e185820c0c017806d02460b04035801d001211240a3831706960b8424242c180da048c160812300da0abe19683b480d70c0403540b58baa02d2035c06d024600e418382af058201aa1dac8750b2621e2157c2af003a0f4409f8d231ece0d2c27786650d150abe017855f0c6a18e4091801d0c7e0044037813707f900760368123005e007424c8039074a0f8214fc55f0ac618e43974039853e00e42c983b5117500e601c88be853f167c2cb8a430942285211bc237041e085c1bd879c846f157c182853b0a7a044a0acc5d50d410076017801d074a0aba00ec06d003a08dc0ac829f005e084c174890c8893198418e81410ae90a7e09182371676191c036830708920d2c14f4485917e356445a4449846e05640178213003a01b418b8303028a0524174892883230644468429f853e0b862c988bb1ab222c2115c2150456156a035c647053e164c45d88a500d622c214fc8bf115201ac45a4237860205620c8c5931195056600e83070986182200ec12305c207ac4f28ecb005e00741cb8475026e06441a18493021605620c8c12305c207ac4f4829e803b048c76582e103d608dc06380c313ca0f841ed801d0686048c4f48d17079a10cc2848027070605e426c401d824600bc0c88027003a34942ea86b0862308dc16182a485c30c04017806d024618fc24289e506260c4400d802507fa0e3428b8011095e1124160864708d21684170875f1151145e0918301090a3b2c4f28311059e00940af8161026a063407c4485860e348c30442c18b3e165c1968974824701b40178123074a0b9c157c4b707c103be077870c824700bc091839700da197c2428517055e2f741dd42af805e14dc32f84850b0601b431f8f230ae60b04605834b055d145e32f8f230a6e160c1e28f611a422f8a242c231005e048c1d48484824701b401782e707c2126409142e78a6e157c3a5865f00123c8c2c183c51a420c62091c02f0a6e157c03682c1060e0f6c1e081230c110b0629b865f078e3c8c11882c108ea1a9c35f88288583145c2af40f3879e1afa072c5370cbe0034060843b1e4501b6036802f0b9a039435980f3026e176434989e10dca1852079c02f00da0394359865f0fca14dc017863f097a032a072c02f0b9a0b0403689350bb21a4c4f082e71e363d84072820f042e1ac401785cd00da176434989e10dca0c0c0798615862e0d2c35542c1805e1734072863f1dfe197c3f2853702d30ea40b440e5805e173403689350d2627842ec82e71a0228ac07286d51e3614e430a84bd05811b5634985cd1dfe197c3f283a90432003479183cf0fbd1b062ba86a78c7e14e44a244858c7e197c29b80ec85830de41ef80bb07e61a9a13ec27d05822daa036c485005e01b42e686c1042e083c11586d9072e15fa360c55d1d7208aa358c4750c06156a30ac6610c7e14e440e4485805e17342428577874a12dc2bb448580da185424286b105c2127c2d046b189421274510859711591216036802f0b9a1212354c4af1c1d1856017806d0b9a121414fc3070c11056639f81590d8a0a7a304c6470cc62674393806b129d1686501859711410b864fc8597113d0abe33187271ab2253a14fc73f1a960c5a115c4eb026e180a0b4c20f01d901b601785cd1dfe0e5c3f2806d02472cac1dd406d805e14dc11585cd1dfe197c3f2814f02461854036851104661a8401781690f6508ce08489548457197c2f782330b0505a601785cd1dfe0ea409185370fca197c10c8d77001a030456c85ef000a0c7414f8c0a829f0f440048f2280db))) (q (q (ReplayFast.packedGroup 6 0x27c4040891a8d7f1fec44e808110c91aee085811b00550f7e1ef81510a55152667485488d7327444e1849b13910796270817103c91ad6469859b14b1123e42e848f10bd1aae229879c8d4f0c944db4127912a27642cd89d282273d8c180404f8226049c01483010416013a350c5c70d6119a610782e68ccb227406788650d321fea316c0ef118222dc24d88aa85cf180c173462b8b2a214230aca09071e279a304c2d30b0517f66a18d4b03310a7e1d2829e8bf3214c51b45598ab227d21c5c38b005517be5198a17093629122f6c2730b1117ae1da804307f516de1db85bc8b5f1264781442786b20d121c5c0db071509ee0be827b00550fd601583f5084d168621e82cc8b3f0034781447388e610422cec5e70a7e1ffa2cbc855163229222c9ce19072b0d0c2dc8362824f049c1ca40f18a7e211461f85c081a303c41b680d08b1f2e7c1868bf68b1707e42a8427b84f6115a05dc0b9017617ea140c5b705010e2e1fa838a877f1554529413d877e04f21dec381077a0b322c4c7b9054915e62e285e71269053626984d90d022f840a645778c32176c75a439586f60e522bacc9118aa169c64d45739da215544f78e4b071e284a2afc8370d15115e1f68dd886fb0f041be84570b0d15661c78a1c8a8310cc1eb453d989e0914640453b92721c74015452d83fe1a620b6c16d0e7914a60be85bc8a2f0a6c1a445098a1209141248b3e8a132cdc12c8c3c8a07140c1868309177d140e5d48c44895b0a5c39244919a660a1a242c53106e9110e33084ab027e124216dc2db064e0cc444543778bba17844da42db85b60084660864705c3177435e875285b70ddc22184ad05b6173425582e10cba11943f2814f10090b8617085d885b7145c1bb84ad1c4612ac24282da895b142419380210cc612b433583310a06220228bce5d088514262218377089a047c70b44438cc6034c221844c8a07127409744b38c96123a258c327066222021bbc32709620ddc3318331128d12c6683844c895b192c331812e8953047c11644938a9e189c236448f893a19aa242c4ab0f4d089629a85e104490b6e26d8de909f602ac16d440989de1c121ecc579081200aa175c5d3097a19bc1d082eb19c210cc34e83d8823b04744a5849f129911ce21983d8889314cc2a786b50c59111e07d83bb00d9044e0ab811304160c12221c02111ad02c626d80b0883f017406682bc881305bc35d897084af095c35943fd8966107a018c03113bd03ee29d80fa86ab19741aa43db8c86111a1e5c45b08850ed62e589ca874f0af42d78900802707440094395822616121bbc0211e0508d622d868482270e9c1ca811303230dec5ff408b9cba1c8a010c08b0042164c2cf8327001a08d4444408b811615dc1bb81908737177437543898a820f041c984611ad90dde25b811f0d0239b21b9c679054908d60c8800d011608d4010859f0cd20dca045c00d0cc6022c2cc80d2856b1f4c0e18160846b203c11a82b486e700343ae800d0cc61dec097423585a208d4172c20f060105fe10b8372804300840068cc081170084193808a825b21c4250886c823b128424e895881bb0e3435b408b801a26bc2ce888c804304b401081910602082c108837b0afe0e543ce4065874e012423c403786f612dc23984b70d920472010c1911a2e04b42e8800d006e02e405b80bb05ca019430c867b06c60084396809305560a9c20d81ed1b060e4c3034021806e02ec05c812d016e0b9430c85fd001a0d8c2e881911cba0ed404580210cba0f1c3a885870766150c0de83db01ba0a9c1cd8302804300dc09682e502fe02ec05b80b90c3217f40c88e5d001a0d8c2e88647071200841bb438981160d0c180829b00e2014407481530605022e108808b055501461ef83e107820eca01bc12d032200dc72e82c0806f04b402881911cba190c01b800d018a031c1b1850307ca07c411a83430a860f2c1c4439b81ea3c7a01bc00d025a0e6c006812d00a20b0406385d10bda140c30c8235006e063a18fc175063d0f760ba869b09a90146006812d00a20e6e72e844c80a3191c096819100a205fc1ee8021025a174476b893480a30144096819107120ff42ed839b001a198c375812e87fb18641eec4210b72065c180437786ee0e6a1dac1f1046a082c152438987120e6e006866301a616741938884871300843238377801a198c6ab812e86b702ac26a4051832204b472e812d001a064402882c08273084475c4051895e0f1c1bb839b0852032402881390bde2f6c2c4854303e20d0c1ad437786ee082c180413d827a1a6c7b342c1801a0b02191c20f0d62009c24942e788ea1b62170c71b12690b063318322825b0b84096800d0cc6113418082c10b1e034c2e682e685830cc4160432381a600342c7859d05810b9e10b820f19e205dc35842e1825a0034193833105822584762888a85b7116c3d584d11be61cec247412d825a0b6c092819085b704b4711812d000a064416d84650fca0e5c24942db80420c9c16d82e706460b84761862b0cd20e221cdc65d078e3672096c191025a1f9423283970752083c2bf439186020e442f58cf0872312a4180425d871e1022096c00d0cc6003c0c8800d025a0974180830300923d441808cf1068606fc5c4836284bb04b4323800d0cc6034c2ce807904b904b60068191073604b41c84021801a) (ReplayFast.packedGroup 6 0x127c39387090cf23382154c82b044d09be2f88ea4844f00e4006822704de0df468b80a503f20e8c5908ed10aa2155429883c10af20cc415443c18782119c1de43a3814a07e432384490aaa0cc4247806b05ba331414a84011132127444b437d844e09ce006866684df003420f8d170e761122113cd07044e00e42a5821a844f1b5c052403984e600e4180820b06060124321810b07aa089c13780f989ca12f41c9837d01f109be137800d00720c0c18083d502160f2c13981f90092190c25e857306fb197c0de837c84df00e4181810b060201240be83d504e6190c25e83a30162172c01c830302160c04024817d07aa0ca4139820b04de18dc217426f897a09bc1ef442f80720c0c180810b009205f42e583d5065209cc206c4bd07ad0f2e139804f00710e8e32f837c84e700e4181811f001a0c041058273044f042c0248643044e2cea1ccc46705990aa61e5889a845f087c11884c282af12dc274839f07320f840f584788073055c2448038806f0e7c01b83e1046211e20abc94f0072003425983fb133900e62068443081a00e471180650a62103401c86930ba2003425e86ed0b16029201cc94f0072019400684b3133a14b43704065865a0cc443a4039881a12f403284e500721cbc15480f98a8236b201cc3a30bae12f41cf842f007208bc76380f880cb12f44a7800d014a12cc4ce84e300ca00dc0f58039071a02940fc8554807316140ab803907c111e6308803908f110be2718036881b003433184b5081a342439387851339103625a84f5081a372422f8b3b0d8a11c469181b91a9610bc3a3871a881b12d427a8dc90bae117c59d86c508e21c6407c82ab128206e420644f59676029225ac66309631c9c4a7849f0b3d112605281f91641107e077859e81931aa406443c186620b321dec331114d0e8e04c83a300150c76695831c84e7191c39d866a800f139c00340918b92338c2dd8dd90122016a0b8c5c907de13f427f8ce3012203244ee863902fa05c465c426f8b4216ea02ec09b0b9213b420f82bd00ba3a4c0cc826f04e603d41768edb1e2a106a11ec2c10c7208f2197c5b30aa10ca61e083bc823b3d1475282790055025e08a809681df03bc197811c85830fbc412423d89da0fbc2118dbb02e60f7411e401f8a960ca400f8599058212d466042079da20be4224401f8652152c00f82db089a0c041818739023606bc20e821c803f0ca416d83ef003e16bc103401f85b6191c1948663096219ac24e812f1d0e116c00f8e631c8d12d616d853f0bce108a251c203051d0eb606583ac890b088c30e445387de137c2e4845b1bea36a472381c1082e024c06483b71091032e34980ca83c70f8c427413181320aaa065c5d709be0fbc09886330c62134470184230382032c1db41af87de078c70e8639035d0eb61f783ac87cf176c1318ea48653152c1f9844d07ce16640108663058233042ce812f1a0e0ca425844518e722b621f3c3e7089a02940fc86470cd61554661838d071e1aac258443789e23b9a1f3c3e707e70c9c3de43e785b60f9c2cc82c10af233021f3c44d014a07e4590855509320e341c784b109c6047c23c43cb8aa21554298838f11490f0e013871c825b2dcc451410d8bbe1af44e740dd87c6098c2e040a586020cb405280e50e85011e2e58047094e114c26e8e890d6e0f2c3b6810d0bda12d2052c3010f920c04052812d01ba076c24f894e83b7198c393412d86620cb4052871101ba02f409640dd8b3e1c4205ec867002102961808711014a02f40068f0309320cb436680dd1e0d02f6052871103b6197c29f80bc83b71c44198832d001a3c0c24c80a510ea037479440a58e220f9c0068f030e5e348c1a58d1908be13bc0ed83c301490f9e1f98711001a3c0c24c88691a9213bc74483e70add0ab615684a287f7190422a84f508a10fce388800d1e061264196833110d21cbc4ce8d49027e1214277874910e907161fd8e1d0e8e187426d843709fa0fcc0e2472581023bd2389c34f0d9d1c46180844c8b6f098c19c452d871a3ca2275c53117e6392a23dc5c501860b2c2db445785b214b20fbc54303ed111623d883680ab151422b403f807e0152156c4450ec108e629b84ea835f0ab411c81ae8deb1f2451143e781ea0f9a30ec0e10c3917ae16c869880a712640294047808e17ac02f42cd91662dcc453410f821e0c12008c64108a6198409f801080e301c44e040e581ca3884072880301ca1f9416683010e221c4c1c6899d0dea1cbc3a746f5827e1c9473842cd8dea0392154c38d0e59007625a801c81f30aa407c40e581ca0b3439e429f894e0a7a072c30101ca1c4c33343c387860d62072c3010e223d843a6871301ca3c0a3a7c7d10cd51d365b389e88ccf191c397866a81cb199c33182651a460d2c0728689065e271239ec7131e051cee19880ee8e5f267424e894e8e5b26745fa894e8e4b04fc40783c71af63d9a185c639002103de25b80f6859b126414f41b787de108c26f81e3059a10f4062830a808f0ed402383fa82c7058c0af81b7028502ee1f784230176245a154cecb045e0aa238dc4f308421862011c8a50046387c45447139ec20082388cf6105b51c361c783e30f951bd62e38f2c8357085c33440cf8356033a1edc0db07b51bc659d83008dcb17342ec46d59eba2272364c6c90b2a27d404089208d93)) (q (ReplayFast.packedGroup 6 0xe62008c0531082152c008801500820174195805711ca05c41324057908200e409f8e710696130c00285c50b3a233c4f48ecb1d6a151c4f94041908200443938735089e0056420801100a600e42a581010cc204fc684805d065622ac44a834f008217446e0826309122cec69182a51a520b8c00a4041908200e444a82f3069e1dcc2d88ec304ca171403383f105fe233c32681fa8023210401c842d00220cac4208727007204fc738834b0a96014c02e81cb06de0b542448577119d00460088841007210b439380530e6a010419588410e4e1cd4278864f0072015c13286871d06178431683fb119d015e2e581e280831dcc2d8832b09e2193c343868b057e1d543ac81cb06ce0d4c28c8699052a1804212877c80230cac2a5884100a6040402e8039008210b439380570ba222540e582f3069e0ce41b7826305aa1b2c1528011003608ba02bc32b00ad01062a5884100a6040402e859d0023004422f86c50081015e02b87fa80bb12246a2405790ca22540c088d280a7210402f80570e4e017401c80bd010a014c3308d090986348c1e98957059e2394132808f0eee1bd2047c1cd015610d4047405392be23941328053085e255a029c1190a663a0c029854e810b02f4420805f00ae00e40758d09010a09940b5c5331da23c1c0fc838d074e149a075c0391082017c15440bd908200e402f887b00ba015c2e887271036072c0b582611a460d2c05e8d2309860f2407542618e4e257c0f182651e0e3a0c1c684990d6e0e620f1c275173105ae42087270072017c40d81cb10f624ec1a78085017b0994768824f06dd021601c88410e4e017c139805700ba02144ab84530a4e16741f0408580722104393805f017a09ca02fc05710821c9c02f816b04ca0214227873502e313840b9834903c636a2042c84104ca14cc01c80850e6a342449183df083e3b441c686f503f20e9a042c03910820214393416b80be015c472805f1082015c02e8039020234240b586f5083e248a0b5c13f013613b46918d290bfa0b3c3e6847a8203210439380390e6a0216195819e80bf210402e80570ba21c9c01c842d00be02141328ed103f20bf458c8b550396059403d834517020aaa042c8410792387404284c301d727a4695801b035e0ed2042ce1d0696356439a405f90821c9c01c842d00ba015c2e8805f04ca3b440fc820105fa0be444a8b5502020ce202fc0391082017402b805f0ba20214197405f8e4e10b410082fd112a072c1a78add02d5011e22a856f197213bc0238d0f0e69015e420805d0072015c43d88e703fe0b5c0b8805f000a1544147853104c62b644bb405f83fe0b5c49d834f1da21b342e285510d9e0a3a02bc05d10821c9c02f80390ee6015c00285c51082154422787350986348c1a5857b0b3a3b2a02bc841007216c4075805704c9067e429889481d701742e28039108216c43b980eb010b154417d849280bf00e442085b10ee603ac178808501fe0e3402f417191ce206c76885510d9a14bc298897715b2179c13189fb063901764208039091e067c4be896904d201744ab8039108221ec201842f12ee257c09f80a5095e0454037815e80bb098401c88410f5a25f44b483b90c1e10dc21f81f9129205c415e805d0732358c26143b98f5a25f44b4860f087e20ac4a44269807221040cf87ad12d2123c40d8269127609844ab81cb108200e4217895f0f46348a130c841007209844be4269908200e40cf89691036072c3d6876684c3152c130419f908209a42478039033e0cac1dc449386560fc644a871306710ee645583df071a0e3c1dc889c84d3067c42087270072349c04282011246043421788cf09121cd20cfc8410e4e00e4693848f0a96067c130c7270d2a09a437a83f1108e1c042ed82d504ca06a42e582750d95067e1958841007222540868853119e219c39a4085865e248c19581030ff500d616c866d0c1e0a5401a80850d5e067c130448f908200e42a5821b089225f443d88e705b2119e0ff82e9185d11264208039015b152c10d877305d2033c61740678cbe2b640568066886f10dc2aa417192ae05c421bc38d0772149a18ec42312910c6e18d81491a250c6e18e831a885f126c741441f871e0f7a201c59b0c9a177c275417188d2189c2a7416b8b960bfc0fc87c70555025e0eb816b012e05c4496440183ae026c0e6892d099a06621f0cf2912ee0f7e2aa82fd09250f2e51983c18bde3a0a1deca4b14720e8e2418e82840b112c10287c0873325a43d0895686fb0e641c7837c87333a0c4f1437d886e27fa044cb2918362fec5ad808918190706723842303aa32e40ad81c100b50aa64b4827392be214c49d41338bf2275a078c137026503ae101832e81930e3467b40a5827e10a407582310ce5005600a845b019100e607880390a960294113c57d0985029607884430cc61c9c2a5803901e202944ce84a10b3d02966e48d091a0e198420180a481e309cc19882a90b3e0034113830103f215541c68ed101e233dc1cc40f18a9609cc01c82270c8e0aa41be83310b3e0c041c3800d01e20dc434b806b03da10741a185e5077903c60fc833101e2392c45240f18662224442e81f909321d5c0358df9077a17241f780f086fb191c39d800d0cd50aa613984a9044d09ce13980390552089c0068663129e192c25b822d073e0f8434e81510cd6) (ReplayFast.packedGroup 6 0x233a017c00b0faa048c4918727010200bc43d895f07322fd416b838d052a07e430d402f926e1cd2009c63f0cde0e846bc861301f6283431c86350c061c3c2c0401190821f6439380131246004437a802f087e1cd424d8b608023002c3ea83070cde248c3938067002200be217895e8027210401a80cf00161f541d286f70026332c37a802f0d31004e25b83a50ba60eac11684e90cde35c423c84728023209c0088a57143a28e4241820509e21bac2b687b68023004c48580111465004e41384f10312246c50b85ef03fa112c3e081030a2a004a033c8d5116e0624467406183120e8a02fc32d148d017626f83ef0dcd010614f84a7058d00e666685b50502091a01ac5b111cd00b629c8422802316540084013806a11a2008c2d9092d002e005854b0022004c18083551675004e0058013005a0c0c085811b00530f5401483da805b004c008800b005a152c1ff83870cbe190c181857d0d2e10544c68149027605140f7865f063200e43048360807333cc26585248027002c00880130162210401c800b002200b40098303023e042c10883d503f2190c07c854b1a8a0172009c02d0016345c00888410c8600e42a583870082046c08f86bb03de017c2a5801307ca152c1d984db097a1a4c2068ddf0a45017e0fc80610a96351402e84e50b9202ea02ec5550aa214c47aa40139a8a004a029c8d30daa22aa009c0cf05d20052008c00b0c86004c18183010422082c008850507aa3a7459d40118016004c180820b04220c0c029800b0606210401c8011023e01f402b40478a8a1c0a01bca1b146e10bc52440138016152c113800b00be00dc42086430072152c033865f005a07e41ff8387010a004c18184150afa1a5c08d8673036a33cc02b8147098a147c4864013908200e4023805d00262cbc12d806e810b341c0054067908200e4005805f0a9600b41c38d0700ce1a5c0f68057068616441a581b11ab2291203ec59103620f04522406f9182067c45b406780ae164400981b110a6291202fc00b0a96089c2a5802d070e07e442080390016345c01b8ed10022011c181869701fe07b46798ad902ca165a023c8410072019c023405d921e242c42988f2806f002c2a58037027e089c1ea830108ba10a459d4037806e210400580390606047c1de859b00af23043168e83116d00de0058d17001600dc18183010422082c008805382160f6a008c00b060207e418188410072047c07f8010802b17d400a40379082002c34a86430072152c067802d03f20e1c1ff80370cbe010407f8049023e15f47a881bd0632263476881c3082a014c1a484cf02ca13142cb854b1afa170c2ed860b0ab20efa029c34b1da234a42a885550c42011c13785590c2a183c345850d06f9011e09986ac80830c0c0054037805a07e401c88410aa214c44288a45119e246c39283cb02ae27c2016c301001500563518c868027274435c8e83139100462a886270a62285c2f7846a8017004442080390a96002c43d80131c4639bc4be840312ee005401b802d0a4e15540b5854f03f21b3431481e904c609d419c893a805b12f41fe81190dc2044403783d10ede064200ac87b1c461eb42a58e6f0436119c4734013802212f401c8841001621ec40d8013002a239c2e8829912ae00b412a85910eae24d44bb86f50bce3d74132402d908200e4005881b0022004c43d84bd002a239c2e8829912ae00b42938f0707c215e4366402d897a1d5a00ac1ff05ae1a643ab89488027210401c800b103621ec008854b1cde25f43d6840312ee14044af801307f6255c225860b0bb6177436685cb0a7e103c6ff842312760f8c37a8527069e0dbc20381830a1d004e01c8841001621ec4be87ad0a9639bc40d88e703fe1a644a486db0dde176c16486cc8017004442080390a96002c0eb84e7097a388c69380131a8a166c28087350c9e010458a803712461bd4225850f002a03fc17d81fb1eba00b40ae86b50276172c2f8840f07e101063278e231a4e166c3ac875503ae05ec285854b04361dcc2d882e9019e2fc41b480410dea1a2c251868909f213dc15c829500fa1b42020ce2305d21dcc0678d2703ae2fc41b48c27097a24b461581c70c0230c404b8d548027210401c80110016004c58a8923006e107c37a4037897a139c2004013908200e40088e230159002e0088037097a002c34985d1091a20f2005c013002212f401b8039108210b42a58d450a021cd402089230206112c236850f071a153437a800b05fe01ec049812707ae38a41e28165084d010642080130a960fec6a24013802212f401b8039108210b40208923083e1bd427285d7008e349c349801311b1011e081884100720f7c197838d0402338403d810d0316233c0e483690a0214ac39a84ef1a1d010601b801109c612f442082ad0e6a193c103826500820cbc40c85548083210401c801103f208040e288950f360d3c0b28046806f00e4420842d0022152c10d87730b6200dc34984bd0eae00ec37a80810d320b541b385d90c3201c45af86810816148a01bc039108216c43b9854b043610b40088d2705d2033c34c86f509ca12f461584491a8a166c300803712460a3c13180410a0222da020c1030c9e1a241a78369030a2d6444a4037837600da00ac20105fa22ac287889c802300e44208053002221ec2c889770912257c4b48e8307f6)))) (q (q (q (ReplayFast.packedGroup 6 0x196011868c80c3261468b893109c2244c4c7806509de01844d48ee70abe1fd424c845b02ca1a346e084d70bb6177413183e3194e26e438a89990e560e3c4d840659a2e24c427089cf0f3637044db816504c61eac26989a1106e18e46ac86890ea626a42ed89b903ae0a0c2de8dfd1e01018627784fb13421114489868a80bf13841f782c11b760f7431c809080b326e42ee826700c2263c02c805e80c326e413385dd0b5615c429a89b10cde26da02fc5711361016602c89a90bba099c729826707c6136c6f488370b561a1c31484ef062a0cfa02cc43f00be23c402c88230102101403082d9111d018614885a70c19017e3948e5d1261016602c8d171261016628585a5000a2614478826712263702028c5db0bc200b44dc404183fe223a01dc2031ba5003631f800c806b008c26f8035130a244c488868d106e13bc788403584a220dc72786888053008c421888e8047176c2ee85df137221cc4db401582962ee423e8bb48027030c05b82ec80230e541628342801b174c512400b83461fe2003c0070912002a003c00b0de2001a005c00d0cbe004429b80070c86002c3f2816908c90046003800d00161d6c32180410236047c02f84bd07ca014426d815111b1002e020800b001a197c003864305ca1aec1c28f230cbe14dc321823102fe03b2005c0070082042c08d800d0052001c020811f01fe003400582e9002200d400980771319004e2be8006802312fc006c0071a2e001c008804100c2085c0378007002a191c00680111cba018401d8d8d0082083c07f82e90026019433c85c70cd6126439d802300e201643bc835900d60c5c03bc1471219019602080150026191c00680ff0cd60194198806b80d60b841664065800e00440308041041e085c08586bb0c0611d40324015800e0044030821700820054037c10b0cd1005600380111cba018401d8d8d03f2210417480cf00de171c2fa86a3002a2dc403e86bf0d9218aa037c007002201840208217041e019e08586b080cb0ca41c5403b80220e842e98041000e0184107870b0d7500ce3268d5680470cc4323866b00d6043406080228023001c008803b002600cc058805e8067004c008800b008203fc01a83310016001c0088013008203fc01a803b00be00cc42682d700c207e434c837113d90186180800680bf002c02f8331145e28442178a4080bf22bc45c842f1145010618180068077001c008800b060603fc08f8035066235140058a4f021a294a01ac8af025a2322019c86106622452009cd07000d0046003865b06060c6c18040078016001c008878900c212f400981d70066175432f8eff1e5a14dc0a7823302b100ce008878900160184009800700be061c23a810901e1004e00884bd000e002c3c48061006a00cc00940358baa197c77f8f2d0a6e061c1d4814f02b204dc03b815e802700443c480070016018401a801300bd00d60088789000e002c03085d50c7e2652009c0110f12002c03083a500760104225838d000e004c0c38475026e3b7c39f4013800e00443c48041006a01941c6800b00c20e9401780670bbe0ea432985d50df6004c106847500b204dc5c583168027004c2c440678076112c3248ccb08da040c47b893a80cb00443c4800b00c2001c1d0805e80c31f8c3ea405f8baa08ac2b14013819a0aaa008c0130912004c00880070067061c4f440138022004c3e28123006600ec02080070baa1acc09b82390db20e345fa4041929e276a009c0070022061c00380110baa18fc009865f0a6e2104187866f1dfe1c9c01786f509120564019813712121cfc0e4851a80772674491401393d22104009803b00671c9c077803313b500ee4208013006a167c393806113b5004e00880070baa004c1d2839d01ed00d603289ea805f017c3ec40138c720ec41bd401180161f8c420800b0fa9001e0058007002200bc3f14011800e0034333800b19761f8a003c0110886004c037863f00221e2471181d7006a276c067803b0cbe03cc0fc8d25141a0a5403d81d709ce001c382819d0332132c20a403b8f12388c32787d908121a2c58f8066802700440098501002201bc01d803d8d2602f201dc0130cbe00440378789199600d4067803d00761bd407981f90d3100f60088789006a033c1748ccb039200ec37a80a301021a640c582fd10f609545b7403b80220bac0374013802201bc31f803b0cc212ac09f82c706162aac037863f002200ec09f8661061601042558789019e1f640098085182e057401e8909025100ee008806f0f12025c3498035011e00ea04bc01100de1e2404b80ad017b173431f883c815b00d401dc0cf05d2209c66582eb0dea020425e852b007613bc71d8b56812f01bc0088789011e173437289e11a01023e06787d905d6021601a81c919961bd4040869903160bf443d897704aa043203ec92110ae1a644fa406f8022002c3c487d480cf0d2c1a78e4d13a90046008884100161f8c258802f895e0b1c07240119082002c00887d5095e0b1c01787e50e9900be420801100161f5400986f5095e0b1c39380cf0fb210fc30684891ec21a8a009c3a10cde174c31f8661027e12bc18582c70ac10046420800b0e4e00d43ea80110246248c00986f5005e332c033887b12be0e645fa82d7071a186c3a581f904ca0014597893a80cf173439a849b17ca1b7c32987b30656) (ReplayFast.packedGroup 6 0x287c00281470bee070c0a2806905a6116c342800b127e014c16d88d3119e178404b405382fa11ea005c35d001a0c0c0858815000a051c0a281c300d20c040248a1f1a2e116c34285f705a60b2c02181f90016320c043872b02fa3a9419b81a10cfe19143328d450cd5002e00285f705a60034181814501220d740068303021620540028147028a070c03483010092287c22d86850bee0b4c165808b010e05f4752833703420db4050848b01110016006835d1a2e341c40a830100860c0c07f81f90116015c1ca834905a6059404d800500160f5402382db015a02bc0478087097e0e2402980d2815b320c61e8bb7010e0c3425f888e8017001404d835d001a015c1a48165072a0b4c68b83031a0e2054180804301fe012419a8223011634c410e81df03de02b400580d3003e033c4478c3d061a2eda005c387097e021c75281670cfe0f340058c3d18d21c7c636400b86da061400540af86da028a056cc5118c2320c04780e71709001604d835d001a015c1ca82d31a2e0c0c2dc810b1a0e20541808043009207e43958213010a0b6c69884190cca12fc0028087012d028e0c287f081370d740068057072a0b4c40a83010086186202bc00d06ba0c0c0858d171a0e0c040248815044610e422c81ed038e15fc09e809b19b60b9c29580d3003e015a04dc81506ba0034180822308720c0c02481ed0afe04f40e3810b1a0e028c04d82db03a6015a051c81506ba0034180822308b20c0c0858043097e36e404b80870137082439c4087810e3642047cc51061a2f52021c197002100360168cdb001a00b4111834b011612fc6dc8043011e273c04ac87506422222021c043065602542ef802d064a0dfc495409595361cc2047ca9b10f1010e02182c51ead010e6288245190500163958675000a37b2006c02d06ba022c04782cb05a60b1428480a3015a0034021801902c63a3412086790d8a025404d80050e56086c14389510691025604a82a6808702b4051808f058a0b2c061802d06ba010c05b821f0baa02bc61186c509ca316a057c08f058a010c1ae82cb0146030c05680b7043e175405782a6816f0a8c6d780af83c21c1a021c35d011e0b2c162808b0a12028c056800d05a6205410c809b050e0274050819503ae0f647a28004801b00b4021800d0432124404d400d801a087c1518daf088100362ea82a7032611043628691001902b604780c3005a0d7c3e940438092010c15180ac8147009400d808b011e0b1428482d30596030c01680af064202dc3e98e8d0cf21a3c2948a9b0146222a05bc025011e02dc01640af804a022c04782c50a120b4c16580c3005a02bc05bc0b702c63374061869112e2063436240b7804a006c16282d30596030c1ae8e8d048219e4362852912e200144a882a6815f009400d87d31d1a19e4347852910f21b34051c5dd012f320c048c36d1835023e1b185f703720582045c08b011e0dfc11d408f81220c04048808b012e023c0f880a312fe026c1b98cdc8147023c0518960815b0a1c04d40a383e20d0a04dc8590642216a048c08b06fe3d8a045c08f03e21c8c045834312c2026c3a281eb1ec634b400482d10aca318c5a28c9b01aa02441088dfd0afe0b6c46980270aea178c31b838119122d1c6454091811e07c4391808b0686258404d8d2d18c63d8c3a280b918aa02441448b75008a02843378d9e812306b4432408f81221c8c0478d2d0601026e18087228123025c047c08f0121025e7b282c30cae36d43618cff05d219e40c740918122025c12a824f1901025e0048c2d04b630da048cb3f04b62d2a047c25904a6097c6408d2d186d022e6978300810f177c2ee88ca810b0eec0944081847a001203ec5830b0e10ec3e1407782de0a2c28b810e80c301844674075800e088a038c26d054d01be0bb83f480c3001c353405f800e034a02ec8c7117222bc1cd86eb031223142ed88c3081e224c1ab8007110d014604380748077353c01d8a4d0ee6239a01dc8c9149a245201cc00706b900d610a86068067001c226402d800e1c8a014c86f0642220a011c023137600a41598035136100a601980291352008c4dd803b07de1c5c4db8035136200b46e2803900a20094037805c806b00cc478802313760fbc38b8035136d00ce01189bb005226a41f78717136e06bc22989130066268201dc17b004626ec03088f107de008c4dd8717136e18bc4d880358a620104064855280530fbc01189bb0e2e26dc2e4869301961d8c1d68f2b11e20e34498862f007626c2011c5ff10d600a4411802300be00d2011c86b00e223c44d88041004626a467b838d00de154c72386211cc901c62ff886b0052208c1f781cc805326ec4d8802913520fbc0bd802300de32e47238cf709de0e340388b3d04c60d944db853f034e070432e807704ea09e40bb80af11e21e443218041133204d449882211da501de65c8165130a386c218893080e3376429f8b1f136d01be22d86eb134100a61f7806f0e2e00a44dd406f82f60eb4038863900de391a038c4df0b9206dc05d406f82f60eb44dd80231d0e20dc732402980de022c01489b080df23c416e85c90a7e19bc4d88041051e098c2de85db0db6166c447406b8efe0f9c14740658c5216dc2bd40619046026c2e784ed07de105a01ac91300c201942778035135213c44d0845b11fe391c1f185a91371)) (q (ReplayFast.packedGroup 6 0xe4c2e7800100121a3c349801b003a116c33b80231c0605dc015803104f2004a018c4df00121a4c2e780010d1e006c00e845b0cee008c7018177046a37d404084f3122e173c4c38f388047116c28383ef099a20d43308706803b02040ad8021013a3ce41f484cd105d006e00080090d26020426f868f0cee173c3d78023003633e41a48175004200740f581f306860b3c1b181f70626133c79c89171ae60a32010c04d00960c14016401b8046137c3d780090cee00c4010845b1bea134401b801b003a18dc3c3401b803608d427986190986004201bc0230002202c13e402389be173c1f7801300e60f7413c808d076d008601880090d1e008c349838d0076008402f830103f23aa401b403b80120e34347830103f2155402f403180120096347802c8047137c3d780090d1e111c01640178c7e201a004c0010012173c26f82430dc6086a004c0090566002400b817700d9005e26f85cf0012001c121835b005a0a8413f83448013137c2e780090026005c12180ab099a0d2200cc6710059005e00485cf000239fc26f89328027173c1f7856b083a16fc037817504d60eda004c00907de137c2e78013099a1a0c32180aa8027173c000800907de246413b81f5004a33e41f583e909be004c00b83710c4623bc27f82371b32016c07181d101c21b4c47083cf0b0e2da432b836302860b6c01d823f017e223a00bc00100120fbc26f85cf07d6004c264891903ea33e41f489a50fba1e7a009c7b1029900262e7833d0b9e002479c400d8c7a190c01640098c66209400084df0b9e245c070842a8003002400084df0046024c1ee800d002610841a1840b0c31004e00084df0b9e031c011809907ba001c1b189650c0d00260008023013200240bb85cf04e2259401540099c06375406d4001801a173c26f84cd07d2002400080170d050006000869b068a0d2421c80930025005e1f4800d002e1a6c210401780120fac00684cd09be1be42e7801719e600ac108802c802f0aac1b9809904e200aa004c3ef001a13241f583e9099a137c2e780250032181434d83490872108404982ab11c210ac33b869312e2005c0f38a510cc2050407485570a9200244c640178d261a6c00c80250c0a19dc4b8890514a219842ab80a50a91003600684df0ad213542688461004602643038d1f002e0b8c0038394802f137c26a84d108c218cc01180990b9e1ebc34186f9002e00b2011c5cf1e71003626f87af035e173c05583e907d6093400681750842005c1088130802f181c015834104160dca009c5cf054e0aac47082710c6d003626f81af01560fac3d7834904e204e4015400b800e24c400589b11cba223c00683010606085c107810b0d42001c4988d170602085c107857f104607e4478859305ae02e434c809d0832263a006c0071cba23c4447898506060c0468b811b021607e4107801300b20032009c82311e209ec4c785eb001b0b9c4dd400b800e24c4321888f0f2a00344788013130a0c0468383d5027207e44cc8047137214cc7ae8551131e16442cd806113760f0c1b889a1001626a2009c0071a2e208c19a8913002e26ec2cd82df0046263c2eb8d071332004c00289a9071a0adc272860b1b5a106c4dc85db01320fb40d4857e8047001c16f859b0c1e10fc30589a90bba013c4dc89990b9600c200bc0070ba2008c4c780170063001c19a8913071e001412a85531eba01944dc4023866a001c4898d171046004c05889a88027001c0e5802313720dbc12d85a2801b001c44780131376100c377859b00c226e429f803110460494006899880631bbc4dc859b05b2010422b806b131d004e003888f0026164412d80610062345c4114031800e01041428699051e263c131829515b201ec4dc82671d5226141c6830119e2238426384128027001c4478013002f341c4cc4013800e010400989a9002e392c03040178d26001c0958df11371004e00380410f2a002c7688551134226e4298859d00c1003616c80410efe155414785db071e098c752898e8017193c278844b09361d043e08b610d0e1a2c0d280d9084a0afc00b8486800b15542a781f91dc1000e08b80050116000c0298961188a002c5a28151028e00346048503177e1fc40e5810b110a00c40bc8013016228aa018cbe91ad21b1c33e8c5480170014045800300a62584622800b18c6015c494400b8006014c4b082d50526018c002808b0006014c4b08c4505ee302401880690016198c00781611be635a2034cb7500260ba43b582851ad2020a005c0530006258400282f701163114604803116ea200435286f30016140c199400b92c200145ba8df31ad2002c041893f050a28ac08240318dfe12ec61a828502da00c202bc0d5056205146f38bbf0eca2fa2006c0050019014e002808b00a6054402b8c450496326202bc08b06d22fec1258c1880a7022c029824b04922d2a029cb3704be313a005c005001e244c6b44003800a0d0c1808303068a012407a8003095a0a5c32a866905d1000e18180050116002c6318c3d06120aec029892906a605440a28b3f176e000c06b8c7880a7001404583030a1200360a88928801700141a28165060603fc045800b048a24a41b6814516ba140c051400b800a022c1b38c44800b022c40a835d001a0c0402180050a7a096c1258c3c800b00341ae83030216205418080430092) (ReplayFast.packedGroup 6 0xb202dc04f090a00d2027c035003609d411485b90f7500d670e801b800e004c00e805f003e14cc032865100d5005e04080018002006c0168001002e01a405c8061000a02d43058c331a8a025c3608f60802f00b401a83af002d00d6016808f0002017c01a801f0036008c3778721078e025c0278696804702640118842806b197429f845b00fd006e0028040800300b40428001011a1142000c085005a000429c83010902001400d4001806a00b4031800100c2029c02f85310122016a053c06100be14c42c887f700ae0264055809d017609741c7855303f20c1407f818b0a2611ba01ac0850b8a00d202dc05700b6029a042c02d0602007c0168069011a017c299808f0cba07e41ff8553071a116c0428ed4811b023c3f28537011a0eea048c3750aa202c40ff809c81173aa400f40819a2e00b2035c005012d00362ef8060801305cc00481d70012139c0cc8349053601aa004c00902e6022c27081730d2a02041a2800d09c205cc73f8271053a06640cd8b51037202442b484d71b56118423180be8123007c1f188dd00c2197c048881307ee1f3c05fc11519d50036270817304ea00341a380110d29022e00883448013022c0048694816b177c02040b381361bbc059403d807a017a04fc09f111226d42cd89aa813f027c2ca8591135d027e020858d110d020e0e4852a80f3137c1f784d480eb1b7400e40718ba200d2036c64f00c901a600f86e900c101966c482ef0ea5006670e8011805a01a400c80090ba2001c0088064803309d400c84ad00d70c040164039800a0272012c0050155006613a801f003201b4035805f0682098c01c830105360664012857080db006413a801f04c601b4038805f0c32098c68a40719b7e39e405a828d013d01b603880bf003d006613a801f0032017c299826300f2007a01cc1b900da00e2035c25700d500e601c80830372174403a81dd01be0a9c1a0800716a102fe02f80bd8a6601e603c85aa80eb06cc03a851081071a4c041851d0a4221da049c00500ad007e00280928037007c00d4013803e004a005c01f0015018600f80608177007c35f40b9803e033a05bc01f122502ce00f8a388163007c47d40af803e1fea056c01f106102ae00f88c0814f007c48340a5803e2612051c01f11e1028600f8894813b007c44e409b803e22da04cc01f10c9025e00f888e8127007c4694067803e20fa02cc01f1045015e00f88aa8067007c41c4023803e24842ee891e803f001c16d801f0cc6017c29c80670e960e342e3886b00ae03940fc8093004600cc19380588127019c04b809280cf0c0c331801f00be001c16d80e5041e085c2e380668067001c16d801f0cc6017c07285c70066085c1914097803e198c00e805e8127001c43f406989c205cc73f8e4d0dfa03f4136806909fa076447a8358801b00340834091801a23e2047c00d11bd02360068938811700342f44089801a1a12042c00d0e1d020e0068f2e81030034341407f801a18ea03dc00512c101de2c8822480d7239400c403d871e0c44287403b8a8e09e40ea4035801a2652018c2b5068900962ed8616803b3974016401b911e0d442e680611cba219476288d30a723d843a5861303f206ac1c6889d004607943fd40198032006c01d869b0e3610f4150802c803700f400c85d502b61a6c01283f8803300642ea855d00361acc0b7834900620a6c33d81090335006e00c8cdf0c26175400d80ab030e00d400388150166007418f8362806b337c1cb85d5006a157200cc6390156006433d84d0803318d400c4043800a22c201fc22303cd00be1ae881500850016192832b000a0cc40054005800a00bc683800706be130472a8cdb134e265c217899e800b00bc003803f000a12fc4c584030b2a177c4c486db1cba23a2002c005098201ea002c007097e01dc002810d1355001600385ff097e01dc0178d070806264c00286350cb2266c21789a310861a441b5837711da26cc0ff806a800b17fc25f8007080600bc683899300ee130467f86790cf600141c6884308220ddc1f789b280f70e8439b86351a2500fe003802f007e341c25f807700f604344d5838f000901ee003810d132501de2cd8595135500fe017803f09820c0466e8d13042e19e431a83031a2e156c0858397010900be1958007006624c425f84c11256336c49785df06be395449286eb005d01ce33d8cdc80e3084c6bc406b85b201aa037c2910ffa16b2034c4e10c8605cc73f812100ee09c406d8069104a01fc419406d800e1eea00fc033000e345c00f40699baa00aa032c815055d018e0aa84a50972047c016405b8a62164448e4047887e2262020c007111a010446a8047117e0d7c4b788b480b3001c0534057800e0fca029c007025d003e003800e809f150c3b7404d800e1cca025c36901a1011e72a88d50083001c660403b8a6e18fc2ea8187003614ea01bc351134500c614b861e805f076c4b484bf005e259c4b180071e62249a017c1db0dba25a2011c9fb01ba1f2a010c021000e221419088708043001c192832b124d00761718070802700bc17b801311a9006e51e855c80270c9400540098012004c67b40098002004c004801b039d0006009800100121a4c04084df000e1a7c0e783ef11c2027405c839080270e7c009401b80121a4c33b800101560fa42668023105d004e004868f0042))) (q (q (ReplayFast.packedGroup 5 0x12fc02085fb117600762ef8bac8033007400080050022003c0e48019061a007c24c815d022e1b7425f8041004622ec2ef804b092a312a00fc01f0001008e6ac80a88033001400c401d801e001400880190002007400fc4c10a05007668b80051a0e0044007801b0b1e000400780051a0e006c186801108e21b144828b2708fe1b7425f80410bf6010c2ef8c4a8037220c442849b110100664428d591105005e39c84750e95004e00083cd070610cc03984d08023001c03d800109820004180830300920d2c1a181ed068a03d400884750c061da466e401180020d2c1818301068607b4682873919b607e40f88345001e12e474b801100a200144458ed100b90046000834b068a12e474b837f06060c041a181ed1a0a336c0f8800f013e140c002804100ba163402180370936341c452400f9caa0002006c8631e62216a005c303028e051474b803080130dfc000c02d1a0e0024009804d012602040078081001200b4005801b0002003400280990136193c6ac868b015613bc041883a801b002400d80b906960d0c131800501322084147400b8022001c002800b016e02847028f31001a0d342ed80610072098c29f872b1bfa170c02f870d0131004600c8017003e17746198011069e16a4344868d07c618942778aa502ca00e426f84d4802f002400b8019003a00e200bc01b002e007c02f80230a6601b4059401d8cde01a200cc01f0bba006400e8c3300210076004801f0036005c00e8753000e20da00ec01f0012177400d8c3306960d0c05c826319f201a46c4806f0a5e028c32f807c8033007c2ee834f000a1d4c2d4868d0c4a193c1f184ef154a059426c845b013500363288019001a1a2200cc6510d12176c2ee834d003e098c2f94009805a001402b8009013a0c0418181f901fe042c0d5803c80130014004809905ee002c1a886510d1613bc00c80a1002e0dc4029862d1d0602aa00cc2f51aa63b0c0b28079003d0026002805705ee002c1a886510012174403a83d50142017c00c868b067613bc0b284df08c2134a00cc3d5004e04e4328809d071e1a241a685db04c614a404581f9127a1622000c01b0001004600380a48013007400d801900e200d4016802500220d140b2834304c6017c00f8009163203fc18284ad01790026008834502ee017c015845b001202bc008801f00be04e4004808900c2348c03b8058805700240198011068a05dc1a1827100ce04e401583010ba20a6c2b380ad09be0fac20b4035805a047c26e8455003a017c00c8477060a0e340fc808a8033006400dc007009e00d440a8009003609d42e5805b0e8e0abc022803b00aa00ac72d80f50606) (ReplayFast.packedGroup 3 0x5f408e800d05ba00543078047115900763f7858d004622ea00bc001003212fc0078d0706ba0c0c08580050602030c0df85b919e6098c00b8593010e397402e85710037001445988bd085e229a00cc0010982006c00c8303028e04140628378803712fc00040198002006425f8112803300040088019003e000400e81c9003200146838011001e126400d815d022e1b7425f8041004622ec2ef804b092a2f1200ec01d0605007e2608bbe803b007c00c8011173e0014683800f022e054c23886c50006241400d8bc1000213c436e84bf008217ec00e8042803f000400c8011173e001400788850606045c23886c50dba)) (q (ReplayFast.packedGroup 2 0x625c80008023336c000400f8cea0002006c005000e00a2001c00700020d7c001800b89820002001c001000a006466d8041001e0d74181800300160c04024802f03f200fc11188150022341c25f8d0b021636e400b81dd0026003400a83bb072e273200ac8af1146126c45c400d800a0074768801b066e) (ReplayFast.packedGroup 0 0x2c004800f000e00440008003000a0034009802103120102009c0050129))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27730 : (runProg 6 (evenMask 217) (s27730,get4 s27730 0) p27730).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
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
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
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
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h46 h54 h58 h63 h64 h69 h76 h84 h89 h94 h96 h100 h104 h109 h116 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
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
  have u142 := (R Z3456 u213 213)
  have u148 := (R Z3509 u208 208)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s27730 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4931,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z879,Z5768,Z879,Z879⟩,⟨Z1937,(R Z7439 u104 104),Z1937,Z1937⟩,Z2884⟩,⟨⟨Z267,(R Z5092 u84 84),Z267,Z267⟩,⟨(R Z1074 u69 69),Z6042,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z2198,(R Z7728 u116 116),Z2198,Z2198⟩,(R u126 Z3207 126)⟩,⟨⟨Z458,Z5271,Z458,Z458⟩,⟨(R (R (R Z1336 u89 89) u92 92) u94 94),Z6586,(R (R (R Z1336 u89 89) u92 92) u94 94),(R (R (R Z1336 u89 89) u92 92) u94 94)⟩,Z2432,Z3651⟩,⟨⟨Z657,Z5424,Z657,Z657⟩,⟨(R u65 Z1698 65),Z7026,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R Z2660 u116 116),Z4291⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4962,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z915,Z5797,Z915,Z915⟩,⟨(R u7 Z1984 7),(R Z7499 u116 116),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u57 Z2939 57)⟩,⟨⟨(R Z296 u69 69),(R Z5150 u84 84),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1118,Z6118,Z1118,Z1118⟩,⟨Z2254,(R Z7821 u116 116),Z2254,Z2254⟩,Z3352⟩,⟨⟨Z483,Z5310,Z483,Z483⟩,⟨(R u32 (R u28 Z1395 28) 32),Z6761,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,Z2493,Z3899⟩,⟨⟨(R u7 Z707 7),Z5479,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u100 Z1750 100),(R Z7200 u116 116),(R u100 Z1750 100),(R u100 Z1750 100)⟩,(R Z2689 u36 36),Z4543⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5036,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z973,Z5841,Z973,Z973⟩,⟨(R Z2051 u36 36),Z7587,(R Z2051 u36 36),(R Z2051 u36 36)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u71 Z329 71),(R Z5176 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1158 71),Z6238,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u100 (R u76 Z2288 76) 100),Z3422⟩,⟨⟨Z535,Z5366,Z535,Z535⟩,⟨Z1487,(R Z6837 u116 116),Z1487,Z1487⟩,(R u121 Z2547 121),Z4107⟩,⟨⟨(R u71 Z746 71),Z5548,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u100 Z1794 100),Z7262,(R u100 Z1794 100),(R u100 Z1794 100)⟩,(R Z2770 u125 125),Z4650⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5067 u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z993 u148 148),Z5966,(R Z993 u148 148),(R Z993 u148 148)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z7684,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,(R u121 Z3060 121)⟩,⟨⟨(R u71 Z363 71),Z5202,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1205,Z6354,Z1205,Z1205⟩,(R u126 (R u109 Z2384 109) 126),Z3498⟩,⟨⟨(R (R u76 Z597 76) u92 92),Z5397,(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨(R (R Z1603 u96 96) u127 127),Z6953,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,Z2611,Z4211⟩,⟨⟨(R u1 Z814 1),Z5721,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R u100 Z1870 100) u104 104) u116 116),Z7332,(R (R (R u100 Z1870 100) u104 104) u116 116),(R (R (R u100 Z1870 100) u104 104) u116 116)⟩,(R u63 Z2836 63),Z4702⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4937,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z887,Z5772,Z887,Z887⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z7457,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,(R (R (R Z2899 u54 54) u64 64) u184 184)⟩,⟨⟨Z284,(R Z5097 u84 84),Z284,Z284⟩,⟨Z1079,Z6066,Z1079,Z1079⟩,⟨(R Z2213 u171 171),Z7772,(R Z2213 u171 171),(R Z2213 u171 171)⟩,(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u76 Z467 76),Z5281,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u28 Z1346 28),(R Z6634 u104 104),(R u28 Z1346 28),(R u28 Z1346 28)⟩,(R Z2452 u127 127),Z3690⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5458,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u65 Z1704 65),Z7079,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R Z2664 u116 116),Z4303⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4975,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z940,Z5802,Z940,Z940⟩,⟨(R u7 Z1992 7),Z7516,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u7 Z304 7),(R Z5154 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1127 u94 94),Z6138,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2274,(R Z7828 u116 116),Z2274,Z2274⟩,Z3359⟩,⟨⟨Z491,Z5321,Z491,Z491⟩,⟨(R u28 Z1403 28),Z6789,(R u28 Z1403 28),(R u28 Z1403 28)⟩,(R Z2504 u104 104),Z3959⟩,⟨⟨(R u7 Z716 7),Z5492,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1754 100),Z7223,(R u100 Z1754 100),(R u100 Z1754 100)⟩,(R (R (R Z2740 u54 54) u61 61) u181 181),Z4567⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5043,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u28 Z978 28),Z5848,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z2083,(R Z7603 u116 116),Z2083,Z2083⟩,(R u57 Z3020 57)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z5181 u84 84),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u71 Z1167 71),Z6278,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u109 Z2332 109),Z3428⟩,⟨⟨(R u76 Z576 76),Z5371,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R (R (R Z1498 u89 89) u94 94) u125 125),Z6878,(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R (R Z1498 u89 89) u94 94) u125 125)⟩,Z2556,(R Z4126 u84 84)⟩,⟨⟨Z758,Z5557,Z758,Z758⟩,⟨Z1805,(R Z7278 u104 104),Z1805,Z1805⟩,(R u126 Z2806 126),Z4659⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z5074 u84 84),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1044,Z5982,Z1044,Z1044⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z7708,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,(R u28 Z3091 28)⟩,⟨⟨(R Z386 u104 104),Z5211,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R (R Z1230 u84 84) u96 96),Z6378,(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,(R u126 Z2391 126),Z3521⟩,⟨⟨(R Z621 u45 45),Z5401,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R u32 (R u28 Z1612 28) 32),Z6978,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,Z2620,Z4233⟩,⟨⟨(R u1 Z823 1),Z5738,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u109 Z1899 109),Z7366,(R u109 Z1899 109),(R u109 Z1899 109)⟩,Z2854,Z4714⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4945,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z907,Z5777,Z907,Z907⟩,⟨(R Z1971 u104 104),(R Z7474 u104 104),(R Z1971 u104 104),(R Z1971 u104 104)⟩,Z2908⟩,⟨⟨Z288,(R Z5105 u84 84),Z288,Z288⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z6082 u104 104),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z2238,Z7783,Z2238,Z2238⟩,(R u126 Z3302 126)⟩,⟨⟨Z473,Z5298,Z473,Z473⟩,⟨Z1384,(R (R Z6682 u104 104) u116 116),Z1384,Z1384⟩,Z2463,Z3793⟩,⟨⟨Z683,Z5467,Z683,Z683⟩,⟨(R Z1735 u36 36),(R Z7143 u116 116),(R Z1735 u36 36),(R Z1735 u36 36)⟩,Z2670,Z4342⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5010,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z958,Z5808,Z958,Z958⟩,⟨(R u7 Z1997 7),Z7521,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 Z2951 121)⟩,⟨⟨(R u7 Z315 7),(R Z5160 u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1135 7),Z6154,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u100 Z2279 100),(R Z7842 u116 116),(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3378⟩,⟨⟨(R Z517 u12 12),Z5325,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u32 (R u28 Z1412 28) 32),(R Z6804 u116 116),(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,(R u57 Z2509 57),Z4067⟩,⟨⟨(R u7 Z723 7),Z5497,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1758,(R Z7236 u116 116),Z1758,Z1758⟩,Z2749,Z4578⟩⟩,⟨⟨⟨Z88,Z5049,Z88,Z88⟩,⟨Z982,Z5858,Z982,Z982⟩,⟨(R u57 Z2099 57),Z7629,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨(R u7 Z338 7),(R Z5187 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1174 71),Z6318,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R (R u109 Z2342 109) u125 125),Z3469⟩,⟨⟨(R u76 Z583 76),Z5377,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u63 (R u32 Z1560 32) 63),Z6888,(R u63 (R u32 Z1560 32) 63),(R u63 (R u32 Z1560 32) 63)⟩,(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z4167 u84 84)⟩,⟨⟨Z788,Z5570,Z788,Z788⟩,⟨(R u100 Z1848 100),Z7287,(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R u126 Z2813 126),Z4679⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),(R Z5081 u84 84),(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨Z1054,(R Z6010 u104 104),Z1054,Z1054⟩,⟨Z2183,(R Z7716 u116 116),Z2183,Z2183⟩,(R (R Z3119 u92 92) u116 116)⟩,⟨⟨(R u1 Z398 1),Z5220,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1239 57),(R Z6394 u116 116),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u63 Z2407 63),Z3547⟩,⟨⟨(R u109 Z632 109),Z5406,(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1659,Z6991,Z1659,Z1659⟩,(R Z2635 u179 179),Z4254⟩,⟨⟨(R u65 Z849 65),Z5745,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u109 Z1908 109),Z7400,(R u109 Z1908 109),(R u109 Z1908 109)⟩,Z2863,(R Z4906 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4949,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z911 u84 84),Z5783,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1975,(R Z7484 u116 116),Z1975,Z1975⟩,(R (R Z2927 u104 104) u116 116)⟩,⟨⟨Z292,(R Z5139 u84 84),Z292,Z292⟩,⟨Z1105,Z6098,Z1105,Z1105⟩,⟨Z2242,(R Z7792 u116 116),Z2242,Z2242⟩,Z3319⟩,⟨⟨(R u76 Z479 76),Z5304,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R (R Z1389 u89 89) u92 92),(R Z6702 u116 116),(R (R Z1389 u89 89) u92 92),(R (R Z1389 u89 89) u92 92)⟩,(R (R (R Z2478 u46 46) u64 64) u176 176),Z3823⟩,⟨⟨(R Z702 u94 94),Z5471,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1743,Z7171,Z1743,Z1743⟩,Z2677,Z4403⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5019,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z967 u84 84),Z5814,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2021 71),Z7579,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z321 71),(R Z5172 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1145 7),Z6178,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u76 Z2284 76),(R Z7849 u116 116),(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3388⟩,⟨⟨(R u76 Z523 76),Z5337,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z6816 u116 116),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,(R u121 Z2538 121),Z4098⟩,⟨⟨(R u71 Z739 71),Z5504,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1788 u36 36),Z7245,(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2764,Z4598⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5057 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u28 Z987 28),Z5869,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u121 Z2119 121),(R Z7673 u104 104),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u121 Z3047 121)⟩,⟨⟨(R u7 Z343 7),Z5197,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1195,Z6338,Z1195,Z1195⟩,(R (R u109 Z2347 109) u125 125),Z3489⟩,⟨⟨(R (R u76 Z593 76) u92 92),Z5383,(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨Z1590,Z6940,Z1590,Z1590⟩,Z2605,(R Z4183 u84 84)⟩,⟨⟨Z799,Z5584,Z799,Z799⟩,⟨(R (R u100 Z1866 100) u104 104),Z7298,(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,Z2821,Z4694⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5085 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1067,Z6026,Z1067,Z1067⟩,⟨Z2188,(R Z7723 u104 104),Z2188,Z2188⟩,(R u126 Z3201 126)⟩,⟨⟨(R u65 Z424 65),Z5264,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u28 Z1290 28),Z6478,(R u28 Z1290 28),(R u28 Z1290 28)⟩,(R u63 Z2420 63),Z3642⟩,⟨⟨(R Z646 u69 69),Z5412,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u65 Z1689 65),(R Z7020 u116 116),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2656,Z4278⟩,⟨⟨Z864,Z5756,Z864,Z864⟩,⟨Z1924,Z7417,Z1924,Z1924⟩,(R Z2875 u127 127),(R Z4918 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4932,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z882,Z5769,Z882,Z882⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z7440,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,Z2885⟩,⟨⟨Z268,(R Z5093 u84 84),Z268,Z268⟩,⟨(R Z1075 u69 69),Z6046,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨Z2207,Z7729,Z2207,Z2207⟩,(R u126 (R (R Z3210 u94 94) u125 125) 126)⟩,⟨⟨Z459,Z5272,Z459,Z459⟩,⟨(R (R (R Z1337 u89 89) u92 92) u94 94),Z6606,(R (R (R Z1337 u89 89) u92 92) u94 94),(R (R (R Z1337 u89 89) u92 92) u94 94)⟩,Z2434,Z3663⟩,⟨⟨Z663,Z5425,Z663,Z663⟩,⟨(R u65 Z1700 65),Z7031,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R Z2661 u116 116),Z4298⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4964,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z916 u84 84),Z5798,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R u7 Z1986 7),Z7506,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u57 Z2940 57)⟩,⟨⟨(R Z297 u69 69),(R Z5151 u84 84),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R Z1123 u94 94),Z6122,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2269,(R (R Z7825 u104 104) u116 116),Z2269,Z2269⟩,Z3353⟩,⟨⟨Z484,Z5316,Z484,Z484⟩,⟨(R u28 Z1398 28),Z6767,(R u28 Z1398 28),(R u28 Z1398 28)⟩,(R Z2501 u104 104),Z3911⟩,⟨⟨(R u7 Z710 7),Z5489,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u100 Z1751 100),Z7201,(R u100 Z1751 100),(R u100 Z1751 100)⟩,(R Z2691 u36 36),Z4554⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5038,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z974,Z5844,Z974,Z974⟩,⟨(R Z2052 u36 36),Z7599,(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u71 Z330 71),(R Z5178 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1161 71),Z6246,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u109 Z2326 109),Z3424⟩,⟨⟨Z545,Z5367,Z545,Z545⟩,⟨(R (R (R Z1495 u89 89) u94 94) u125 125),Z6838,(R (R (R Z1495 u89 89) u94 94) u125 125),(R (R (R Z1495 u89 89) u94 94) u125 125)⟩,(R u121 Z2548 121),Z4110⟩,⟨⟨(R u71 Z748 71),Z5549,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u100 Z1796 100),(R Z7263 u116 116),(R u100 Z1796 100),(R u100 Z1796 100)⟩,(R Z2771 u125 125),Z4651⟩⟩,⟨⟨⟨Z141,(R Z5068 u84 84),Z141,Z141⟩,⟨Z1023,Z5970,Z1023,Z1023⟩,⟨(R u121 (R u109 Z2128 109) 121),Z7701,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,Z3071⟩,⟨⟨(R u71 Z365 71),Z5203,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1212,Z6366,Z1212,Z1212⟩,(R u126 Z2386 126),Z3501⟩,⟨⟨(R (R u76 Z598 76) u92 92),Z5398,(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨(R (R Z1604 u96 96) u127 127),Z6955,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,(R Z2612 u116 116),Z4215⟩,⟨⟨(R u1 Z817 1),Z5723,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1871,Z7336,Z1871,Z1871⟩,(R u63 Z2839 63),Z4703⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4941,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z895,Z5774,Z895,Z895⟩,⟨Z1956,(R Z7459 u116 116),Z1956,Z1956⟩,(R (R (R Z2900 u54 54) u64 64) u184 184)⟩,⟨⟨Z285,(R Z5098 u84 84),Z285,Z285⟩,⟨Z1082,Z6070,Z1082,Z1082⟩,⟨Z2235,Z7778,Z2235,Z2235⟩,(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u76 Z469 76),Z5283,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u28 Z1347 28),(R Z6654 u104 104),(R u28 Z1347 28),(R u28 Z1347 28)⟩,Z2454,Z3691⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5459,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1706,Z7112,Z1706,Z1706⟩,Z2665,Z4306⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z5006,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z941,Z5803,Z941,Z941⟩,⟨(R u7 Z1993 7),(R Z7517 u104 104),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u7 Z308 7),(R Z5155 u84 84),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1128 u94 94),Z6142,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u76 Z2275 76),(R Z7832 u116 116),(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3372⟩,⟨⟨Z493,Z5322,Z493,Z493⟩,⟨(R u32 (R u28 Z1405 28) 32),(R Z6791 u116 116),(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,(R Z2505 u104 104),Z4058⟩,⟨⟨(R u7 Z719 7),Z5494,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1755,(R Z7225 u116 116),Z1755,Z1755⟩,(R (R (R Z2741 u54 54) u61 61) u181 181),Z4571⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5044,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u28 Z979 28),Z5850,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R u57 Z2086 57),Z7604,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z3021 57)⟩,⟨⟨Z334,(R Z5183 u84 84),Z334,Z334⟩,⟨(R u71 Z1169 71),(R Z6286 u116 116),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u109 Z2334 109),Z3430⟩,⟨⟨(R u76 Z577 76),Z5373,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1553,(R Z6879 u116 116),Z1553,Z1553⟩,Z2560,(R Z4150 u84 84)⟩,⟨⟨(R u32 Z774 32),Z5566,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨Z1808,(R Z7281 u116 116),Z1808,Z1808⟩,(R u126 Z2807 126),Z4662⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),(R Z5077 u84 84),(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z1046,Z5994,Z1046,Z1046⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z7713 u104 104),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,(R (R (R Z3092 u58 58) u64 64) u188 188)⟩,⟨⟨Z387,Z5216,Z387,Z387⟩,⟨(R Z1232 u96 96),(R Z6382 u104 104),(R Z1232 u96 96),(R Z1232 u96 96)⟩,(R u126 Z2393 126),Z3524⟩,⟨⟨Z628,Z5403,Z628,Z628⟩,⟨(R u32 Z1614 32),Z6986,(R u32 Z1614 32),(R u32 Z1614 32)⟩,Z2623,Z4235⟩,⟨⟨(R u65 Z840 65),Z5739,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u109 Z1902 109),(R Z7381 u116 116),(R u109 Z1902 109),(R u109 Z1902 109)⟩,Z2855,Z4722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4946,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z908,Z5779,Z908,Z908⟩,⟨(R Z1972 u104 104),(R (R Z7481 u104 104) u116 116),(R Z1972 u104 104),(R Z1972 u104 104)⟩,Z2913⟩,⟨⟨Z289,(R Z5109 u84 84),Z289,Z289⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z6086,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z2239,(R Z7785 u116 116),Z2239,Z2239⟩,(R u126 Z3304 126)⟩,⟨⟨Z476,Z5299,Z476,Z476⟩,⟨Z1385,(R Z6686 u104 104),Z1385,Z1385⟩,Z2472,Z3795⟩,⟨⟨Z689,Z5468,Z689,Z689⟩,⟨(R u100 Z1739 100),(R Z7156 u116 116),(R u100 Z1739 100),(R u100 Z1739 100)⟩,Z2671,Z4362⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5015,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z961,Z5809,Z961,Z961⟩,⟨(R u71 Z2016 71),Z7533,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u121 Z2952 121)⟩,⟨⟨(R u7 Z317 7),(R Z5161 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1139 7),Z6158,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u76 Z2281 76),(R (R Z7844 u104 104) u116 116),(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3382⟩,⟨⟨Z519,Z5333,Z519,Z519⟩,⟨(R u28 (R Z1418 u12 12) 28),Z6806,(R u28 (R Z1418 u12 12) 28),(R u28 (R Z1418 u12 12) 28)⟩,(R u57 Z2512 57),Z4082⟩,⟨⟨(R u7 Z725 7),Z5499,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1763,Z7239,Z1763,Z1763⟩,Z2757,Z4581⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5051,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u28 Z984 28),Z5860,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u121 Z2112 121),Z7639,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u7 Z339 7),(R Z5188 u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1175 71),Z6322,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R (R u109 Z2344 109) u125 125),Z3471⟩,⟨⟨(R u76 Z585 76),Z5378,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u63 (R u32 Z1563 32) 63),Z6920,(R u63 (R u32 Z1563 32) 63),(R u63 (R u32 Z1563 32) 63)⟩,(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z4171 u84 84)⟩,⟨⟨(R u76 Z791 76),Z5575,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u100 Z1853 100),(R Z7288 u116 116),(R u100 Z1853 100),(R u100 Z1853 100)⟩,(R u126 Z2815 126),Z4682⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5082 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1056,Z6014,Z1056,Z1056⟩,⟨Z2185,Z7717,Z2185,Z2185⟩,(R (R Z3121 u92 92) u116 116)⟩,⟨⟨(R u65 Z415 65),Z5233,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1242 57),Z6398,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2408,Z3585⟩,⟨⟨(R u109 Z635 109),Z5408,(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R u1 Z1663 1),Z7003,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2651,Z4269⟩,⟨⟨(R u65 Z853 65),Z5748,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u109 Z1911 109),Z7405,(R u109 Z1911 109),(R u109 Z1911 109)⟩,Z2864,(R Z4912 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4950,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z912 u84 84),Z5784,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R Z1976 u104 104),Z7485,(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R Z2928 u104 104)⟩,⟨⟨Z293,(R Z5143 u84 84),Z293,Z293⟩,⟨Z1108,Z6102,Z1108,Z1108⟩,⟨Z2243,Z7793,Z2243,Z2243⟩,Z3325⟩,⟨⟨(R u76 Z480 76),Z5305,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R (R Z1390 u89 89) u92 92),(R Z6710 u116 116),(R (R Z1390 u89 89) u92 92),(R (R Z1390 u89 89) u92 92)⟩,(R (R (R Z2480 u46 46) u64 64) u176 176),Z3854⟩,⟨⟨(R Z703 u94 94),Z5476,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1744,Z7173,Z1744,Z1744⟩,Z2679,Z4531⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5023,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z968 u84 84),Z5838,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u71 Z2022 71),Z7582,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R (R u121 (R Z2964 u89 89) 121) u125 125)⟩,⟨⟨(R u71 Z322 71),(R Z5173 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1146 7),Z6186,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u100 Z2285 100),(R Z7851 u116 116),(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3390⟩,⟨⟨(R u76 Z525 76),Z5338,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z6823,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,(R u121 Z2541 121),Z4099⟩,⟨⟨(R u71 Z740 71),Z5506,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1790 u36 36),(R Z7246 u116 116),(R Z1790 u36 36),(R Z1790 u36 36)⟩,(R Z2766 u125 125),Z4606⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5058 u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u28 Z988 28),Z5954,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u121 (R u109 Z2121 109) 121),Z7675,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u7 Z344 7),Z5198,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u32 Z1196 32),(R Z6342 u116 116),(R u32 Z1196 32),(R u32 Z1196 32)⟩,(R u126 (R u109 Z2377 109) 126),Z3491⟩,⟨⟨(R u76 Z594 76),Z5384,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1591,Z6942,Z1591,Z1591⟩,(R Z2607 u116 116),Z4189⟩,⟨⟨(R u76 Z802 76),Z5712,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R (R (R u100 Z1867 100) u104 104) u116 116),Z7308,(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116)⟩,Z2825,Z4695⟩⟩,⟨⟨⟨Z247,(R Z5086 u84 84),Z247,Z247⟩,⟨(R Z1070 u69 69),Z6030,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z2189,(R Z7724 u104 104),Z2189,Z2189⟩,(R u126 Z3202 126)⟩,⟨⟨(R u65 Z431 65),Z5266,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u28 Z1291 28),(R Z6514 u104 104),(R u28 Z1291 28),(R u28 Z1291 28)⟩,(R u109 Z2428 109),Z3645⟩,⟨⟨Z652,Z5413,Z652,Z652⟩,⟨(R u65 Z1692 65),(R Z7022 u104 104),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2657,Z4286⟩,⟨⟨Z873,Z5757,Z873,Z873⟩,⟨Z1925,Z7419,Z1925,Z1925⟩,(R Z2876 u127 127),(R Z4919 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4933,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z884,Z5770,Z884,Z884⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),(R Z7442 u116 116),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,Z2888⟩,⟨⟨Z269,(R Z5095 u84 84),Z269,Z269⟩,⟨Z1076,Z6050,Z1076,Z1076⟩,⟨(R Z2210 u171 171),(R Z7730 u116 116),(R Z2210 u171 171),(R Z2210 u171 171)⟩,(R u63 Z3231 63)⟩,⟨⟨(R Z461 u12 12),Z5273,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z6610 u104 104),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,(R u109 Z2438 109),Z3670⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5429,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R u65 Z1701 65),Z7033,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R Z2662 u116 116),Z4299⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4972,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z926,Z5799,Z926,Z926⟩,⟨(R u7 Z1987 7),Z7508,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u57 Z2941 57)⟩,⟨⟨(R Z298 u69 69),(R Z5152 u84 84),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z1124 u94 94),Z6126,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u100 Z2270 100),(R Z7826 u104 104),(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3355⟩,⟨⟨Z485,Z5318,Z485,Z485⟩,⟨(R u32 (R u28 Z1399 28) 32),Z6779,(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,(R Z2502 u104 104),Z3935⟩,⟨⟨(R u7 Z713 7),Z5490,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u100 Z1752 100),Z7202,(R u100 Z1752 100),(R u100 Z1752 100)⟩,Z2719,Z4562⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5040,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u28 Z975 28),Z5845,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R Z2053 u36 36),Z7601,(R Z2053 u36 36),(R Z2053 u36 36)⟩,Z3018⟩,⟨⟨(R u71 Z331 71),(R Z5179 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1163 71),Z6262,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u109 Z2328 109),Z3425⟩,⟨⟨(R u76 Z573 76),Z5368,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R (R (R Z1496 u89 89) u94 94) u125 125),Z6852,(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R (R Z1496 u89 89) u94 94) u125 125)⟩,(R u121 Z2550 121),Z4114⟩,⟨⟨(R u71 Z749 71),Z5555,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u100 Z1797 100),Z7264,(R u100 Z1797 100),(R u100 Z1797 100)⟩,(R u126 Z2800 126),Z4655⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z5071 u84 84),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1027,Z5974,Z1027,Z1027⟩,⟨Z2145,(R Z7703 u116 116),Z2145,Z2145⟩,(R u28 Z3080 28)⟩,⟨⟨(R u71 Z366 71),Z5204,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1224,Z6370,Z1224,Z1224⟩,(R u126 Z2388 126),Z3503⟩,⟨⟨Z599,Z5399,Z599,Z599⟩,⟨(R Z1605 u127 127),Z6965,(R Z1605 u127 127),(R Z1605 u127 127)⟩,Z2613,Z4227⟩,⟨⟨(R u1 Z819 1),Z5734,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1894,Z7337,Z1894,Z1894⟩,(R u63 Z2840 63),Z4710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4942,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z897,Z5775,Z897,Z897⟩,⟨Z1957,Z7470,Z1957,Z1957⟩,(R (R (R Z2902 u54 54) u64 64) u184 184)⟩,⟨⟨Z286,(R Z5099 u84 84),Z286,Z286⟩,⟨Z1088,Z6074,Z1088,Z1088⟩,⟨Z2236,(R Z7780 u116 116),Z2236,Z2236⟩,(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u76 Z470 76),Z5294,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u28 Z1349 28),(R Z6674 u104 104),(R u28 Z1349 28),(R u28 Z1349 28)⟩,Z2459,Z3696⟩,⟨⟨Z679,Z5460,Z679,Z679⟩,⟨Z1712,(R Z7116 u116 116),Z1712,Z1712⟩,Z2667,Z4330⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5007,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z943,Z5804,Z943,Z943⟩,⟨(R u7 Z1995 7),Z7518,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,⟨⟨(R u7 Z309 7),(R Z5158 u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1129,Z6146,Z1129,Z1129⟩,⟨(R u100 Z2276 100),(R (R Z7835 u104 104) u116 116),(R u100 Z2276 100),(R u100 Z2276 100)⟩,Z3373⟩,⟨⟨(R Z514 u12 12),Z5323,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u32 (R u28 Z1407 28) 32),Z6793,(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,(R Z2506 u104 104),Z4059⟩,⟨⟨(R u7 Z720 7),Z5495,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1756,Z7226,Z1756,Z1756⟩,(R (R (R Z2743 u54 54) u61 61) u181 181),Z4574⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5045,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z980,Z5854,Z980,Z980⟩,⟨(R u57 Z2091 57),Z7627,(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨(R u7 Z335 7),(R Z5184 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1171 71),Z6294,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u109 Z2336 109),Z3441⟩,⟨⟨(R u76 Z579 76),Z5375,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u32 Z1554 32),Z6880,(R u32 Z1554 32),(R u32 Z1554 32)⟩,Z2576,(R Z4154 u84 84)⟩,⟨⟨(R Z780 u12 12),Z5568,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1817,(R (R Z7285 u104 104) u116 116),Z1817,Z1817⟩,(R u126 Z2809 126),Z4666⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),(R Z5078 u84 84),(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨Z1051,Z5998,Z1051,Z1051⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z7714,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3103⟩,⟨⟨(R u1 Z389 1),Z5217,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1233 u84 84) u96 96),Z6386,(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,(R u126 Z2394 126),Z3525⟩,⟨⟨(R u109 Z629 109),Z5404,(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R u32 (R u28 Z1623 28) 32),Z6988,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,Z2625,Z4239⟩,⟨⟨(R u65 Z843 65),Z5741,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1903,(R Z7383 u104 104),Z1903,Z1903⟩,Z2857,(R Z4904 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4947,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z909,Z5780,Z909,Z909⟩,⟨(R Z1973 u104 104),(R Z7482 u104 104),(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R (R Z2925 u104 104) u116 116)⟩,⟨⟨Z290,(R Z5113 u84 84),Z290,Z290⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z6090,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z2240,(R (R Z7789 u104 104) u116 116),Z2240,Z2240⟩,(R (R Z3315 u96 96) u127 127)⟩,⟨⟨(R u76 Z477 76),Z5301,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1387,Z6690,Z1387,Z1387⟩,(R (R (R Z2475 u46 46) u64 64) u176 176),Z3799⟩,⟨⟨Z693,Z5469,Z693,Z693⟩,⟨(R u100 Z1740 100),(R (R Z7165 u104 104) u116 116),(R u100 Z1740 100),(R u100 Z1740 100)⟩,Z2673,Z4363⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5016,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z964 u84 84),Z5811,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u71 Z2018 71),Z7535,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z319 71),(R Z5162 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1141 7),Z6166,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u100 Z2282 100),(R Z7845 u104 104),(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3385⟩,⟨⟨(R u76 Z520 76),Z5334,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1447,Z6807,Z1447,Z1447⟩,(R u57 Z2518 57),Z4086⟩,⟨⟨(R u71 Z733 71),Z5500,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1765,Z7241,Z1765,Z1765⟩,Z2758,Z4582⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5052,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u28 Z985 28),Z5864,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R u121 (R u109 Z2115 109) 121),Z7656,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u7 Z340 7),(R Z5190 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1182,(R Z6330 u104 104),Z1182,Z1182⟩,(R (R u109 Z2345 109) u125 125),Z3472⟩,⟨⟨(R u76 Z587 76),Z5379,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1564,Z6926,Z1564,Z1564⟩,(R (R (R Z2586 u54 54) u58 58) u178 178),(R Z4181 u84 84)⟩,⟨⟨(R u76 Z795 76),Z5579,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u100 Z1859 100),Z7289,(R u100 Z1859 100),(R u100 Z1859 100)⟩,(R u126 Z2816 126),Z4683⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5083 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1058,Z6018,Z1058,Z1058⟩,⟨Z2186,Z7719,Z2186,Z2186⟩,(R (R Z3123 u92 92) u116 116)⟩,⟨⟨(R u65 Z418 65),Z5261,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1248 57),(R Z6430 u104 104),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u63 Z2411 63),Z3613⟩,⟨⟨(R u109 Z641 109),Z5409,(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R u1 Z1666 1),Z7005,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2652,Z4271⟩,⟨⟨(R u65 Z856 65),Z5750,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u109 Z1914 109),Z7412,(R u109 Z1914 109),(R u109 Z1914 109)⟩,(R Z2872 u127 127),(R Z4915 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4956,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z913 u84 84),Z5786,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1977,(R Z7488 u116 116),Z1977,Z1977⟩,(R (R Z2929 u104 104) u116 116)⟩,⟨⟨(R Z294 u69 69),(R Z5146 u84 84),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1112,Z6110,Z1112,Z1112⟩,⟨Z2245,(R Z7796 u116 116),Z2245,Z2245⟩,Z3326⟩,⟨⟨(R u76 Z481 76),Z5307,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R (R Z1391 u89 89) u92 92),Z6718,(R (R Z1391 u89 89) u92 92),(R (R Z1391 u89 89) u92 92)⟩,Z2484,Z3866⟩,⟨⟨(R Z704 u94 94),Z5477,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1746,Z7179,Z1746,Z1746⟩,Z2681,Z4535⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5025,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z971,Z5839,Z971,Z971⟩,⟨(R u71 Z2023 71),Z7584,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u71 Z327 71),(R Z5174 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1148 7),(R Z6214 u104 104),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u100 (R u76 Z2286 76) 100),(R Z7852 u116 116),(R u100 (R u76 Z2286 76) 100),(R u100 (R u76 Z2286 76) 100)⟩,Z3413⟩,⟨⟨(R u76 Z526 76),Z5363,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z6833,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,(R u121 Z2542 121),Z4103⟩,⟨⟨(R u71 Z742 71),Z5544,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u100 Z1792 100),Z7247,(R u100 Z1792 100),(R u100 Z1792 100)⟩,(R Z2767 u125 125),Z4610⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5063 u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z989,Z5958,Z989,Z989⟩,⟨(R u121 Z2123 121),(R Z7676 u116 116),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z3058 121)⟩,⟨⟨(R u71 Z361 71),Z5199,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u32 Z1197 32),Z6346,(R u32 Z1197 32),(R u32 Z1197 32)⟩,(R u126 (R u109 Z2380 109) 126),Z3493⟩,⟨⟨(R (R u76 Z595 76) u92 92),Z5386,(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨(R (R Z1601 u96 96) u127 127),Z6947,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,(R Z2608 u116 116),Z4190⟩,⟨⟨(R Z808 u96 96),Z5713,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R (R u100 Z1868 100) u116 116),Z7314,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,(R u63 Z2827 63),Z4698⟩⟩,⟨⟨⟨Z263,(R Z5088 u84 84),Z263,Z263⟩,⟨(R Z1072 u69 69),Z6034,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z2194,(R (R Z7725 u104 104) u116 116),Z2194,Z2194⟩,(R u126 Z3204 126)⟩,⟨⟨(R Z436 u89 89),Z5268,(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R u28 Z1302 28),Z6518,(R u28 Z1302 28),(R u28 Z1302 28)⟩,(R u109 Z2429 109),Z3647⟩,⟨⟨Z653,Z5415,Z653,Z653⟩,⟨(R u65 Z1694 65),Z7024,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2658,Z4287⟩,⟨⟨Z875,Z5758,Z875,Z875⟩,⟨Z1928,(R Z7421 u116 116),Z1928,Z1928⟩,(R Z2877 u127 127),Z4921⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4935,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z885,Z5771,Z885,Z885⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z7443,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,Z2897⟩,⟨⟨Z270,(R Z5096 u84 84),Z270,Z270⟩,⟨Z1077,Z6054,Z1077,Z1077⟩,⟨(R Z2212 u171 171),(R Z7732 u116 116),(R Z2212 u171 171),(R Z2212 u171 171)⟩,(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R Z464 u12 12),Z5275,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1341,Z6618,Z1341,Z1341⟩,(R u109 Z2440 109),Z3689⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z5454,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R u65 Z1703 65),(R Z7077 u104 104),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R Z2663 u116 116),Z4302⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4973,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z938,Z5800,Z938,Z938⟩,⟨(R u7 Z1990 7),Z7513,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u7 Z302 7),(R Z5153 u84 84),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1126 u94 94),Z6134,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u76 Z2272 76),Z7827,(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3357⟩,⟨⟨Z486,Z5320,Z486,Z486⟩,⟨(R u32 (R u28 Z1401 28) 32),Z6780,(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,Z2503,Z3951⟩,⟨⟨(R u7 Z714 7),Z5491,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u100 Z1753 100),Z7206,(R u100 Z1753 100),(R u100 Z1753 100)⟩,Z2735,Z4566⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5042,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z976,Z5847,Z976,Z976⟩,⟨(R Z2055 u36 36),Z7602,(R Z2055 u36 36),(R Z2055 u36 36)⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨(R u71 Z332 71),(R Z5180 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1165 71),(R Z6274 u104 104),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u109 Z2330 109),Z3427⟩,⟨⟨(R u76 Z574 76),Z5369,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R Z1497 u94 94) u125 125),Z6866,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R u121 Z2551 121),(R Z4123 u84 84)⟩,⟨⟨(R u71 Z751 71),Z5556,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u100 Z1799 100),(R Z7276 u116 116),(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R u126 Z2803 126),Z4658⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R Z5073 u84 84),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1032,Z5978,Z1032,Z1032⟩,⟨Z2151,Z7704,Z2151,Z2151⟩,(R u28 Z3081 28)⟩,⟨⟨(R u71 Z368 71),Z5206,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1229 u84 84) u96 96),Z6374,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,(R u126 Z2390 126),Z3505⟩,⟨⟨Z620,Z5400,Z620,Z620⟩,⟨(R u32 (R u28 Z1611 28) 32),Z6976,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,Z2619,Z4231⟩,⟨⟨(R u1 Z821 1),Z5736,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R Z1897 u45 45),(R Z7341 u116 116),(R Z1897 u45 45),(R Z1897 u45 45)⟩,Z2852,Z4711⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4943,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z899,Z5776,Z899,Z899⟩,⟨Z1960,(R Z7472 u116 116),Z1960,Z1960⟩,(R (R (R Z2904 u54 54) u64 64) u184 184)⟩,⟨⟨Z287,(R Z5100 u84 84),Z287,Z287⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z6078,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z2237,(R Z7782 u104 104),Z2237,Z2237⟩,(R u126 Z3301 126)⟩,⟨⟨Z472,Z5296,Z472,Z472⟩,⟨Z1358,(R Z6678 u104 104),Z1358,Z1358⟩,Z2461,Z3756⟩,⟨⟨Z680,Z5462,Z680,Z680⟩,⟨Z1729,(R Z7126 u116 116),Z1729,Z1729⟩,Z2668,Z4334⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5008,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z954,Z5805,Z954,Z954⟩,⟨(R u7 Z1996 7),(R Z7520 u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u121 Z2949 121)⟩,⟨⟨(R u7 Z310 7),(R Z5159 u84 84),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u7 Z1132 7),(R Z6150 u104 104),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u100 (R u76 Z2277 76) 100),Z7839,(R u100 (R u76 Z2277 76) 100),(R u100 (R u76 Z2277 76) 100)⟩,Z3375⟩,⟨⟨(R Z515 u12 12),Z5324,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u28 Z1409 28),Z6800,(R u28 Z1409 28),(R u28 Z1409 28)⟩,Z2507,Z4062⟩,⟨⟨(R u7 Z722 7),Z5496,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1757,(R Z7233 u104 104),Z1757,Z1757⟩,(R (R (R Z2744 u54 54) u61 61) u181 181),Z4575⟩⟩,⟨⟨⟨Z87,Z5047,Z87,Z87⟩,⟨(R u28 Z981 28),Z5855,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u57 Z2093 57),(R Z7628 u116 116),(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨(R u7 Z336 7),(R Z5185 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1172 71),Z6302,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u109 Z2339 109),Z3443⟩,⟨⟨(R u76 Z581 76),Z5376,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u63 (R u32 Z1557 32) 63),Z6886,(R u63 (R u32 Z1557 32) 63),(R u63 (R u32 Z1557 32) 63)⟩,(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z4162 u84 84)⟩,⟨⟨(R u76 Z785 76),Z5569,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u100 Z1846 100),(R Z7286 u104 104),(R u100 Z1846 100),(R u100 Z1846 100)⟩,(R u126 Z2812 126),Z4675⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),(R Z5079 u84 84),(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨Z1053,Z6002,Z1053,Z1053⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z7715,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,(R Z3118 u116 116)⟩,⟨⟨(R u1 Z392 1),Z5218,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1234 u84 84) u96 96),Z6390,(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,Z2401,Z3545⟩,⟨⟨Z631,Z5405,Z631,Z631⟩,⟨(R (R (R u32 (R Z1630 u30 30) 32) u64 64) u160 160),(R Z6990 u116 116),(R (R (R u32 (R Z1630 u30 30) 32) u64 64) u160 160),(R (R (R u32 (R Z1630 u30 30) 32) u64 64) u160 160)⟩,Z2632,Z4243⟩,⟨⟨(R u65 Z847 65),Z5743,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u109 Z1905 109),Z7392,(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2858,(R Z4905 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4948,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z910,Z5781,Z910,Z910⟩,⟨(R Z1974 u104 104),Z7483,(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R Z2926 u116 116)⟩,⟨⟨Z291,(R Z5138 u84 84),Z291,Z291⟩,⟨Z1103,(R Z6094 u116 116),Z1103,Z1103⟩,⟨Z2241,(R Z7790 u104 104),Z2241,Z2241⟩,Z3318⟩,⟨⟨(R u76 Z478 76),Z5303,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R (R Z1388 u89 89) u92 92),(R Z6694 u116 116),(R (R Z1388 u89 89) u92 92),(R (R Z1388 u89 89) u92 92)⟩,(R (R (R Z2477 u46 46) u64 64) u176 176),Z3800⟩,⟨⟨(R Z701 u94 94),Z5470,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u100 Z1741 100),(R Z7168 u116 116),(R u100 Z1741 100),(R u100 Z1741 100)⟩,Z2675,Z4383⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5017,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z966 u84 84),Z5812,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2019 71),(R Z7562 u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u71 Z320 71),(R Z5163 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1143 7),Z6174,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u100 (R u76 Z2283 76) 100),(R (R Z7848 u104 104) u116 116),(R u100 (R u76 Z2283 76) 100),(R u100 (R u76 Z2283 76) 100)⟩,Z3386⟩,⟨⟨(R u76 Z522 76),Z5336,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1461,Z6814,Z1461,Z1461⟩,(R u121 Z2535 121),Z4094⟩,⟨⟨(R u71 Z736 71),Z5501,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1787 u36 36),Z7244,(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z2761,Z4594⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5054,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z986,Z5866,Z986,Z986⟩,⟨(R u121 Z2117 121),(R Z7671 u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u7 Z341 7),Z5193,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u32 Z1193 32),Z6334,(R u32 Z1193 32),(R u32 Z1193 32)⟩,(R (R u109 Z2346 109) u125 125),Z3488⟩,⟨⟨(R u76 Z590 76),Z5380,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u63 Z1566 63),Z6935,(R u63 Z1566 63),(R u63 Z1566 63)⟩,Z2596,(R Z4182 u84 84)⟩,⟨⟨(R u76 Z797 76),Z5582,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R (R (R u100 Z1865 100) u104 104) u116 116),(R Z7292 u116 116),(R (R (R u100 Z1865 100) u104 104) u116 116),(R (R (R u100 Z1865 100) u104 104) u116 116)⟩,(R u126 Z2818 126),Z4686⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5084 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1060,(R Z6022 u116 116),Z1060,Z1060⟩,⟨Z2187,(R Z7721 u116 116),Z2187,Z2187⟩,(R u126 Z3200 126)⟩,⟨⟨(R u65 Z422 65),Z5263,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1288,(R Z6474 u104 104),Z1288,Z1288⟩,(R u63 Z2418 63),Z3633⟩,⟨⟨(R u109 Z644 109),Z5410,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u1 Z1672 1),Z7016,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2655,Z4275⟩,⟨⟨(R Z859 u89 89),Z5755,(R Z859 u89 89),(R Z859 u89 89)⟩,⟨(R Z1920 u69 69),Z7414,(R Z1920 u69 69),(R Z1920 u69 69)⟩,(R Z2873 u127 127),(R Z4916 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4960,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z914 u84 84),Z5796,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u7 Z1981 7),Z7492,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R Z2930 u104 104) u116 116)⟩,⟨⟨(R Z295 u69 69),(R Z5148 u84 84),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1114,Z6114,Z1114,Z1114⟩,⟨Z2248,Z7814,Z2248,Z2248⟩,Z3351⟩,⟨⟨(R u76 Z482 76),Z5308,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R Z1393 u89 89),Z6725,(R Z1393 u89 89),(R Z1393 u89 89)⟩,Z2487,Z3868⟩,⟨⟨Z705,Z5478,Z705,Z705⟩,⟨(R u100 Z1749 100),Z7193,(R u100 Z1749 100),(R u100 Z1749 100)⟩,Z2684,Z4539⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5027,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u28 Z972 28),Z5840,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z2044,(R Z7586 u116 116),Z2044,Z2044⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u71 Z328 71),(R Z5175 u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1149 7),Z6234,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u76 Z2287 76),Z3417⟩,⟨⟨(R u76 Z529 76),Z5364,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z6835,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,(R u121 Z2544 121),Z4106⟩,⟨⟨(R u71 Z745 71),Z5547,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u100 Z1793 100),Z7261,(R u100 Z1793 100),(R u100 Z1793 100)⟩,(R Z2769 u125 125),Z4614⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5064 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u28 Z990 28),Z5962,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u121 Z2125 121),(R Z7683 u116 116),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u71 Z362 71),Z5201,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u32 Z1200 32),Z6350,(R u32 Z1200 32),(R u32 Z1200 32)⟩,(R u126 (R u109 Z2382 109) 126),Z3495⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z5388,(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R (R Z1602 u96 96) u127 127),Z6950,(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,(R Z2610 u116 116),Z4191⟩,⟨⟨Z811,Z5715,Z811,Z811⟩,⟨(R (R (R u100 Z1869 100) u104 104) u116 116),Z7326,(R (R (R u100 Z1869 100) u104 104) u116 116),(R (R (R u100 Z1869 100) u104 104) u116 116)⟩,(R u63 Z2830 63),Z4699⟩⟩,⟨⟨⟨Z265,(R Z5091 u84 84),Z265,Z265⟩,⟨(R Z1073 u69 69),Z6038,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨Z2196,(R Z7726 u104 104),Z2196,Z2196⟩,(R u126 Z3205 126)⟩,⟨⟨Z440,Z5270,Z440,Z440⟩,⟨(R (R (R Z1313 u30 30) u58 58) u154 154),(R Z6582 u104 104),(R (R (R Z1313 u30 30) u58 58) u154 154),(R (R (R Z1313 u30 30) u58 58) u154 154)⟩,(R u109 Z2431 109),Z3649⟩,⟨⟨Z654,Z5421,Z654,Z654⟩,⟨(R u65 Z1695 65),(R Z7025 u116 116),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2659,Z4290⟩,⟨⟨Z877,Z5759,Z877,Z877⟩,⟨Z1931,Z7428,Z1931,Z1931⟩,Z2878,Z4926⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27730 ok27730)
