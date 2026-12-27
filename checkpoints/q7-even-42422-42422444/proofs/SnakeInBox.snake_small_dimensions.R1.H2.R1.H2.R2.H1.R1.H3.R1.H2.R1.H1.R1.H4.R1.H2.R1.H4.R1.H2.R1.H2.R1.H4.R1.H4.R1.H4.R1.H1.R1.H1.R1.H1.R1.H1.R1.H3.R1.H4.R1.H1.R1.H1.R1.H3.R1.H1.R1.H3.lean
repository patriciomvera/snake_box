import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s42256 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3318163) (lf 972885284000301124) (lf 57349)) (node (lf 125355869642914) (lf 100059450884136) (lf 125355869642914) (lf 125355869642914)) (node (lf 15638012101) (lf 136347495612474) (lf 15638012101) (lf 15638012101)) (node (lf 109412288176133265261412394) (lf 1130522263792844822) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 1400971) (lf 125351036780555) (lf 1400971) (lf 1400971)) (node (lf 97318390292621) (lf 981879282806980652) (lf 97318390292621) (lf 97318390292621)) (node (lf 48933972254741) (lf 9150566955237920948296) (lf 48933972254741) (lf 48933972254741)) (node (lf 958549) (lf 1103500666968145956) (lf 958549) (lf 958549))) (node (node (lf 14295408787) (lf 15704342539) (lf 14295408787) (lf 14295408787)) (node (lf 34638307581975) (lf 100059450884148) (lf 34638307581975) (lf 34638307581975)) (node (lf 1126020317460381850) (lf 9150612004428334268512) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3195149) (lf 1130525565012131902) (lf 3195149) (lf 3195149))) (node (node (lf 10478164980977407000588) (lf 1116978477548388380) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 106115557171377) (lf 981884780365168694) (lf 106115557171377) (lf 106115557171377)) (node (lf 107598678058756990325784612) (lf 1130494775330652172) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3260721) (lf 6051225691885624573972) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1597573) (lf 3309929) (lf 1597573) (lf 1597573)) (node (lf 127005875364007) (lf 954868679756480552) (lf 127005875364007) (lf 127005875364007)) (node (lf 99740291233317385788735498) (lf 15704342586) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13503516619794991923246) (lf 134702523695130) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 253963) (lf 3892740107) (lf 253963) (lf 253963)) (node (lf 7449485359) (lf 864785690750566444) (lf 7449485359) (lf 7449485359)) (node (lf 52232775720983) (lf 1053958868151484500) (lf 52232775720983) (lf 52232775720983)) (node (lf 2039929) (lf 1130514568285077542) (lf 2039929) (lf 2039929))) (node (node (lf 100615985488019) (lf 1116978477548240924) (lf 100615985488019) (lf 100615985488019)) (node (lf 135802505322663) (lf 900825483422728244) (lf 135802505322663) (lf 135802505322663)) (node (lf 12913153249393488019486) (lf 138001460928574) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3162391) (lf 1130534362850115672) (lf 3162391) (lf 3162391))) (node (node (lf 6375596059) (lf 8043735265026314502172) (lf 6375596059) (lf 6375596059)) (node (lf 1859779) (lf 9150485880549023481910) (lf 1859779) (lf 1859779)) (node (lf 13208400238713586335782) (lf 1103464382010146836) (lf 13208400238713586335782) (lf 13208400238713586335782)) (node (lf 3473723) (lf 1044936278686892054) (lf 3473723) (lf 3473723)))) (node (node (node (lf 2483200005) (lf 3539315) (lf 2483200005) (lf 2483200005)) (node (lf 10920940892388331929636) (lf 1026937269984591912) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 909391) (lf 1053947873035206720) (lf 909391) (lf 909391)) (node (lf 15973810352) (lf 137999849668640) (lf 15973810352) (lf 15973810352))) (node (node (lf 1695919) (lf 116553870163979) (lf 1695919) (lf 1695919)) (node (lf 16040583343) (lf 7822320301741961707564) (lf 16040583343) (lf 16040583343)) (node (lf 12691900407449987481672) (lf 9150639019429028773972) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 2056427) (lf 1130522265135022122) (lf 2056427) (lf 2056427))) (node (node (lf 118759605059720) (lf 819740897712701468) (lf 118759605059720) (lf 118759605059720)) (node (lf 11585104751532957909034) (lf 116554004594740) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15101313240) (lf 1103473177297993736) (lf 15101313240) (lf 15101313240)) (node (lf 3178785) (lf 882806691161735176) (lf 3178785) (lf 3178785))) (node (node (lf 1297089473536073758) (lf 9150593952646429409308) (lf 1297089473536073758) (lf 1297089473536073758)) (node (lf 15369576645) (lf 119858981978166) (lf 15369576645) (lf 15369576645)) (node (lf 57731273498697) (lf 1103486372243030036) (lf 57731273498697) (lf 57731273498697)) (node (lf 3260741) (lf 972878685588357156) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1122313) (lf 3506557) (lf 1122313) (lf 1122313)) (node (lf 1417261) (lf 15033172008) (lf 1417261) (lf 1417261)) (node (lf 1728595) (lf 136352327729216) (lf 1728595) (lf 1728595)) (node (lf 2007251) (lf 134706147213344) (lf 2007251) (lf 2007251))) (node (node (lf 14161191059) (lf 1117009263874179083) (lf 14161191059) (lf 14161191059)) (node (lf 3691421747) (lf 8265123224305089069100) (lf 3691421747) (lf 3691421747)) (node (lf 51133398278171) (lf 1117021358502264918) (lf 51133398278171) (lf 51133398278171)) (node (lf 3285391) (lf 138001461477438) (lf 3285391) (lf 3285391))) (node (node (lf 711654513434574986) (lf 7822239228152575868956) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 11732417495893667069982) (lf 1117012562409111604) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15772475619) (lf 1103503963624030216) (lf 15772475619) (lf 15772475619)) (node (lf 3457321) (lf 7231790286609372577804) (lf 3457321) (lf 3457321))) (node (node (lf 8338730055520019054755) (lf 1026915279751708712) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15436677314) (lf 1035933474257109050) (lf 15436677314) (lf 15436677314)) (node (lf 136904835915977) (lf 137998775877654) (lf 136904835915977) (lf 136904835915977)) (node (lf 3424597) (lf 8191327237512327004198) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 548869) (lf 3490145) (lf 1044953873154637912) (lf 548869)) (node (lf 1368103) (lf 1026920777309929512) (lf 1368103) (lf 1368103)) (node (lf 15638012041) (lf 1053962166686400570) (lf 15638012041) (lf 15638012041)) (node (lf 131407411765419) (lf 1130531059885998102) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1206980094170578948) (lf 327691) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 97318390243469) (lf 1116987273641361452) (lf 97318390243469) (lf 97318390243469)) (node (lf 102762974708232082422267924) (lf 123158724870216) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2007253) (lf 1130531060825522212) (lf 2007253) (lf 2007253))) (node (node (lf 14295408773) (lf 85765396955164) (lf 14295408773) (lf 14295408773)) (node (lf 11437512784544503578646) (lf 981884780365135924) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6510321749) (lf 9150639026026098540640) (lf 6510321749) (lf 6510321749)) (node (lf 3326221) (lf 1103500669115629636) (lf 3326221) (lf 3326221))) (node (node (lf 103914386137229) (lf 864776896133988380) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115624272048) (lf 1116992771199549494) (lf 106115624272048) (lf 106115624272048)) (node (lf 128108474179749) (lf 134702523580428) (lf 128108474179749) (lf 128108474179749)) (node (lf 3391797) (lf 747678904554356756) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1335443) (lf 3457387) (lf 1335443) (lf 1335443)) (node (lf 126456052433063) (lf 12885426216) (lf 126456052433063) (lf 126456052433063)) (node (lf 15772246211) (lf 8265042170506912530496) (lf 15772246211) (lf 15772246211)) (node (lf 16040943847) (lf 1103489671180615706) (lf 16040943847) (lf 16040943847))) (node (node (lf 647199) (lf 116553870114827) (lf 647199) (lf 647199)) (node (lf 4228243495) (lf 981879282807029804) (lf 4228243495) (lf 4228243495)) (node (lf 12618104419557713788950) (lf 9150566961834990714964) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 1693419988130267224) (lf 1130525563401519142) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 14563860629) (lf 774704901707366428) (lf 14563860629) (lf 14563860629)) (node (lf 9076653869361651925158) (lf 1008911876090232884) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1008928926708908190) (lf 1103458883646619656) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3293463) (lf 1130534363923857512) (lf 3293463) (lf 3293463))) (node (node (lf 10671579287) (lf 8634031075386093895708) (lf 10671579287) (lf 10671579287)) (node (lf 55531042021443) (lf 8265096208204882935862) (lf 55531042021443) (lf 55531042021443)) (node (lf 131407277777063) (lf 134700106776596) (lf 131407277777063) (lf 131407277777063)) (node (lf 3277119) (lf 828753601236353050) (lf 3277119) (lf 3277119)))) (node (node (node (lf 10000343173) (lf 3424633) (lf 10000343173) (lf 10000343173)) (node (lf 58827831877675) (lf 14227767336) (lf 58827831877675) (lf 58827831877675)) (node (lf 1695947) (lf 8486484164185122619456) (lf 1695947) (lf 1695947)) (node (lf 974931) (lf 16443179040) (lf 974931) (lf 974931))) (node (node (lf 11879456905) (lf 125351036928011) (lf 11879456905) (lf 11879456905)) (node (lf 11215908654132681343016) (lf 109962706092076) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 136903762026697) (lf 1053962166686400598) (lf 136903762026697) (lf 136903762026697)) (node (lf 893021) (lf 1130531061228175402) (lf 893021) (lf 893021))) (node (node (lf 50029725442067) (lf 954848888547082268) (lf 50029725442067) (lf 50029725442067)) (node (lf 12953559197) (lf 1035944469373550644) (lf 12953559197) (lf 12953559197)) (node (lf 1843416) (lf 1103478674856214536) (lf 1843416) (lf 1843416)) (node (lf 3293473) (lf 8560172030501967134728) (lf 3293473) (lf 3293473))) (node (node (lf 2885984291) (lf 9150611967044938924060) (lf 2885984291) (lf 2885984291)) (node (lf 125907571875973) (lf 123157516910646) (lf 125907571875973) (lf 125907571875973)) (node (lf 57731273269289) (lf 1130514567077117972) (lf 57731273269289) (lf 57731273269289)) (node (lf 3195211) (lf 7969849213937586257956) (lf 3195211) (lf 3195211)))) (node (node (node (lf 9740205152082650513412) (lf 85765396856843) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 24741897609229) (lf 15301640232) (lf 24741897609229) (lf 24741897609229)) (node (lf 5839151171) (lf 8412670170690432434248) (lf 5839151171) (lf 5839151171)) (node (lf 2023635) (lf 1103475378200330276) (lf 2023635) (lf 2023635))) (node (node (lf 12013756563) (lf 1008926172627337306) (lf 12013756563) (lf 12013756563)) (node (lf 3691405347) (lf 8412724198492798189612) (lf 3691405347) (lf 3691405347)) (node (lf 52232909840411) (lf 8634085152666482901082) (lf 52232909840411) (lf 52232909840411)) (node (lf 3416479) (lf 134704671424600) (lf 3416479) (lf 3416479))) (node (node (lf 981871590588432522) (lf 8412535038512355262492) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 105565935550638) (lf 1117015860944044084) (lf 105565935550638) (lf 105565935550638)) (node (lf 15772442787) (lf 1103512759717183496) (lf 15772442787) (lf 15772442787)) (node (lf 3244331) (lf 8559955859918876213260) (lf 3244331) (lf 3244331))) (node (node (lf 29140078370853) (lf 11543085096) (lf 29140078370853) (lf 29140078370853)) (node (lf 5973286981) (lf 981894675969933370) (lf 5973286981) (lf 5973286981)) (node (lf 16712016073) (lf 1130494776001740822) (lf 16712016073) (lf 16712016073)) (node (lf 3359063) (lf 7969849217236121141290) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 286731) (lf 3424613) (lf 8560262135479863541828) (lf 286731)) (node (lf 56628540153895) (lf 12214255656) (lf 56628540153895) (lf 56628540153895)) (node (lf 128107668906121) (lf 1053965465221333050) (lf 128107668906121) (lf 128107668906121)) (node (lf 1126030764498567338) (lf 137999044313114) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 95118293082253) (lf 94567328596012) (lf 95118293082253) (lf 95118293082253)) (node (lf 792728653582860428) (lf 7379517379178834346028) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 119311307530389) (lf 9150620998433449492552) (lf 119311307530389) (lf 119311307530389)) (node (lf 8121147447) (lf 1130496976098770982) (lf 8121147447) (lf 8121147447))) (node (node (lf 10256632915856606773254) (lf 900805692213231644) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105015777091751) (lf 12214255668) (lf 105015777091751) (lf 105015777091751)) (node (lf 1826911) (lf 126459138850916) (lf 1826911) (lf 1826911)) (node (lf 3260687) (lf 1130522267282505802) (lf 3260687) (lf 3260687))) (node (node (lf 103364630315148) (lf 8486367050803601473564) (lf 103364630315148) (lf 103364630315148)) (node (lf 5570601027) (lf 864791189785149494) (lf 5570601027) (lf 5570601027)) (node (lf 1099004218327990436) (lf 1130514566540247052) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3522869) (lf 882806691967041556) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1089541) (lf 3285391) (lf 1089541) (lf 1089541)) (node (lf 57727112241189) (lf 1008916274136809512) (lf 57727112241189) (lf 57727112241189)) (node (lf 1654980) (lf 8265096213702441074752) (lf 1654980) (lf 1654980)) (node (lf 16040911023) (lf 1130522264061280282) (lf 16040911023) (lf 16040911023))) (node (node (lf 1302673) (lf 425991) (lf 1302673) (lf 1302673)) (node (lf 11879702695) (lf 11543199788) (lf 11879702695) (lf 11879702695)) (node (lf 66526426882133) (lf 8634085149367948017748) (lf 66526426882133) (lf 66526426882133)) (node (lf 1121531563521933496) (lf 1130500274902138922) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 12416360585) (lf 774704903586414620) (lf 12416360585) (lf 12416360585)) (node (lf 9076653868811560468630) (lf 12885426228) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610177917086) (lf 1103464381204840456) (lf 122610177917086) (lf 122610177917086)) (node (lf 3244315) (lf 5682263782215928414216) (lf 3244315) (lf 3244315))) (node (node (lf 14966579351) (lf 1035913683047989276) (lf 14966579351) (lf 14966579351)) (node (lf 11953940565910645915652) (lf 9150539923744552026166) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040911075) (lf 1103473178103300116) (lf 16040911075) (lf 16040911075)) (node (lf 3408193) (lf 104465953177632) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11074117765) (lf 3539321) (lf 11074117765) (lf 11074117765)) (node (lf 90068884532267570048622602) (lf 704552) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1958095) (lf 8634085138372831739968) (lf 1958095) (lf 1958095)) (node (lf 1007667) (lf 134703328296992) (lf 1007667) (lf 1007667))) (node (node (lf 1812111379) (lf 475147) (lf 1812111379) (lf 1812111379)) (node (lf 11879702701) (lf 8634031084182186917932) (lf 11879702701) (lf 11879702701)) (node (lf 15101272265) (lf 1053965465221333078) (lf 15101272265) (lf 15101272265)) (node (lf 16779215036) (lf 1130507971886301232) (lf 16779215036) (lf 16779215036))) (node (node (lf 85231410240267290920763402) (lf 1026906483658752028) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 35738356244535) (lf 123151745466420) (lf 35738356244535) (lf 35738356244535)) (node (lf 6778806339) (lf 1103486371437723656) (lf 6778806339) (lf 6778806339)) (node (lf 3227941) (lf 5682263784414951669772) (lf 3227941) (lf 3227941))) (node (node (lf 11476967587) (lf 136349911810076) (lf 11476967587) (lf 11476967587)) (node (lf 125908377182341) (lf 126456051843126) (lf 125908377182341) (lf 125908377182341)) (node (lf 66527500509225) (lf 1130525562193559572) (lf 66527500509225) (lf 66527500509225)) (node (lf 3211601) (lf 828759099599880230) (lf 3211601) (lf 3211601)))) (node (node (node (lf 109960827576452) (lf 1053928081825431563) (lf 109960827576452) (lf 109960827576452)) (node (lf 59926403915789) (lf 15704342568) (lf 59926403915789) (lf 59926403915789)) (node (lf 14295916739) (lf 981894675970048072) (lf 14295916739) (lf 14295916739)) (node (lf 2056371) (lf 134702523777060) (lf 2056371) (lf 2056371))) (node (node (lf 29139004465171) (lf 14630871130) (lf 29139004465171) (lf 29139004465171)) (node (lf 1387172460461703204) (lf 123156845821996) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 104576584816600607743361050) (lf 9150612001129799385178) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3383707) (lf 134705745166440) (lf 3383707) (lf 3383707))) (node (node (lf 51129505521691) (lf 100066027552796) (lf 51129505521691) (lf 51129505521691)) (node (lf 105015575691422) (lf 15301640244) (lf 105015575691422) (lf 105015575691422)) (node (lf 59930162520101) (lf 1103464381473275916) (lf 59930162520101) (lf 59930162520101)) (node (lf 3375405) (lf 7010456379322219577356) (lf 3375405) (lf 3375405))) (node (node (lf 29140078338053) (lf 109955995041832) (lf 29140078338053) (lf 29140078338053)) (node (lf 48933166948361) (lf 1026937269984591930) (lf 48933166948361) (lf 48933166948361)) (node (lf 59930565173323) (lf 134702523662358) (lf 59930565173323) (lf 59930565173323)) (node (lf 3211609) (lf 882806693846089776) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359079) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811120682653817520134) (lf 125351036928040) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 58829979607107) (lf 1117018059967332410) (lf 58829979607107) (lf 58829979607107)) (node (lf 7315742765) (lf 1130494776270176282) (lf 7315742765) (lf 7315742765))) (node (node (lf 10537246853) (lf 1116987273641295883) (lf 10537246853) (lf 10537246853)) (node (lf 1433647) (lf 8412535047308448284716) (lf 1433647) (lf 1433647)) (node (lf 1098997070630109332) (lf 981901273039814740) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 16712130791) (lf 134702523793446) (lf 16712130791) (lf 16712130791))) (node (node (lf 84023517546408279781031942) (lf 1008892084880736284) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 135802102669463) (lf 119852807700532) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332690001999) (lf 136354877866086) (lf 53332690001999) (lf 53332690001999)) (node (lf 3195157) (lf 1103503968992739416) (lf 3195157) (lf 3195157))) (node (node (lf 4228128799) (lf 900805693153017884) (lf 4228128799) (lf 4228128799)) (node (lf 14161584323) (lf 7822320307239519846454) (lf 14161584323) (lf 14161584323)) (node (lf 61029808365607) (lf 1103509461450686476) (lf 61029808365607) (lf 61029808365607)) (node (lf 3522871) (lf 828752501456273430) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4630585349) (lf 3359091) (lf 4630585349) (lf 4630585349)) (node (lf 26940786647049) (lf 13422362664) (lf 26940786647049) (lf 26940786647049)) (node (lf 1605772) (lf 9150539929242110165056) (lf 1605772) (lf 1605772)) (node (lf 16040927409) (lf 1130534358689366042) (lf 16040927409) (lf 16040927409))) (node (node (lf 1433739) (lf 1026920777309929483) (lf 1433739) (lf 1433739)) (node (lf 12819226795) (lf 8412580083304722071596) (lf 12819226795) (lf 12819226795)) (node (lf 53332287332425) (lf 8634103163766457532500) (lf 53332287332425) (lf 53332287332425)) (node (lf 2056315) (lf 1103489672254357546) (lf 2056315) (lf 2056315))) (node (node (lf 101165137297544) (lf 8486276978811053899804) (lf 101165137297544) (lf 101165137297544)) (node (lf 16711688377) (lf 1008916274136809524) (lf 16711688377) (lf 16711688377)) (node (lf 6510338081) (lf 134699301470216) (lf 6510338081) (lf 6510338081)) (node (lf 3391773) (lf 828753600028393480) (lf 3391773) (lf 3391773))) (node (node (lf 53330676293661) (lf 8412697168098940895260) (lf 53330676293661) (lf 53330676293661)) (node (lf 14295802051) (lf 12214517814) (lf 14295802051) (lf 14295802051)) (node (lf 16577781927) (lf 1103478675661520916) (lf 16577781927) (lf 16577781927)) (node (lf 3547567) (lf 828753601907441700) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221798021) (lf 3391869) (lf 13221798021) (lf 13221798021)) (node (lf 8633859947400709554314) (lf 14630469672) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 22549217352) (lf 125357211287616) (lf 22549217352) (lf 22549217352)) (node (lf 111830139851395718072385586) (lf 134705073340448) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5570224147) (lf 12885426187) (lf 5570224147) (lf 5570224147)) (node (lf 11879686289) (lf 1026915279752052780) (lf 11879686289) (lf 11879686289)) (node (lf 1794139) (lf 1053967664244621398) (lf 1794139) (lf 1794139)) (node (lf 3219847) (lf 1130525564072607792) (lf 3219847) (lf 3219847))) (node (node (lf 87421711769747) (lf 10469408796) (lf 87421711769747) (lf 87421711769747)) (node (lf 35738356211743) (lf 704564) (lf 35738356211743) (lf 35738356211743)) (node (lf 15504023779) (lf 1103492968507588616) (lf 15504023779) (lf 15504023779)) (node (lf 3260711) (lf 6272559594774731063308) (lf 3260711) (lf 3260711))) (node (node (lf 12013854883) (lf 864785690750451752) (lf 12013854883) (lf 12013854883)) (node (lf 15503843529) (lf 954868679756480570) (lf 15503843529) (lf 15503843529)) (node (lf 136904835916005) (lf 1130534358286712852) (lf 136904835916005) (lf 136904835916005)) (node (lf 3342673) (lf 972878685722574886) (lf 3342673) (lf 3342673)))) (node (node (node (lf 352267) (lf 94560953106443) (lf 352267) (lf 352267)) (node (lf 11068532857727317475340) (lf 864785690750517292) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 981901281160872082) (lf 13422477384) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 9224480056518695862450) (lf 1130507971080994852) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 46732801122309) (lf 15301640203) (lf 46732801122309) (lf 46732801122309)) (node (lf 1499191) (lf 8634112148975479734316) (lf 1499191) (lf 1499191)) (node (lf 120410684874907) (lf 128657491050586) (lf 120410684874907) (lf 120410684874907)) (node (lf 3260681) (lf 1130511271360757822) (lf 3260681) (lf 3260681))) (node (node (lf 51129505521685) (lf 981870486714007580) (lf 51129505521685) (lf 51129505521685)) (node (lf 175926223028256) (lf 864791188308705334) (lf 175926223028256) (lf 175926223028256)) (node (lf 57731139018789) (lf 134699569905676) (lf 57731139018789) (lf 57731139018789)) (node (lf 3522861) (lf 855760899175350284) (lf 3522861) (lf 3522861))) (node (node (lf 88255274378863047984037892) (lf 123151745187880) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7047028745) (lf 14227767354) (lf 7047028745) (lf 7047028745)) (node (lf 61030076604459) (lf 1103489670912180246) (lf 61030076604459) (lf 61030076604459)) (node (lf 3490139) (lf 972881985465417790) (lf 3490139) (lf 3490139)))))) (node (node (node (node (node (lf 90117) (lf 3375457) (lf 1044942878038360132) (lf 90117)) (node (lf 1026915284114751620) (lf 900819985864507432) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13490495625) (lf 704570) (lf 13490495625) (lf 13490495625)) (node (lf 109412288167125515646877738) (lf 1103503964563554326) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 1663115) (lf 126453166161960) (lf 1663115) (lf 1663115)) (node (lf 95119232770189) (lf 1008900880973856812) (lf 95119232770189) (lf 95119232770189)) (node (lf 51132995510293) (lf 119860189937736) (lf 51132995510293) (lf 51132995510293)) (node (lf 958517) (lf 1103503965503078436) (lf 958517) (lf 958517))) (node (node (lf 117108525670547) (lf 16643981319) (lf 117108525670547) (lf 117108525670547)) (node (lf 65425170161703) (lf 864791188308672564) (lf 65425170161703) (lf 65425170161703)) (node (lf 6510321755) (lf 125359358771296) (lf 6510321755) (lf 6510321755)) (node (lf 3244301) (lf 1130531062570352702) (lf 3244301) (lf 3244301))) (node (node (lf 10478164982626875768844) (lf 10469457948) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 869299194305118384) (lf 1008906378532044854) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 107598678076771388835266596) (lf 1103475376589717516) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3309873) (lf 6125012668180596998164) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1204363) (lf 3359083) (lf 1204363) (lf 1204363)) (node (lf 100067236438178) (lf 1026926274868150312) (lf 100067236438178) (lf 100067236438178)) (node (lf 14698537163) (lf 16643981370) (lf 14698537163) (lf 14698537163)) (node (lf 1648378493627121710) (lf 138001058578458) (lf 1648378493627121710) (lf 1648378493627121710))) (node (node (lf 385035) (lf 105557411659783) (lf 385035) (lf 385035)) (node (lf 3154468903) (lf 900814488306401324) (lf 3154468903) (lf 3154468903)) (node (lf 52232641470487) (lf 1117009263874195540) (lf 52232641470487) (lf 52232641470487)) (node (lf 13872496543863466164312) (lf 1103500667102363686) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 100066162565266) (lf 10469310492) (lf 100066162565266) (lf 100066162565266)) (node (lf 135802505322647) (lf 954868679756480564) (lf 135802505322647) (lf 135802505322647)) (node (lf 123710025195727) (lf 138002266234954) (lf 123710025195727) (lf 123710025195727)) (node (lf 3211543) (lf 1103509466953613406) (lf 3211543) (lf 3211543))) (node (node (lf 4228112407) (lf 8265096193911231774748) (lf 4228112407) (lf 4228112407)) (node (lf 14161633475) (lf 109963377180726) (lf 14161633475) (lf 14161633475)) (node (lf 15638257891) (lf 1130485979774369812) (lf 15638257891) (lf 15638257891)) (node (lf 3506491) (lf 738675003700281370) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4630683653) (lf 3252619) (lf 4630683653) (lf 4630683653)) (node (lf 10920940892388331913224) (lf 1035944469373550632) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 6375989323) (lf 12885606464) (lf 6375989323) (lf 6375989323)) (node (lf 1900720) (lf 134701583253536) (lf 1900720) (lf 1900720))) (node (node (lf 927837191354318986) (lf 5771837447) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 1450033) (lf 8265042159511796252716) (lf 1450033) (lf 1450033)) (node (lf 123709622493385) (lf 128657088397396) (lf 123709622493385) (lf 123709622493385)) (node (lf 2056411) (lf 1103503965905731626) (lf 2056411) (lf 2056411))) (node (node (lf 118759605043336) (lf 85765799706652) (lf 118759605043336) (lf 118759605043336)) (node (lf 11585104751532957909018) (lf 981901273039798324) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15101313240) (lf 1130494775062216712) (lf 15101313240) (lf 15101313240)) (node (lf 3211553) (lf 972878683709308936) (lf 3211553) (lf 3211553))) (node (node (lf 1297089473536073756) (lf 123155772080156) (lf 1297089473536073756) (lf 1297089473536073756)) (node (lf 13490495621) (lf 8412724203990356328502) (lf 13490495621) (lf 13490495621)) (node (lf 57731273498665) (lf 1130507970007253012) (lf 57731273498665) (lf 57731273498665)) (node (lf 3342661) (lf 999900283352629284) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1188972292462395396) (lf 3539325) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 26941055131685) (lf 1035953265466703912) (lf 26941055131685) (lf 26941055131685)) (node (lf 5839167571) (lf 954873077937373256) (lf 5839167571) (lf 5839167571)) (node (lf 2007219) (lf 138004682096672) (lf 2007219) (lf 2007219))) (node (node (lf 10403111059) (lf 14227767307) (lf 10403111059) (lf 10403111059)) (node (lf 3959857203) (lf 8634058105779951190060) (lf 3959857203) (lf 3959857203)) (node (lf 51133398212635) (lf 15704342614) (lf 51133398212635) (lf 51133398212635)) (node (lf 3293443) (lf 134703329247300) (lf 3293443) (lf 3293443))) (node (node (lf 8043492070650799079562) (lf 819740899860201500) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 11732412989545260630046) (lf 14630469684) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15504007363) (lf 1130525561388253192) (lf 15504007363) (lf 15504007363)) (node (lf 3522857) (lf 7453151215494289850380) (lf 3522857) (lf 3522857))) (node (node (lf 1351717) (lf 1035922479140667432) (lf 1351717) (lf 1351717)) (node (lf 15436726472) (lf 1053947873035026490) (lf 15436726472) (lf 15436726472)) (node (lf 16712016101) (lf 1103472078725873686) (lf 16712016101) (lf 16712016101)) (node (lf 3473749) (lf 8560262118987189125158) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 155655) (lf 3514795) (lf 1044957171689521246) (lf 155655)) (node (lf 30239321546787) (lf 1035927976698888232) (lf 30239321546787) (lf 30239321546787)) (node (lf 128107668906181) (lf 14630469690) (lf 128107668906181) (lf 128107668906181)) (node (lf 129207851638955) (lf 1103512760656707606) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1206988890263601156) (lf 1138728) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 103915728511117) (lf 11543150636) (lf 103915728511117) (lf 103915728511117)) (node (lf 102762974726246480931749908) (lf 8486529204579442917448) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2023543) (lf 1103512761596231716) (lf 2023543) (lf 2023543))) (node (node (lf 117108525670533) (lf 819740897712603164) (lf 117108525670533) (lf 117108525670533)) (node (lf 11437512780695877238806) (lf 1008906378532012084) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6510321693) (lf 128657893703776) (lf 6510321693) (lf 6510321693)) (node (lf 3162383) (lf 1130525565414785092) (lf 3162383) (lf 3162383))) (node (node (lf 103364630364308) (lf 8043645193033766928412) (lf 103364630364308) (lf 103364630364308)) (node (lf 106115490054320) (lf 12214288438) (lf 106115490054320) (lf 106115490054320)) (node (lf 1099005867797004484) (lf 138001058463756) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3424565) (lf 855765297221861396) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1597587) (lf 3539307) (lf 1597587) (lf 1597587)) (node (lf 1035927981531652258) (lf 954873077803057192) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 15772377291) (lf 8412616123096857378880) (lf 15772377291) (lf 15772377291)) (node (lf 16040943823) (lf 1130511268944838682) (lf 16040943823) (lf 16040943823))) (node (node (lf 647215) (lf 5771788299) (lf 647215) (lf 647215)) (node (lf 7449468967) (lf 1026915279751823404) (lf 7449468967) (lf 7449468967)) (node (lf 1777753) (lf 119860995244116) (lf 1777753) (lf 1777753)) (node (lf 136905775456441) (lf 1130531060959739942) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12416376969) (lf 7084324429206577840156) (lf 12416376969) (lf 12416376969)) (node (lf 9076653869361651925142) (lf 1026926274868150324) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123160269373598) (lf 1130480481410842632) (lf 123160269373598) (lf 123160269373598)) (node (lf 3326231) (lf 5460866824533992112136) (lf 3326231) (lf 3326231))) (node (node (lf 12819095707) (lf 9150539909450900865052) (lf 12819095707) (lf 12819095707)) (node (lf 55531042054213) (lf 8412670160794827784246) (lf 55531042054213) (lf 55531042054213)) (node (lf 16577798375) (lf 137998641659924) (lf 16577798375) (lf 16577798375)) (node (lf 3309887) (lf 999900282681540634) (lf 3309887) (lf 3309887)))) (node (node (node (lf 11074084997) (lf 3449251) (lf 11074084997) (lf 11074084997)) (node (lf 58827831894059) (lf 123151745466408) (lf 58827831894059) (lf 58827831894059)) (node (lf 14966972619) (lf 119859653066816) (lf 14966972619) (lf 14966972619)) (node (lf 974899) (lf 16845832224) (lf 974899) (lf 974899))) (node (node (lf 96766755176584) (lf 128649974464519) (lf 96766755176584) (lf 96766755176584)) (node (lf 1369121227842879528) (lf 8043735273822407524396) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 14564368585) (lf 1117012562409111638) (lf 14564368585) (lf 14564368585)) (node (lf 1711434936395595868) (lf 1103512761998884906) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 50031738724379) (lf 85767678754844) (lf 50031738724379) (lf 50031738724379)) (node (lf 12684992669) (lf 1117009263874179124) (lf 12684992669) (lf 12684992669)) (node (lf 1859683) (lf 1130500272620437512) (lf 1859683) (lf 1859683)) (node (lf 3326241) (lf 8191327221019652587528) (lf 3326241) (lf 3326241))) (node (node (lf 2886000675) (lf 125354795368476) (lf 2886000675) (lf 2886000675)) (node (lf 15369674949) (lf 8486529194683838267446) (lf 15369674949) (lf 15369674949)) (node (lf 66527500738633) (lf 1103500665894404116) (lf 66527500738633) (lf 66527500738633)) (node (lf 3244363) (lf 8191327236412815376420) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1188989886728839174) (lf 819740897712504839) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 26941055082509) (lf 1117019159478976552) (lf 26941055082509) (lf 26941055082509)) (node (lf 5839151123) (lf 8486457146985404858440) (lf 5839151123) (lf 5839151123)) (node (lf 2023603) (lf 1130496975964553252) (lf 2023603) (lf 2023603))) (node (node (lf 14161240211) (lf 1053962168901124186) (lf 14161240211) (lf 14161240211)) (node (lf 12282388643) (lf 8486511174787770613804) (lf 12282388643) (lf 12282388643)) (node (lf 50033349713947) (lf 9150593986731289870426) (lf 50033349713947) (lf 50033349713947)) (node (lf 3449251) (lf 138003206307928) (lf 3449251) (lf 3449251))) (node (node (lf 1286173) (lf 8486322014807327686684) (lf 1286173) (lf 1286173)) (node (lf 105565935550622) (lf 15033172020) (lf 105565935550622) (lf 105565935550622)) (node (lf 1876069) (lf 1130534357481406472) (lf 1876069) (lf 1876069)) (node (lf 3260715) (lf 8781316788803793485836) (lf 3260715) (lf 3260715))) (node (node (lf 55528357437477) (lf 100059182432296) (lf 55528357437477) (lf 55528357437477)) (node (lf 7047028805) (lf 1008916274136809530) (lf 7047028805) (lf 7047028805)) (node (lf 1117020816129425608) (lf 1103475377260806166) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3408215) (lf 8560199070791429079082) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 286739) (lf 3457381) (lf 286739) (lf 286739)) (node (lf 56628540203047) (lf 116553870164008) (lf 56628540203047) (lf 56628540203047)) (node (lf 1044953874296242312) (lf 1117015860944044090) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 1126029114627145898) (lf 1103472078994309146) (lf 1126029114627145898) (lf 1126029114627145898))) (node (node (lf 10537279629) (lf 981879282806915079) (lf 10537279629) (lf 10537279629)) (node (lf 846773498580123788) (lf 7822239236948668891180) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 117112149942421) (lf 126457259802696) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986798679) (lf 1103478676869480486) (lf 7986798679) (lf 7986798679))) (node (node (lf 10256777031044682629126) (lf 954848888546983964) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 105015777091735) (lf 105557411708980) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332690034775) (lf 128658162139236) (lf 53332690034775) (lf 53332690034775)) (node (lf 3293455) (lf 1130525565817438282) (lf 3293455) (lf 3293455))) (node (node (lf 1302559) (lf 8633941003393546321948) (lf 1302559) (lf 1302559)) (node (lf 6644342851) (lf 8412580088802280210486) (lf 6644342851) (lf 6644342851)) (node (lf 1099005867796758692) (lf 1103500665357533196) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3359031) (lf 972878684514615316) (lf 3359031) (lf 3359031)))) (node (node (node (lf 872488965) (lf 3309935) (lf 872488965) (lf 872488965)) (node (lf 26940786663433) (lf 1026930672914726952) (lf 26940786663433) (lf 26940786663433)) (node (lf 13557596300) (lf 8412670166292385923136) (lf 13557596300) (lf 13557596300)) (node (lf 131407411994831) (lf 1130525562596212762) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1433745) (lf 425995) (lf 1433745) (lf 1433745)) (node (lf 12819243183) (lf 7822284272944942678060) (lf 12819243183) (lf 12819243183)) (node (lf 53332287348809) (lf 9150593983432754987092) (lf 53332287348809) (lf 53332287348809)) (node (lf 1121531563521802424) (lf 134702523826218) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 14563844233) (lf 8043555121041219354652) (lf 14563844233) (lf 14563844233)) (node (lf 12953526455) (lf 954873077803057204) (lf 12953526455) (lf 12953526455)) (node (lf 1843297) (lf 1130485978969063432) (lf 1843297) (lf 1843297)) (node (lf 3277083) (lf 666607513789169672) (lf 3277083) (lf 3277083))) (node (node (lf 14966841503) (lf 1116978477548617756) (lf 14966841503) (lf 14966841503)) (node (lf 11953940565910847266820) (lf 116560447045686) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 15504007335) (lf 1130494775867523092) (lf 15504007335) (lf 15504007335)) (node (lf 3440961) (lf 118759604551712) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13221601413) (lf 3187075) (lf 13221601413) (lf 13221601413)) (node (lf 90068884532267569981440010) (lf 1008926169741606952) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16040845519) (lf 9150593972437638709312) (lf 16040845519) (lf 16040845519)) (node (lf 811091) (lf 138002265882656) (lf 811091) (lf 811091))) (node (node (lf 5570207763) (lf 954868679756480523) (lf 5570207763) (lf 5570207763)) (node (lf 12953460911) (lf 9150539918246993887276) (lf 12953460911) (lf 12953460911)) (node (lf 16711950553) (lf 1117015860944044118) (lf 16711950553) (lf 16711950553)) (node (lf 3162371) (lf 1130514568956166192) (lf 3162371) (lf 3162371))) (node (node (lf 85232590831888008332066826) (lf 1035913683047710748) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 35738356244527) (lf 125351037157428) (lf 35738356244527) (lf 35738356244527)) (node (lf 7181492323) (lf 1130507969201946632) (lf 7181492323) (lf 7181492323)) (node (lf 3162407) (lf 666609712812425228) (lf 3162407) (lf 3162407))) (node (node (lf 12013838499) (lf 94561490010152) (lf 12013838499) (lf 12013838499)) (node (lf 8412670170696942895236) (lf 128655075131446) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13282128667113555558440) (lf 1103509461987557396) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3244369) (lf 855785095410728998) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1138699) (lf 1116978477548142599) (lf 1138699) (lf 1138699)) (node (lf 11068262641749675245580) (lf 16643981352) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14295916691) (lf 1008916274136924232) (lf 14295916691) (lf 14295916691)) (node (lf 1859795) (lf 101166076616740) (lf 1859795) (lf 1859795))) (node (node (lf 46731190509587) (lf 15033171979) (lf 46731190509587) (lf 46731190509587)) (node (lf 1387172460461703188) (lf 8486529189186280128556) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 122610245066955) (lf 125358956118106) (lf 122610245066955) (lf 122610245066955)) (node (lf 3178761) (lf 138004280049768) (lf 3178761) (lf 3178761))) (node (node (lf 15944730714125) (lf 864776894657544220) (lf 15944730714125) (lf 15944730714125)) (node (lf 1581121) (lf 15435874356) (lf 1581121) (lf 1581121)) (node (lf 55531981545509) (lf 1130485979237498892) (lf 55531981545509) (lf 55531981545509)) (node (lf 3391789) (lf 8191048000041778364428) (lf 3391789) (lf 3391789))) (node (node (lf 55528894341157) (lf 116553870114856) (lf 55528894341157) (lf 55528894341157)) (node (lf 57729259970569) (lf 1035944469373550650) (lf 57729259970569) (lf 57729259970569)) (node (lf 59930564976683) (lf 138001058545686) (lf 59930564976683) (lf 59930564976683)) (node (lf 3359067) (lf 972878686393663536) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1138821) (lf 3408231) (lf 1138821) (lf 1138821)) (node (lf 88859811120685952419553286) (lf 128649974464552) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 12175256455500754599946) (lf 15301640250) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7315693613) (lf 1103475377529241626) (lf 7315693613) (lf 7315693613))) (node (node (lf 11610988677) (lf 11543085063) (lf 11610988677) (lf 11610988677)) (node (lf 3288719403) (lf 8486322023603420708908) (lf 3288719403) (lf 3288719403)) (node (lf 9002984002601856041108) (lf 1008922871206690900) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16712130743) (lf 101166210834470) (lf 16712130743) (lf 16712130743))) (node (node (lf 10671546515) (lf 1026906483658653724) (lf 10671546515) (lf 10671546515)) (node (lf 105015642841239) (lf 123151745237044) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332690001951) (lf 136355146301546) (lf 53332690001951) (lf 53332690001951)) (node (lf 3227925) (lf 1130525566756962392) (lf 3227925) (lf 3227925))) (node (node (lf 6375612447) (lf 8265042150715703230492) (lf 6375612447) (lf 6375612447)) (node (lf 15235326147) (lf 900819986804178998) (lf 15235326147) (lf 15235326147)) (node (lf 65428391780391) (lf 1130531059214909452) (lf 65428391780391) (lf 65428391780391)) (node (lf 3359035) (lf 828753600967917590) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1409392645) (lf 3391859) (lf 1409392645) (lf 1409392645)) (node (lf 57727649128485) (lf 116554004594728) (lf 57727649128485) (lf 57727649128485)) (node (lf 1695823) (lf 116561118134336) (lf 1695823) (lf 1695823)) (node (lf 1949928) (lf 134701180551200) (lf 1949928) (lf 1949928))) (node (node (lf 1695883) (lf 12214255627) (lf 1695883) (lf 1695883)) (node (lf 16040452267) (lf 8486367059599694495788) (lf 16040452267) (lf 16040452267)) (node (lf 66526963769429) (lf 9150611997831264501844) (lf 66526963769429) (lf 66526963769429)) (node (lf 1007723) (lf 1130511270018580522) (lf 1007723) (lf 1007723))) (node (node (lf 118757323341960) (lf 8633850931400998748188) (lf 118757323341960) (lf 118757323341960)) (node (lf 136352328261814) (lf 1035937872303685684) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332555800609) (lf 137997836353544) (lf 53332555800609) (lf 53332555800609)) (node (lf 3440925) (lf 6494019600652427411464) (lf 3440925) (lf 3440925))) (node (node (lf 1297071879269629980) (lf 119857237147676) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 15369543875) (lf 8265123229802647207990) (lf 15369543875) (lf 15369543875)) (node (lf 9076870068535266394278) (lf 1130500273425743892) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3178821) (lf 828759099465662500) (lf 3178821) (lf 3178821)))) (node (node (node (lf 73735) (lf 3416479) (lf 73735) (lf 73735)) (node (lf 1053937981860438154) (lf 1026943867054456872) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 22549364814) (lf 8634112159970596012096) (lf 22549364814) (lf 22549364814)) (node (lf 2023669) (lf 138003608223776) (lf 2023669) (lf 2023669))) (node (node (lf 10134659219) (lf 13422362631) (lf 10134659219) (lf 10134659219)) (node (lf 12953460881) (lf 1035922479141011500) (lf 12953460881) (lf 12953460881)) (node (lf 52233044189259) (lf 1117018059967332438) (lf 52233044189259) (lf 52233044189259)) (node (lf 3227907) (lf 1130531061630828592) (lf 3227907) (lf 3227907))) (node (node (lf 120407194837147) (lf 819740897981153308) (lf 120407194837147) (lf 120407194837147)) (node (lf 34638576148527) (lf 1008926169741606964) (lf 34638576148527) (lf 34638576148527)) (node (lf 15772459235) (lf 1130514566271811592) (lf 15772459235) (lf 15772459235)) (node (lf 3309863) (lf 6493920523659648335884) (lf 3309863) (lf 3309863))) (node (node (lf 15235080355) (lf 954857684640038952) (lf 15235080355) (lf 15235080355)) (node (lf 15503843523) (lf 981890277923356730) (lf 15503843523) (lf 15503843523)) (node (lf 128108608659657) (lf 1103466581167652886) (lf 128108608659657) (lf 128108608659657)) (node (lf 3277139) (lf 999900283486847014) (lf 3277139) (lf 3277139)))) (node (node (node (lf 614411) (lf 3489988619) (lf 614411) (lf 614411)) (node (lf 11068532859376786243596) (lf 900814488306352172) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1744981) (lf 8265123239698251857992) (lf 1744981) (lf 1744981)) (node (lf 2007157) (lf 1103489671851704356) (lf 2007157) (lf 2007157))) (node (node (lf 10182981046450943836164) (lf 15435874315) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 34638307680295) (lf 126455380754476) (lf 34638307680295) (lf 34638307680295)) (node (lf 1126021967331868874) (lf 136354072559706) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3293449) (lf 1130514569895690302) (lf 3293449) (lf 3293449))) (node (node (lf 51129237020685) (lf 1008892084880883740) (lf 51129237020685) (lf 51129237020685)) (node (lf 175926222913568) (lf 900819985864540214) (lf 175926222913568) (lf 175926222913568)) (node (lf 59930162274341) (lf 137998104789004) (lf 59930162274341) (lf 59930162274341)) (node (lf 3178801) (lf 828752500785184780) (lf 3178801) (lf 3178801))) (node (node (lf 125905692565667) (lf 126450682724392) (lf 125905692565667) (lf 125905692565667)) (node (lf 57730333745161) (lf 119852807929914) (lf 57730333745161) (lf 57730333745161)) (node (lf 58830516477995) (lf 1103492969447112726) (lf 58830516477995) (lf 58830516477995)) (node (lf 3539291) (lf 999903583229689918) (lf 3539291) (lf 3539291)))))) (node (node (node (node (node (lf 155653) (lf 3408225) (lf 1071967774337515594) (lf 155653)) (node (lf 125355399856260) (lf 954863182198259752) (lf 125355399856260) (lf 125355399856260)) (node (lf 15638143177) (lf 1008926169741606970) (lf 15638143177) (lf 15638143177)) (node (lf 109412288176132714901618730) (lf 1130525562327777302) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 1155085) (lf 128652189450280) (lf 1155085) (lf 1155085)) (node (lf 103915460059277) (lf 1026915279751774252) (lf 103915460059277) (lf 103915460059277)) (node (lf 102762974726248130400632900) (lf 8486511190180933402696) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2040053) (lf 1130525563267301412) (lf 2040053) (lf 2040053))) (node (node (lf 10537312389) (lf 16643981323) (lf 10537312389) (lf 10537312389)) (node (lf 65425170161687) (lf 954863182198259764) (lf 65425170161687) (lf 65425170161687)) (node (lf 6241869909) (lf 9150621011627589025888) (lf 6241869909) (lf 6241869909)) (node (lf 3260685) (lf 1130534361105285182) (lf 3260685) (lf 3260685))) (node (node (lf 86322065875085) (lf 7379562406379015110684) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115624304824) (lf 1026920777309962294) (lf 106115624304824) (lf 106115624304824)) (node (lf 107598678076773038304034852) (lf 1130496974353940492) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3326257) (lf 7010456383720266088468) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1335435) (lf 3391851) (lf 1335435) (lf 1335435)) (node (lf 126455515504802) (lf 1035933474257109032) (lf 126455515504802) (lf 126455515504802)) (node (lf 15772278987) (lf 7822320312737077985344) (lf 15772278987) (lf 15772278987)) (node (lf 1648378493358686254) (lf 1103486372645683226) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 647179) (lf 105557411659787) (lf 647179) (lf 647179)) (node (lf 4228243499) (lf 954857684640153644) (lf 4228243499) (lf 4228243499)) (node (lf 65427317907479) (lf 14227783764) (lf 65427317907479) (lf 65427317907479)) (node (lf 1693419988264583272) (lf 1130522264866586662) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 10134659209) (lf 774704901304713244) (lf 10134659209) (lf 10134659209)) (node (lf 135801968320663) (lf 105558888153140) (lf 135801968320663) (lf 135801968320663)) (node (lf 123710025195679) (lf 138003608412254) (lf 123710025195679) (lf 123710025195679)) (node (lf 3227927) (lf 1130531064717836382) (lf 3227927) (lf 3227927))) (node (node (lf 6375596055) (lf 8412670146501176623132) (lf 6375596055) (lf 6375596055)) (node (lf 1613893) (lf 954863182332723254) (lf 1613893) (lf 1613893)) (node (lf 128108608643239) (lf 1103466581033435156) (lf 128108608643239) (lf 128108608643239)) (node (lf 3522875) (lf 747682203089240090) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4630814725) (lf 3375481) (lf 4630814725) (lf 4630814725)) (node (lf 1400875) (lf 1053958868151468072) (lf 1400875) (lf 1400875)) (node (lf 7449731147) (lf 8265123235300205346880) (lf 7449731147) (lf 7449731147)) (node (lf 1007735) (lf 138000118136864) (lf 1007735) (lf 1007735))) (node (node (lf 9731940489) (lf 5771837451) (lf 9731940489) (lf 9731940489)) (node (lf 35737416622121) (lf 8486403088396713525292) (lf 35737416622121) (lf 35737416622121)) (node (lf 136904298930389) (lf 136353669906516) (lf 136904298930389) (lf 136904298930389)) (node (lf 1007725) (lf 1130525563669954602) (lf 1007725) (lf 1007725))) (node (node (lf 1269787) (lf 864776894657495068) (lf 1269787) (lf 1269787)) (node (lf 11585104749883086422042) (lf 1008922871206674484) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1843422) (lf 1103475376321282056) (lf 1843422) (lf 1843422)) (node (lf 3244321) (lf 1044936277747367944) (lf 3244321) (lf 3244321))) (node (node (lf 1335331) (lf 8486529180390187106332) (lf 1335331) (lf 1335331)) (node (lf 125908377215173) (lf 8486511180285328752694) (lf 125908377215173) (lf 125908377215173)) (node (lf 66527500755017) (lf 1103489670777962516) (lf 66527500755017) (lf 66527500755017)) (node (lf 3457353) (lf 1044936279626416164) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1188989884648439812) (lf 3383707) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 26941055131661) (lf 1053967664244621352) (lf 26941055131661) (lf 26941055131661)) (node (lf 6107603027) (lf 8043735289215570313288) (lf 6107603027) (lf 6107603027)) (node (lf 2056439) (lf 1103473179177041956) (lf 2056439) (lf 2056439))) (node (node (lf 12013723795) (lf 125351037157387) (lf 12013723795) (lf 12013723795)) (node (lf 3557187603) (lf 9150566939844758159404) (lf 3557187603) (lf 3557187603)) (node (lf 52232909905995) (lf 16643981398) (lf 52232909905995) (lf 52232909905995)) (node (lf 3318163) (lf 134703731900490) (lf 3318163) (lf 3318163))) (node (node (lf 981871590655615114) (lf 8043600157037493141532) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 106115691372703) (lf 1026943867054456884) (lf 106115691372703) (lf 106115691372703)) (node (lf 15504007331) (lf 1103509461182251016) (lf 15504007331) (lf 15504007331)) (node (lf 3162411) (lf 7969660049559096819724) (lf 3162411) (lf 3162411))) (node (node (lf 29139809902627) (lf 1053936877918584872) (lf 29139809902627) (lf 29139809902627)) (node (lf 15436726466) (lf 12885426234) (lf 15436726466) (lf 15436726466)) (node (lf 15638241481) (lf 1130493676490096662) (lf 15638241481) (lf 15638241481)) (node (lf 3490133) (lf 855785095679164458) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 548871) (lf 3375461) (lf 8191327250706466537534) (lf 548871)) (node (lf 30239724216359) (lf 1053942375476805672) (lf 30239724216359) (lf 30239724216359)) (node (lf 119310502109321) (lf 1026943867054456890) (lf 119310502109321) (lf 119310502109321)) (node (lf 1126030764498763978) (lf 1130534358420930582) (lf 1126030764498763978) (lf 1126030764498763978))) (node (node (lf 1206988891270258692) (lf 94561490010123) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 103915460010125) (lf 819749694074175532) (lf 103915460010125) (lf 103915460010125)) (node (lf 102762974726248130400518164) (lf 9150611991234194735176) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 8121147495) (lf 1130534359360454692) (lf 8121147495) (lf 8121147495))) (node (node (lf 954848892909928580) (lf 85765799608348) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 101717107957927) (lf 1026920777309929524) (lf 101717107957927) (lf 101717107957927)) (node (lf 6241820701) (lf 136354475212896) (lf 6241820701) (lf 6241820701)) (node (lf 3211535) (lf 1103509465208782916) (lf 3211535) (lf 3211535))) (node (node (lf 103364630364300) (lf 8265006121918684200988) (lf 103364630364300) (lf 103364630364300)) (node (lf 1597507) (lf 7379562420672666271798) (lf 1597507) (lf 1597507)) (node (lf 1099005867797004452) (lf 1130507969470382092) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3473717) (lf 828752501322055700) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1597603) (lf 3162479) (lf 1597603) (lf 1597603)) (node (lf 26940786663461) (lf 109956934729768) (lf 26940786663461) (lf 26940786663461)) (node (lf 8634058124478159274122) (lf 109964048269376) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943791) (lf 1130514567479771162) (lf 16040943791) (lf 16040943791))) (node (node (lf 9961593105864873558022) (lf 125351036878859) (lf 9961593105864873558022) (lf 9961593105864873558022)) (node (lf 7449600047) (lf 1053936877918699564) (lf 7449600047) (lf 7449600047)) (node (lf 53332287348821) (lf 8412724220483030745172) (lf 53332287348821) (lf 53332287348821)) (node (lf 136904835801273) (lf 1103512761730449446) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14563860617) (lf 7379472334386467536924) (lf 14563860617) (lf 14563860617)) (node (lf 9076626847213796245654) (lf 1035933474257109044) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1008928926708908190) (lf 1103463281693196296) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3162395) (lf 5682227753418909384712) (lf 3162395) (lf 3162395))) (node (node (lf 14966579355) (lf 116558702215196) (lf 14966579355) (lf 14966579355)) (node (lf 11953868501719538221060) (lf 8486457137089800208438) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 135805324288167) (lf 1103472078591655956) (lf 135805324288167) (lf 135805324288167)) (node (lf 3350935) (lf 101166075904032) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221568645) (lf 3473785) (lf 13221568645) (lf 13221568645)) (node (lf 90067113590792198824411146) (lf 125351037157416) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16040714443) (lf 8412724209487914467392) (lf 16040714443) (lf 16040714443)) (node (lf 1007715) (lf 134702925594656) (lf 1007715) (lf 1007715))) (node (node (lf 1204243) (lf 128652189450298) (lf 1204243) (lf 1204243)) (node (lf 1369129474381430828) (lf 8265096202707324796972) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 16711885013) (lf 14630469718) (lf 16711885013) (lf 16711885013)) (node (lf 2056381) (lf 1130534359763107882) (lf 2056381) (lf 2056381))) (node (node (lf 50031738740763) (lf 981870486713958428) (lf 50031738740763) (lf 50031738740763)) (node (lf 105565801250972) (lf 14227767348) (lf 105565801250972) (lf 105565801250972)) (node (lf 6913040483) (lf 134702523547656) (lf 6913040483) (lf 6913040483)) (node (lf 3178789) (lf 8560262102494514708488) (lf 3178789) (lf 3178789))) (node (node (lf 3422871587) (lf 126454307012636) (lf 3422871587) (lf 3422871587)) (node (lf 14295801989) (lf 8634103147273783115830) (lf 14295801989) (lf 14295801989)) (node (lf 66527500738601) (lf 1130522263658627092) (lf 66527500738601) (lf 66527500738601)) (node (lf 3342667) (lf 8560262117887677497380) (lf 3342667) (lf 3342667)))) (node (node (node (lf 13490004101) (lf 954848888546885643) (lf 13490004101) (lf 13490004101)) (node (lf 59926672416805) (lf 15435874344) (lf 59926672416805) (lf 59926672416805)) (node (lf 102157552558725185994768402) (lf 9150539933640156676168) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2056419) (lf 1103478676735262756) (lf 2056419) (lf 2056419))) (node (node (lf 7748434236364146507923) (lf 14630469639) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282388627) (lf 8634085127377715462188) (lf 12282388627) (lf 12282388627)) (node (lf 104576584825608357357961290) (lf 123159932829786) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3514795) (lf 134705074077790) (lf 3514795) (lf 3514795))) (node (node (lf 18143888236565) (lf 8633895967397272535068) (lf 18143888236565) (lf 18143888236565)) (node (lf 105565935485086) (lf 1035953265466703924) (lf 105565935485086) (lf 105565935485086)) (node (lf 57731139264549) (lf 1103463281961631756) (lf 57731139264549) (lf 57731139264549)) (node (lf 3309867) (lf 6051225687487578062860) (lf 3309867) (lf 3309867))) (node (node (lf 29139809902597) (lf 3892740136) (lf 29139809902597) (lf 29139809902597)) (node (lf 4899512329) (lf 13422362682) (lf 4899512329) (lf 4899512329)) (node (lf 1925227) (lf 1130496975025029142) (lf 1925227) (lf 1925227)) (node (lf 3424599) (lf 8781650071668893925418) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 548883) (lf 3506533) (lf 548883) (lf 548883)) (node (lf 88858040197222780681601030) (lf 5771837480) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1663051) (lf 15033172026) (lf 1663051) (lf 1663051)) (node (lf 9224444022773874507946) (lf 1130493676758532122) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 11611021453) (lf 981879286095626284) (lf 11611021453) (lf 11611021453)) (node (lf 846771849111306380) (lf 819749695953223724) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 119311307415701) (lf 128656283091016) (lf 119311307415701) (lf 119311307415701)) (node (lf 7986798647) (lf 1130500274633703462) (lf 7986798647) (lf 7986798647))) (node (node (lf 10256777044238822162438) (lf 85767678656540) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 101717107859607) (lf 116553870164020) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332690034767) (lf 136354743648356) (lf 53332690034767) (lf 53332690034767)) (node (lf 3326223) (lf 1130531063375659082) (lf 3326223) (lf 3326223))) (node (node (lf 2214846491) (lf 105563585773596) (lf 2214846491) (lf 2214846491)) (node (lf 1614019) (lf 8486367065097252634678) (lf 1614019) (lf 1614019)) (node (lf 1892455) (lf 1103503963892465676) (lf 1892455) (lf 1892455)) (node (lf 3408183) (lf 1044936278552674324) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1409359877) (lf 3342703) (lf 1409359877) (lf 1409359877)) (node (lf 57727649128487) (lf 1035937872303685672) (lf 57727649128487) (lf 57727649128487)) (node (lf 1654924) (lf 8486457142587358347328) (lf 1654924) (lf 1654924)) (node (lf 131407411994799) (lf 1103509462390210586) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1695889) (lf 1138740) (lf 1695889) (lf 1695889)) (node (lf 16040468655) (lf 864785692227010604) (lf 16040468655) (lf 16040468655)) (node (lf 66526963769431) (lf 123159530176596) (lf 66526963769431) (lf 66526963769431)) (node (lf 9187586568371679461560) (lf 138001058709546) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 14564139157) (lf 8264916049926136627228) (lf 14564139157) (lf 14564139157)) (node (lf 136902151184567) (lf 109956934729780) (lf 136902151184567) (lf 136902151184567)) (node (lf 6510338137) (lf 1103466580228128776) (lf 6510338137) (lf 6510338137)) (node (lf 3293467) (lf 693629111553441800) (lf 3293467) (lf 3293467))) (node (node (lf 999903581552459926) (lf 10469687324) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 13490495683) (lf 1008906378532274230) (lf 13490495683) (lf 13490495683)) (node (lf 16577847527) (lf 1103475377126588436) (lf 16577847527) (lf 16577847527)) (node (lf 3506497) (lf 972881979022753824) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11074183301) (lf 3219847) (lf 11074183301) (lf 11074183301)) (node (lf 129204227498147) (lf 1026940568519524392) (lf 129204227498147) (lf 129204227498147)) (node (lf 6510207049) (lf 123158187999296) (lf 6510207049) (lf 6510207049)) (node (lf 811059) (lf 134704670638112) (lf 811059) (lf 811059))) (node (node (lf 1812127763) (lf 1035933476740448320) (lf 1812127763) (lf 1812127763)) (node (lf 106114751766673) (lf 116559775957036) (lf 106114751766673) (lf 106114751766673)) (node (lf 16711885001) (lf 15033172054) (lf 16711885001) (lf 16711885001)) (node (lf 3187075) (lf 1103500667773452336) (lf 3187075) (lf 3187075))) (node (node (lf 85232590957989897477251082) (lf 1053928081825628188) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 35738356244511) (lf 126450683002932) (lf 35738356244511) (lf 35738356244511)) (node (lf 7181459523) (lf 1103489669972656136) (lf 7181459523) (lf 7181459523)) (node (lf 3211559) (lf 6051198665889813790732) (lf 3211559) (lf 3211559))) (node (node (lf 15235063971) (lf 819749693805658152) (lf 15235063971) (lf 15235063971)) (node (lf 13893181635) (lf 136351656640566) (lf 13893181635) (lf 13893181635)) (node (lf 13282196222757367775272) (lf 1130531059751780372) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3260753) (lf 882806693175001126) (lf 3260753) (lf 3260753)))) (node (node (node (lf 106507) (lf 1116978477548142603) (lf 106507) (lf 106507)) (node (lf 11068532859376786292772) (lf 819749693805723692) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14698569923) (lf 1026930672914841672) (lf 14698569923) (lf 14698569923)) (node (lf 1859763) (lf 138001058660388) (lf 1859763) (lf 1859763))) (node (node (lf 46732801122323) (lf 1117018059967332363) (lf 46732801122323) (lf 46732801122323)) (node (lf 11363716796102272647188) (lf 9150611975841031946284) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 122610245066907) (lf 126458467762266) (lf 122610245066907) (lf 122610245066907)) (node (lf 3211529) (lf 134706147819630) (lf 3211529) (lf 3211529))) (node (node (lf 51129237069845) (lf 900805692213379100) (lf 51129237069845) (lf 51129237069845)) (node (lf 35738356162593) (lf 15704342580) (lf 35738356162593) (lf 35738356162593)) (node (lf 59930430971973) (lf 1103466580496564236) (lf 59930430971973) (lf 59930430971973)) (node (lf 3440941) (lf 738667307118886924) (lf 3440941) (lf 3440941))) (node (node (lf 55528894275589) (lf 5771788328) (lf 55528894275589) (lf 55528894275589)) (node (lf 7047159881) (lf 1053958868151468090) (lf 7047159881) (lf 7047159881)) (node (lf 61030076801099) (lf 1103486372377247766) (lf 61030076801099) (lf 61030076801099)) (node (lf 3391835) (lf 1044936280431722544) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1204357) (lf 3457383) (lf 1204357) (lf 1204357)) (node (lf 88859811120685952352403462) (lf 136347495383080) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12175328513094792527882) (lf 1053968763756265530) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1957999) (lf 1130496975293464602) (lf 1957999) (lf 1957999))) (node (node (lf 11611119757) (lf 11543085067) (lf 11611119757) (lf 11611119757)) (node (lf 3288719399) (lf 8633895976193365557292) (lf 3288719399) (lf 3288719399)) (node (lf 1098995421161226388) (lf 1026937269984608340) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16577781943) (lf 138001058676774) (lf 16577781943) (lf 16577781943))) (node (node (lf 12282159251) (lf 1035913683047612444) (lf 12282159251) (lf 12282159251)) (node (lf 100617327796375) (lf 125351036928052) (lf 100617327796375) (lf 100617327796375)) (node (lf 52232909938767) (lf 134700107522068) (lf 52232909938767) (lf 52232909938767)) (node (lf 3277077) (lf 1103509466550960216) (lf 3277077) (lf 3277077))) (node (node (lf 2080595991) (lf 8486403079600620503068) (lf 2080595991) (lf 2080595991)) (node (lf 1663171) (lf 8265042165009354391606) (lf 1663171) (lf 1663171)) (node (lf 13208400242012188368994) (lf 1103512759985618956) (lf 13208400242012188368994) (lf 13208400242012188368994)) (node (lf 3391803) (lf 972878684648833046) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2483134469) (lf 3473779) (lf 2483134469) (lf 2483134469)) (node (lf 57727112224777) (lf 981901273039798312) (lf 57727112224777) (lf 57727112224777)) (node (lf 647243) (lf 1008911876090413120) (lf 647243) (lf 647243)) (node (lf 15973810352) (lf 137999715434528) (lf 15973810352) (lf 15973810352))) (node (node (lf 1433759) (lf 109955995090955) (lf 1433759) (lf 1433759)) (node (lf 12819226791) (lf 8633941012189639344172) (lf 12819226791) (lf 12819226791)) (node (lf 66526426865737) (lf 125358553464916) (lf 66526426865737) (lf 66526426865737)) (node (lf 1007707) (lf 1130514568553513002) (lf 1007707) (lf 1007707))) (node (node (lf 118759605059732) (lf 9150359765465805717532) (lf 118759605059732) (lf 118759605059732)) (node (lf 34638576115755) (lf 1117002666804314164) (lf 34638576115755) (lf 34638576115755)) (node (lf 6510288929) (lf 1103472077786349576) (lf 6510288929) (lf 6510288929)) (node (lf 3490077) (lf 828759097586614280) (lf 3490077) (lf 3490077))) (node (node (lf 1297089471455674396) (lf 8412724189696705167388) (lf 1297089471455674396) (lf 1297089471455674396)) (node (lf 125908377182403) (lf 8412697182392592056374) (lf 125908377182403) (lf 125908377182403)) (node (lf 1908841) (lf 134702523645972) (lf 1908841) (lf 1908841)) (node (lf 3195205) (lf 855785095276511268) (lf 3195205) (lf 3195205)))) (node (node (node (lf 188423) (lf 3441021) (lf 188423) (lf 188423)) (node (lf 1053936882281627786) (lf 1035951066443415592) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 184724396556360) (lf 126456722931776) (lf 184724396556360) (lf 184724396556360)) (node (lf 2056437) (lf 134705744511008) (lf 2056437) (lf 2056437))) (node (node (lf 10403094675) (lf 13422362635) (lf 10403094675) (lf 10403094675)) (node (lf 864788446912544912) (lf 1116987273641639980) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 52233044189211) (lf 15301640278) (lf 52233044189211) (lf 52233044189211)) (node (lf 3252619) (lf 1130534360165761072) (lf 3252619) (lf 3252619))) (node (node (lf 120407060603027) (lf 7084369465202851627036) (lf 120407060603027) (lf 120407060603027)) (node (lf 96111964126363120197550110) (lf 1026940568519524404) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15369789635) (lf 1103500665089097736) (lf 15369789635) (lf 15369789635)) (node (lf 3326247) (lf 828743704692031500) (lf 3326247) (lf 3326247))) (node (node (lf 12013887651) (lf 94563771711528) (lf 12013887651) (lf 12013887651)) (node (lf 13826064578) (lf 1008911876090232890) (lf 13826064578) (lf 13826064578)) (node (lf 16712016103) (lf 1130488178931875862) (lf 16712016103) (lf 16712016103)) (node (lf 3375445) (lf 1044936279760633894) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1155211) (lf 100059182333963) (lf 1155211) (lf 1155211)) (node (lf 97318390292645) (lf 954857684640104492) (lf 97318390292645) (lf 97318390292645)) (node (lf 51132995625029) (lf 8412697192288196706376) (lf 51132995625029) (lf 51132995625029)) (node (lf 991349) (lf 1103492970386636836) (lf 991349) (lf 991349))) (node (node (lf 10182981059645083369476) (lf 1117021358502264843) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 34638307680279) (lf 128654404042796) (lf 34638307680279) (lf 34638307680279)) (node (lf 1126021967331868826) (lf 8486529217773582450784) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3326217) (lf 1103500668712976446) (lf 3326217) (lf 3326217))) (node (node (lf 10478164982626875818004) (lf 1026906483658801180) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 106115691421873) (lf 954863182198292534) (lf 106115691421873) (lf 106115691421873)) (node (lf 107598678076773038304280644) (lf 1103472078054785036) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3211569) (lf 828753600296828940) (lf 3211569) (lf 3211569))) (node (node (lf 125905692565637) (lf 136347495333928) (lf 125905692565637) (lf 125905692565637)) (node (lf 12101532535098123517960) (lf 125351037157434) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 109412288176133265261609034) (lf 1130514567211335702) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3178845) (lf 1044939579503476798) (lf 3178845) (lf 3178845)))))) (node (node (node (node (node (lf 286725) (lf 3440993) (lf 999917876880851032) (lf 286725)) (node (lf 125355869642884) (lf 1008906378532012072) (lf 125355869642884) (lf 125355869642884)) (node (lf 14564270217) (lf 1026940568519524410) (lf 14564270217) (lf 14564270217)) (node (lf 131407411962027) (lf 1103509462121775126) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 9887652997285959254020) (lf 136347495235595) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 103915728511141) (lf 1035922479140732972) (lf 103915728511141) (lf 103915728511141)) (node (lf 102762974726248130400632852) (lf 9150593976835685220424) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2007269) (lf 1103509463061299236) (lf 2007269) (lf 2007269))) (node (node (lf 14295474325) (lf 774704900767809564) (lf 14295474325) (lf 14295474325)) (node (lf 11437512784544503578662) (lf 100061329932340) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6241869853) (lf 126458870415456) (lf 6241869853) (lf 6241869853)) (node (lf 3293453) (lf 1130514570298343492) (lf 3293453) (lf 3293453))) (node (node (lf 103914386186381) (lf 7822284264148849655836) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115624304816) (lf 1053942375476838454) (lf 106115624304816) (lf 106115624304816)) (node (lf 128108474425541) (lf 1130500272888872972) (lf 128108474425541) (lf 128108474425541)) (node (lf 3375413) (lf 738671705165398036) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1597579) (lf 3441003) (lf 1597579) (lf 1597579)) (node (lf 126456052375714) (lf 1053947873035026472) (lf 126456052375714) (lf 126456052375714)) (node (lf 14698504387) (lf 900825484362317888) (lf 14698504387) (lf 14698504387)) (node (lf 13503516619794991923246) (lf 1130507970409906202) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 385055) (lf 109955995041803) (lf 385055) (lf 385055)) (node (lf 7449468971) (lf 94563771826220) (lf 7449468971) (lf 7449468971)) (node (lf 12618104422856315822162) (lf 8265123246295321624660) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 1693419988264583256) (lf 1103503965637296166) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 12416376981) (lf 6715389547731715719196) (lf 12416376981) (lf 12416376981)) (node (lf 7010591510958326464662) (lf 981890277923356724) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123160269373646) (lf 138004682154094) (lf 123160269373646) (lf 123160269373646)) (node (lf 3277079) (lf 1130534363252768862) (lf 3277079) (lf 3277079))) (node (node (lf 6375858207) (lf 8486457122796149047324) (lf 6375858207) (lf 6375858207)) (node (lf 55530236715075) (lf 8043735279319965663286) (lf 55530236715075) (lf 55530236715075)) (node (lf 16040927463) (lf 1130488178797658132) (lf 16040927463) (lf 16040927463)) (node (lf 3244351) (lf 855768595756744730) (lf 3244351) (lf 3244351)))) (node (node (node (lf 9463472261) (lf 3408249) (lf 9463472261) (lf 9463472261)) (node (lf 58827026571307) (lf 1117009263874179112) (lf 58827026571307) (lf 58827026571307)) (node (lf 7449862223) (lf 8412697187890150195264) (lf 7449862223) (lf 7449862223)) (node (lf 974947) (lf 138000520839200) (lf 974947) (lf 974947))) (node (node (lf 11879456909) (lf 123154631229498) (lf 11879456909) (lf 11879456909)) (node (lf 35737416605737) (lf 9150485875051465343020) (lf 35737416605737) (lf 35737416605737)) (node (lf 15101272277) (lf 1026940568519524438) (lf 15101272277) (lf 15101272277)) (node (lf 1007709) (lf 1103509463463952426) (lf 1007709) (lf 1007709))) (node (node (lf 50029859676187) (lf 900805692213329948) (lf 50029859676187) (lf 50029859676187)) (node (lf 12953559213) (lf 1026937269984591924) (lf 12953559213) (lf 12953559213)) (node (lf 15101313240) (lf 1130496974085505032) (lf 15101313240) (lf 15101313240)) (node (lf 3277089) (lf 7969876220142187741192) (lf 3277089) (lf 3277089))) (node (node (lf 2617548835) (lf 8634103132980131954716) (lf 2617548835) (lf 2617548835)) (node (lf 117111478853765) (lf 9150593966940080570422) (lf 117111478853765) (lf 117111478853765)) (node (lf 66527500754985) (lf 1103492969312894996) (lf 66527500754985) (lf 66527500754985)) (node (lf 3162443) (lf 1071957877390688292) (lf 3162443) (lf 3162443)))) (node (node (node (lf 9740205152082650513412) (lf 774704900767711243) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 59926672416811) (lf 1117018059967332392) (lf 59926672416811) (lf 59926672416811)) (node (lf 6107619411) (lf 8265096218100487585864) (lf 6107619411) (lf 6107619411)) (node (lf 2023651) (lf 1130494776941264932) (lf 2023651) (lf 2023651))) (node (node (lf 14161207443) (lf 704523) (lf 14161207443) (lf 14161207443)) (node (lf 3959873587) (lf 119858310889516) (lf 3959873587) (lf 3959873587)) (node (lf 52232909905947) (lf 8412724223781565628506) (lf 52232909905947) (lf 52232909905947)) (node (lf 3326211) (lf 138002266783818) (lf 3326211) (lf 3326211))) (node (node (lf 981870491076804746) (lf 8264961085922410414108) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 864796144030826654) (lf 1035951066443415604) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15772442819) (lf 1130531058946473992) (lf 15772442819) (lf 15772442819)) (node (lf 3195179) (lf 8191020978444014092300) (lf 3195179) (lf 3195179))) (node (node (lf 55528894275619) (lf 1116987273641295912) (lf 55528894275619) (lf 55528894275619)) (node (lf 1646665) (lf 954873077803057210) (lf 1646665) (lf 1646665)) (node (lf 136904835899593) (lf 1103473178237517846) (lf 136904835899593) (lf 136904835899593)) (node (lf 3539285) (lf 972878685991010346) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 155659) (lf 3391845) (lf 8191327254005001420868) (lf 155659)) (node (lf 56628003282983) (lf 1116992771199516712) (lf 56628003282983) (lf 56628003282983)) (node (lf 128106595131529) (lf 1035951066443415610) (lf 128106595131529) (lf 128106595131529)) (node (lf 1126030764498763946) (lf 134700509429786) (lf 1126030764498763946) (lf 1126030764498763946))) (node (node (lf 9731940485) (lf 819749693805658123) (lf 9731940485) (lf 9731940485)) (node (lf 846773498580123812) (lf 7084369473998944649260) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 119311307530437) (lf 125357748158536) (lf 119311307530437) (lf 119311307530437)) (node (lf 8121147479) (lf 1103475378334548006) (lf 8121147479) (lf 8121147479))) (node (node (lf 1237015) (lf 864776894657396764) (lf 1237015) (lf 1237015)) (node (lf 101717107957911) (lf 1116992771199516724) (lf 101717107957911) (lf 101717107957911)) (node (lf 12839366271999406669852) (lf 9150621013826612281444) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 3244303) (lf 1103500669518282826) (lf 3244303) (lf 3244303))) (node (node (lf 846763051944411276) (lf 8412580074508629049372) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 5033730115) (lf 7822284278442500816950) (lf 5033730115) (lf 5033730115)) (node (lf 9003056068993060733092) (lf 1103489670241091596) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3506485) (lf 828753600833699860) (lf 3506485) (lf 3506485)))) (node (node (node (lf 873787397950750852) (lf 3244399) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 22542605918217) (lf 981894675969933352) (lf 22542605918217) (lf 22542605918217)) (node (lf 13624713357) (lf 954868679890862144) (lf 13624713357) (lf 13624713357)) (node (lf 16040911055) (lf 1103500666297057306) (lf 16040911055) (lf 16040911055))) (node (node (lf 1187979) (lf 136347495333899) (lf 1187979) (lf 1187979)) (node (lf 11879702699) (lf 1116987273641410604) (lf 11879702699) (lf 11879702699)) (node (lf 48934106603593) (lf 8486511196778003169364) (lf 48934106603593) (lf 48934106603593)) (node (lf 1121531563521933528) (lf 1130534359494672422) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 14564139159) (lf 7822194192156302082076) (lf 14564139159) (lf 14564139159)) (node (lf 9076653869361651826838) (lf 1053947873035026484) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123160269275294) (lf 1130484879457419272) (lf 123160269275294) (lf 123160269275294)) (node (lf 3195163) (lf 630578716770140168) (lf 3195163) (lf 3195163))) (node (node (lf 12819095703) (lf 1008892084881113116) (lf 12819095703) (lf 12819095703)) (node (lf 11953940559313576148996) (lf 8634031089679745056822) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15638257831) (lf 1130493676355878932) (lf 15638257831) (lf 15638257831)) (node (lf 3375425) (lf 101166210138144) (lf 3375425) (lf 3375425)))) (node (node (node (lf 10000375941) (lf 3506553) (lf 10000375941) (lf 10000375941)) (node (lf 90068884478223274941366282) (lf 136347495612456) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1827023) (lf 8486511185782886891584) (lf 1827023) (lf 1827023)) (node (lf 1007699) (lf 138001460477984) (lf 1007699) (lf 1007699))) (node (node (lf 1543675923) (lf 136347495383051) (lf 1543675923) (lf 1543675923)) (node (lf 1369129474381430824) (lf 8412670155297269645356) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 136904298930377) (lf 1026943867054456918) (lf 136904298930377) (lf 136904298930377)) (node (lf 2007229) (lf 138001058758704) (lf 2007229) (lf 2007229))) (node (node (lf 50031738707987) (lf 1008892084880834588) (lf 50031738707987) (lf 50031738707987)) (node (lf 1564735) (lf 119852807929908) (lf 1564735) (lf 1564735)) (node (lf 7181475939) (lf 138001058430984) (lf 7181475939) (lf 7181475939)) (node (lf 3195173) (lf 5534689831825006821388) (lf 3195173) (lf 3195173))) (node (node (lf 11208532131) (lf 128653330300956) (lf 11208532131) (lf 11208532131)) (node (lf 15369543813) (lf 125356540198966) (lf 15369543813) (lf 15369543813)) (node (lf 57731139051561) (lf 1103503964429336596) (lf 57731139051561) (lf 57731139051561)) (node (lf 3178833) (lf 828755801064947750) (lf 3178833) (lf 3178833)))) (node (node (node (lf 13490069641) (lf 1026906483658555403) (lf 13490069641) (lf 13490069641)) (node (lf 59926672416781) (lf 1117021358502264872) (lf 59926672416781) (lf 59926672416781)) (node (lf 14698586323) (lf 116561655005256) (lf 14698586323) (lf 14698586323)) (node (lf 2056403) (lf 1130500274499485732) (lf 2056403) (lf 2056403))) (node (node (lf 1220629) (lf 14630469643) (lf 1220629) (lf 1220629)) (node (lf 100067571941522) (lf 9150593961442522431532) (lf 100067571941522) (lf 100067571941522)) (node (lf 104576584825608357357961242) (lf 8634103167064992415834) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3547567) (lf 138003608961118) (lf 3547567) (lf 3547567))) (node (node (lf 18143888236557) (lf 9150404801462079504412) (lf 18143888236557) (lf 18143888236557)) (node (lf 864796144030826654) (lf 1117018059967332404) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 59930162520133) (lf 1130484879725854732) (lf 59930162520133) (lf 59930162520133)) (node (lf 3326251) (lf 6125012663782550487052) (lf 3326251) (lf 3326251))) (node (node (lf 55528894308389) (lf 105557411659816) (lf 55528894308389) (lf 55528894308389)) (node (lf 57730333745221) (lf 1008922871206674490) (lf 57730333745221) (lf 57730333745221)) (node (lf 61030211084331) (lf 1130500273559961622) (lf 61030211084331) (lf 61030211084331)) (node (lf 3490135) (lf 855785096081817648) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 548899) (lf 3539301) (lf 548899) (lf 548899)) (node (lf 88859811084653856798556166) (lf 123151745237032) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 58829979639883) (lf 1053967664244621370) (lf 58829979639883) (lf 58829979639883)) (node (lf 7315742821) (lf 1103473178505953306) (lf 7315742821) (lf 7315742821))) (node (node (lf 95118293049477) (lf 1026915279751708683) (lf 95118293049477) (lf 95118293049477)) (node (lf 846773498580074636) (lf 8264961094718503436332) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1098997070630109380) (lf 136352864600136) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 7986667575) (lf 101166210785318) (lf 7986667575) (lf 7986667575))) (node (node (lf 10256777044239291965446) (lf 981870486713860124) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 135802102669479) (lf 5771837492) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332690034719) (lf 128658296356966) (lf 53332690034719) (lf 53332690034719)) (node (lf 3178773) (lf 1130534361910591562) (lf 3178773) (lf 3178773))) (node (node (lf 2214846487) (lf 7822320292945868685340) (lf 2214846487) (lf 2214846487)) (node (lf 13624713411) (lf 105565330604086) (lf 13624713411) (lf 13624713411)) (node (lf 61029942616103) (lf 1130525561656688652) (lf 61029942616103) (lf 61029942616103)) (node (lf 3424567) (lf 828747003898052630) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2483101701) (lf 3482023) (lf 2483101701) (lf 2483101701)) (node (lf 57727112241161) (lf 1117002666804314152) (lf 57727112241161) (lf 57727112241161)) (node (lf 13557596300) (lf 8634031095177303195712) (lf 13557596300) (lf 13557596300)) (node (lf 1076488969238724782) (lf 1130531060154433562) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1302667) (lf 864791188308672523) (lf 1302667) (lf 1302667)) (node (lf 11745452199) (lf 8265006130714777223212) (lf 11745452199) (lf 11745452199)) (node (lf 66526426882121) (lf 8486529211176512684116) (lf 66526426882121) (lf 66526426882121)) (node (lf 1121530463204868280) (lf 1130507971483648042) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 14564139145) (lf 8412490002516081475612) (lf 14564139145) (lf 14564139145)) (node (lf 16711622839) (lf 981894675969933364) (lf 16711622839) (lf 16711622839)) (node (lf 53332690018337) (lf 1130488177992351752) (lf 53332690018337) (lf 53332690018337)) (node (lf 3375389) (lf 828752500516749320) (lf 3375389) (lf 3375389))) (node (node (lf 35736342749213) (lf 8265123215508996046876) (lf 35736342749213) (lf 35736342749213)) (node (lf 125907571876035) (lf 1026920777310191670) (lf 125907571876035) (lf 125907571876035)) (node (lf 16040911015) (lf 1130496974890811412) (lf 16040911015) (lf 16040911015)) (node (lf 3522881) (lf 999903577189629984) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13221666949) (lf 3375485) (lf 13221666949) (lf 13221666949)) (node (lf 783720904639398026) (lf 1117012562409111592) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 184724396556360) (lf 8634103152771341254720) (lf 184724396556360) (lf 184724396556360)) (node (lf 679987) (lf 138003205521440) (lf 679987) (lf 679987))) (node (node (lf 3422740499) (lf 1053947873035026439) (lf 3422740499) (lf 3422740499)) (node (lf 12953460909) (lf 1008900880974135340) (lf 12953460909) (lf 12953460909)) (node (lf 1117015867454554312) (lf 1035953265466703958) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3195139) (lf 1130522265537675312) (lf 3195139) (lf 3195139))) (node (node (lf 85232590957989897410068490) (lf 1116978477548339228) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 35738356211759) (lf 136347495612468) (lf 35738356211759) (lf 35738356211759)) (node (lf 7181459491) (lf 1130511267736879112) (lf 7181459491) (lf 7181459491)) (node (lf 3227943) (lf 6124985642184786214924) (lf 3227943) (lf 3227943))) (node (node (lf 11476983971) (lf 94561892663336) (lf 11476983971) (lf 11476983971)) (node (lf 15503794371) (lf 900825483422728250) (lf 15503794371) (lf 15503794371)) (node (lf 15638257893) (lf 1103512760522489876) (lf 15638257893) (lf 15638257893)) (node (lf 3293521) (lf 909828290939273254) (lf 3293521) (lf 3293521)))) (node (node (node (lf 221195) (lf 10469212171) (lf 221195) (lf 221195)) (node (lf 11068532859376786292748) (lf 94561892728876) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 14698569875) (lf 1117002666804428872) (lf 14698569875) (lf 14698569875)) (node (lf 1728691) (lf 1103486373316771876) (lf 1728691) (lf 1728691))) (node (node (lf 46732801187861) (lf 15301640199) (lf 46732801187861) (lf 46732801187861)) (node (lf 1387172460461588500) (lf 125355869110316) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 122610245001371) (lf 9150639022727563657306) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227913) (lf 138004682702958) (lf 3227913) (lf 3227913))) (node (node (lf 18143888187405) (lf 954848888547131420) (lf 18143888187405) (lf 18143888187405)) (node (lf 175926223028272) (lf 16643981364) (lf 175926223028272) (lf 175926223028272)) (node (lf 59930430971941) (lf 1130488178260787212) (lf 59930430971941) (lf 59930430971941)) (node (lf 3457325) (lf 747674506507845644) (lf 3457325) (lf 3457325))) (node (node (lf 88253503491431971867082756) (lf 119852807651368) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5973286921) (lf 1117009263874179130) (lf 5973286921) (lf 5973286921)) (node (lf 61030076801067) (lf 1130507970141470742) (lf 61030076801067) (lf 61030076801067)) (node (lf 3440987) (lf 7969849220534656024624) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1335429) (lf 3539303) (lf 1335429) (lf 1335429)) (node (lf 127005875298467) (lf 475176) (lf 127005875298467) (lf 127005875298467)) (node (lf 12175328519692063694858) (lf 15435874362) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 61030076833871) (lf 1130500273828397082) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 6346382602072256233604) (lf 100059182432267) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4228259887) (lf 100067101294636) (lf 4228259887) (lf 4228259887)) (node (lf 1098997070629994644) (lf 1035944469373567060) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 136356019617974) (lf 1130507971215212582) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 12282224791) (lf 1053928081825529884) (lf 12282224791) (lf 12282224791)) (node (lf 105015642742935) (lf 475188) (lf 105015642742935) (lf 105015642742935)) (node (lf 12913153249393756454942) (lf 137999045009434) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3326229) (lf 1044953869060997208) (lf 3326229) (lf 3326229))) (node (node (lf 4228112411) (lf 109961632350236) (lf 4228112411) (lf 4228112411)) (node (lf 1728707) (lf 8633977046484216512566) (lf 1728707) (lf 1728707)) (node (lf 108203214782563847118798886) (lf 1130534357749841932) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3440955) (lf 999900282413105174) (lf 3440955) (lf 3440955)))) (node (node (node (lf 4630618117) (lf 3506547) (lf 4630618117) (lf 4630618117)) (node (lf 57727649128457) (lf 1008922871206674472) (lf 57727649128457) (lf 57727649128457)) (node (lf 778319) (lf 1026926274868330560) (lf 778319) (lf 778319)) (node (lf 1949872) (lf 134701314785312) (lf 1949872) (lf 1949872))) (node (node (lf 1695903) (lf 116553870163975) (lf 1695903) (lf 1695903)) (node (lf 16040452263) (lf 105564659515436) (lf 16040452263) (lf 16040452263)) (node (lf 66526963769417) (lf 126458065109076) (lf 66526963769417) (lf 66526963769417)) (node (lf 1007675) (lf 1103500667370799146) (lf 1007675) (lf 1007675))) (node (node (lf 972878684649324680) (lf 94568469331996) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 34638576050203) (lf 13422362676) (lf 34638576050203) (lf 34638576050203)) (node (lf 12986944728738600517664) (lf 1130493675550572552) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3522845) (lf 855785093397463048) (lf 3522845) (lf 3522845))) (node (node (lf 10625756967207516225564) (lf 8486511165991677591580) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 14295834821) (lf 9150566945342316298294) (lf 14295834821) (lf 14295834821)) (node (lf 66527500755045) (lf 138001058529300) (lf 66527500755045) (lf 66527500755045)) (node (lf 3227973) (lf 882806693040783396) (lf 3227973) (lf 3227973)))) (node (node (node (lf 319495) (lf 3473789) (lf 319495) (lf 319495)) (node (lf 1053937981793255562) (lf 1117015860944044072) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 22549364808) (lf 128655746220096) (lf 22549364808) (lf 22549364808)) (node (lf 2007267) (lf 138004279394336) (lf 2007267) (lf 2007267))) (node (node (lf 12013707411) (lf 116554004594699) (lf 12013707411) (lf 12013707411)) (node (lf 1466419) (lf 11543429164) (lf 1466419) (lf 1466419)) (node (lf 51133398278219) (lf 15435874390) (lf 51133398278219) (lf 51133398278219)) (node (lf 3260675) (lf 134702926594110) (lf 3260675) (lf 3260675))) (node (node (lf 120407194820755) (lf 7379517370382741323804) (lf 120407194820755) (lf 120407194820755)) (node (lf 11732417495893935505438) (lf 1035947767908483124) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 15369789603) (lf 1130522262853320712) (lf 15369789603) (lf 15369789603)) (node (lf 3408169) (lf 7010429357724455305228) (lf 3408169) (lf 3408169))) (node (node (lf 15235113123) (lf 1008900880973791272) (lf 15235113123) (lf 15235113123)) (node (lf 126457663258818) (lf 1026926274868150330) (lf 126457663258818) (lf 126457663258818)) (node (lf 15638257865) (lf 134700240994326) (lf 15638257865) (lf 15638257865)) (node (lf 3391829) (lf 1071957877524906022) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1269899) (lf 123151745089547) (lf 1269899) (lf 1269899)) (node (lf 103915728511147) (lf 94563771777068) (lf 103915728511147) (lf 103915728511147)) (node (lf 46734814781461) (lf 8634058121173113978952) (lf 46734814781461) (lf 46734814781461)) (node (lf 958565) (lf 1130514568150859812) (lf 958565) (lf 958565))) (node (node (lf 10537312403) (lf 15704342535) (lf 10537312403) (lf 10537312403)) (node (lf 30239992635415) (lf 136350985551916) (lf 30239992635415) (lf 30239992635415)) (node (lf 1126021967331803290) (lf 8634103170363527299168) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3178765) (lf 1130522266477199422) (lf 3178765) (lf 3178765))) (node (node (lf 10478164982626875817996) (lf 1053928081825677340) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 106115691389105) (lf 100061329965110) (lf 106115691389105) (lf 106115691389105)) (node (lf 107598678076773038304280612) (lf 1103473177566429196) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3244337) (lf 8191264172823892541452) (lf 3244337) (lf 3244337))) (node (node (lf 94569074278532) (lf 426024) (lf 94569074278532) (lf 94569074278532)) (node (lf 14564270277) (lf 128649974693946) (lf 14564270277) (lf 14564270277)) (node (lf 109412288176133265261609002) (lf 1103500666028621846) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3277151) (lf 1071961177267748926) (lf 3277151) (lf 3277151)))))))
set_option maxRecDepth 524288 in
private def p42256 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44be36a912d8e8206f288ec0d500ba4472866c6cd219944ae1b680c306e610ec894c1bb224f02b4892d0e70e81448e361912180fe059286ed0dd02de01f46cf510d86e20acc1c546ada21a1ab476e837f06da446e05882dca2331b5437980628d5b440476686ad04c63a341328d9f00a201f414d910d0d86398c87b91191ad6446c0b5809f0162435c0b282f906260c4471c8e0d1d5e0354888c1cb2221446e02d90f7053601e488d81b3035e06ac7938e0d1c72431488fc0d5015a4476385870d0e1e1b5436c86dd0e821cbc39281bd02a6144c089511b85360dc41b6831106e64454757511980a201f436680c503fe027c01481310316445e0d590bea21b1ab48808ecd0d9a02cc05c80bd05320af41598eaf1dba098c1328e8d1b3e014404f816b221a0da41b98e63222a35ac0ff8131005242fc0c55115846643dc0dd87470dc21e04167510d816602e48808ecd0d5a0acc76e82631d1a09946cf8051013e0af475781cb053202f417c8313221a3832889c05f042a1d4c36a86f321ee44440028062a21b01440ff8029217e38e40ce80d5221a44440988d6aa223017c1198111042a443e39388310eb14436366818aa217044403191078e422b8e42986f291271d0c38cc8550e311ab68838ef706fe3b7444989e90d5a0804746822d1d5e2b8c1888370a20f224c571836c9127441c4494ae393d21ab415e82b31d5e3b7411682011d19224e3618895112643e48808ecd0d8202c40d981af03563c9c7068e3901aa2b8c860510990ca20e2883c6c30d8206cc0d58f271c72441627490c0a2070dfc77b51018d8243ee04090faa187033406a90c2a087020c82150ff8dca1d6a412c85b104943f63ad80ad0dca1c4a876c6c321d943ee15c825aa1f343dc73142018402007c10350f783261b0c0ca81971c72383487ac07f21d943ce0e58214a1e314b479350ef8a623c9a1b5c36b1c1943b60718168a1d70b24874c0ad0ef6439e429870aa1cb1b0c36082c90ef61b5438580ad087a4302571ce391cc6437486280770d861b042748ae31552092c871c1530e5e438636c90df8e1a02b286ec16b02da05bc6ec8d9f21b3013c04f50c58d861b0422190c1a0be3c5a356c6ad21ae436415e82b31d5e3b744f482331ad643148608070a1b31ab41b48371036606ac86c8d6b13d23bdc1bf8edd046608e475790db8de23a3286ccef71cc638e479386cd026e04c479085431bb2062c29b816d1269435e05880b306e142de15e86f1839e088a356c6f10cca197435683370d611ab637890b70d5a3bda86ac2bd21a7073c11246f18c761bc457f50cf8d9a433a378c6f121a31a3c56f50cf80e204dc05890cd81660324865c38b06d94316336865d009601342c846f1a16e12ac2de86c115fa1a8c42286f11032175c57d85530b3942de332865d1e4242dc86090c50d5e3ca41fa8ac6a18b178c86250c9872a0f82863c021005a07fa862d0b715fd430e85f8e38a1831794860485790ae1b2a860c66d0cba0f042c550b786d642da85fc6c3217701fc0b450b7a1663c8433686651c1a42dc79485bb0d8642ec2508f27036642f62278530a1772b6c2e389dca16f349c36085bd15fa42dc56485db15f6154c34686a52173211437888190b3942de79084b715bd42d62278540a1670c4477b436b86263bda1b4c36b017a0da2858c6c1058218dc05f836c8f331a241df84968ddf1bbc3cc46e986861e6c3ce86f10dd21e1c422879505e21a941188306a10342043cd50af83b2076c33c50ad8d0a0ce435946ed8dda213a855c6890da142a60498438a14f0e9421c50a58d1a171435150a381de04ea83cd0790f354286423878990b61e22375c8490dd61ecc1bb509f8daa1f3c22c509d8d26129a84dc685066e1aca846c1b3211a0db284cc69b0d0a0cd435950778d0a41da84bc1d5005d425637887aea1271bc43d78378a1230de4184908f8f5e1e4e4328792a11b0304297508b89aa41d2844c1b906f1421e083818aa10b12d456c50838f160de437587b2a10321943c3507f85e6412636590490f151a9e33e86a6a0fb0b8410883068fc3212c3f047f38fe6219439b507b90ca1fca83cc865108941de2ee86aea0eb1a142f486ae8fd321943f4507390961e2a838c2db05a6030a837c66d0cbe40b2836c2b904ad41ae1e58430a0d30eb400c87bb10a61b4a833c42b08614196424884b100d418e343858aa0c31a0425784630909417e0418449073a10b282ec2cb20b71d4c429877aa0b302c405a8528a0af113c0d88528a0ab0d1c368505390621c9a828c3df209f168c2d58678a09b02ec017504b8d962044824c84b10b907560e981d50cf1411e22483dca08b020c3608d632087112c21650418c76190c15a903f88a6030a81ec43d08b51ade34286b6a0771b046105039819201c281bc40f00e140d642987ce8a57356c2748d628a4f14ac05f8526a06719bc330903186961b42817c66f0cc240b61a486d0a05713b436587f32053219442b50278576096a812c1d704ad408e33e86a50afe4086423880f90b6203a80fc66f0cc21b4280ec6770cd206a40d5832aa03719f42e884bf0d51406633e86910d4d11ce2388473005d405e35f82e706a20d0280ac5030d7a144c23384ec9853405425a84b71851405661384bf1879404e8098b9b097e2ed2809c4b5096e2e72351c67d0d45) (q (ReplayFast.packedGroup 6 0x366e49f80bf016202dc790813121b2366c8c5816f1c8234ec2d489e9047e397a8c5ce191a6e16a44f4823f1c6d366e6c08d2b0b5227a411f8d9aa1b302c405b90d89e431b0c3608ae5013e0084029842d08612b965728f211ade05b46bb4f2182ee05bc6d34ae59b5638440b98d7a90f31b3432e866f23160b048dd91bd026e04c424c91bf237206ac0c5893f069e1b0c35c8879045a47045728aaf1512052c4e9c683232921e6880887913b63c844e980f71b6d470633e86c30d7208b45588ae71516052c8ca51bf86720cdc1b451bda3160b048dc82c10d8202fc31b89e9046608d42d38d669e430b0414e805f0d82072c790843b0c6e165482e9168a377462c160819323730dc4199836ca36f394c0cb8dfca32b0b8c8ca51b5a31237740ca8de0a367064c7228195032e38748768deca363044406a80cf1b4d46be12791ad815a44c43b3519b90a61d928c5c36b069e27a4558822d046a466c54f836905ce0ce457f8a8b0cfa1a448c551ab90a21a928cdc6c115fa2ac416186b9066e2bfc545867d05c60bc43c887870c7a1ee4432881710a21e6c35283410c8e1a342f78afb0afe175c57b46dd8d861b0482f8ebc8dab017c15080ad0e1e1b743ab870b0daa1dec8cd51a981020ae4360825b04be09840e28f20a337466c87951a790861d5a8d2c1111bd9468e11682331a7d468613582651cd5467e3a2919d90861bda8c3c05f0466461a8cdc2f906d20dcc1675199a0be3a828cbc05d015a453c08c519585e242041a1519390ca1e6a8c8c3970871463e05f8370a31b1a0c8c5c2f121421a928c4c197033a38423bec7670efa0b2a8c3c03500c5461642a8700a1d343a4165518385f243ca8c0c6c30d824562814c6590d9640a441c51098afe1964884880ca2ff014404f517d90aa1d9a8a6d14d0ead45ee02f9168a2f3113c8b25177832a05bc8bac0ad011245ce38588530dfd45c603e8047013d45be092818aa2db1c3c056516b838a097a8b4c1cb042d459e36686710cca0cb41c58368a2cb1b0c29851638052097a8b0c2b904bd457e36186c1088a457682f8ed2a1db01fc876515b8e4a04428acd05f1c59455e06a86e0a2ab018c00281108efb21543be5153a29e02b2370c6e1015945464218724a29f1c948a6c8430e1d1b863708710a29702b438982cd0dcb1b943c15149a29238cc0d28ddca29306740d08e04a28f17e46fe514580ee01e470e514380a207fa8a0c8530e41447e02e911ea27f017401b913380c6445605690e7a1ce1bca77bc2bd0622088a399c8310e651b6636680b121951ab6360911486d71b3436086ad0db201f41b590b3057a3bdc147911583ae097a77bd0b321f23bda889c3730375440e0f78ccea1f30dfc1888368a1670dac74686d922663abc859822f046235ac794804721ef102403850b3a1f242ca878c2f906e644fa859c36b1d1a3abc0e3805f0db201f489986ad21663b7415982811d9a01e415190f106e20be410a875710861c3c061843b015943c635686d905023b34151807900be06cc79390c5015a1c3c36e875721e60be48818368a1cb1d64370c6e10e4e0442859c36b1d1a3abc0e386d900fa1ab413086cd0d820b0c14782b904be00a488b8e3900ee3c8415c86d900fa44cc21d90c5018606cc7934f21853a017c05690eb0e1e0dcc36e83690eae0be410a436b8db21ab4130828305123b3476e807905360dac0c981b3035e06ac7938e0d1c72398c862805d015a1c3c36e875721663abc79090eb21e6438e1b982f906d13c861198d6b1dee438c88e436b8db21ab41448edd05063b3414d807904c23c840b591231c72444c1b582bd06e20db418f83731c1a01740ce90e486d7398c36c86ad05123b748788d6b05063b34757805f22260a6c03c826121ee0dac1b4837321c92b8e5718752a1e33c840b5912321e238e2889cf2102d6448c71c86d90d5a0a2476e90b31d5e08cc6b590f19dee438e0988e6302da3762859c2bd039e42cc11150c3833a0442790ce630d8643dc87180c1057a3abc02f91131ad6445417c8ef7062604dc7068f212186044439086d50e8206f4299853721e1445687182bd1d5e017c06086d90d5a0a2476e90f705063b3414d80790d860da41b981bb0e821b5438580ad218a43ba889c6d90d5a0a0c76690e3057a3abc1448edd05360dac1b4837322290dae36c86ad05123b7411982831d9a072c14d82f922260daa89fc2c920b6085289dc8530ea5438e36c86ad05121b341b8836d1b3f0ccc1c546d98db202dc89f46d99b3e1ab489c8e63056601d4366913b1d9a438c89f81b3035e06ac7938e0d1c7206340b780d500ba431487b86c1223a02b41518eaf04460be408887230db21cbc0a8824b139d44fe3569139056644fa871c6ad22720acc871913fa2060db2871cd9f0d5a398c01491171c7205bc89d8ecd0d9a0a540e78eaf0546017c01690f700ea1b0c36080bf036606bc2168f271c1a3c5c86280d509d2438a89ec8550e5d44ee6cf86ad2272398c87b82b300ea098436186c104fa097c7468029005a00f488b8e3902de021c37f86d50e5a44ec1b680bf036606bc2168f271c1a3c5c06a84e902a544ee356910322731b343608293052e020415c9134a2671ab436686c1015e02c4059836d05aa44cc1499137852e44d60e8825ea2670254356513190aa1c32356c6ad1ded) (ReplayFast.packedGroup 6 0x20b4194812723a946263b688010e0d20b602d82b1231201943798853105a18e471c82ad0882188a8c4c033006e35dc8bfce15224f031c14482dc965f38c436184a11c6625562a485268ecb016c0db8da7040e0be48ef823d046e388c70a8e1900aa073c18a831103fe37747138261051209f48c48d771c3a451401982a500ca1bcc42987210eca1ab60888013049d06de71182071c2206dc0cc91b50626389a0dbc1b71c3e1b34077818b1c46081c199895515ca40ec70a80c700fa0be48938e2722fe0c541588ddd0d5a0b7402e91b11c3a45141308727054a07244188b2ea2ff081c711833323be38648ea822f025634da893c1b71c3e1b34077818b1c46081c199895515ca40ec70a80c705f20c4418982b31c32377416e805f038e46c413082810e4e38748a2883105462cbe3b5824e92ab1b044e741b78d9a03bc0c58e11040e388c19991df0d721b040db8955132625fc1ba89d31c4e08b41888e18836f384407782071c460ccc17c865d0d8219bc572917f09322cbc1ba81b9036e389c18883131c32377409d805f2362011c062872100e2214c1f387cf08bd2cbe8938b2ea2ff03bc5728e11040e388c17c91df025e04dc6ee91b51a6e01748d8823904661c8470a8e1910a6014418881cf0ef6389c0ff829f06ea0984166512781ee30da81dc07d018e0a248bf4ecf90921eca374c1d7056e097a103c6cd2356081c0c586c1139e1b0c67c8da70cba19bc5ba80f7198612642638d0b0a4e449c2898e328a3b14cc2934207a3be1ba481d91ab239e1b045e990ed0d9a47445f1834f070e1b0428e82071bd247c48ff8de4840f43b428e8ecf016201fc36691d117c60d3c1c386c30d82084468b920702ce06441038de523fa08bc0238d32840f43b436691d117c60d3c1c383850cba19b4360805105120ce48f582070bae162c1e08e090ba23252903c0b121da368c03f86c1003a05648fe89cf02ee35cc144809e9d9f43b428e807f0d9a47445f1834f070e1b0c3608165217e0644014801d018e48146f482111a2e3b3c8fec6c11bca2dd411781ef046234cc6898e090bb601c228ec6cd23a22f8c1a783870602147485f802923fa48161588222a3fb1b045ba8ecf23fa399a901c6a511ff1b2c423885b10b11476180807f0d9a1b0c36080bd0a3a06444e781670052088c6d981771b0114760d680b1017a0c0403f86cd23a22f8c1a783870cba1b0c33686c10a3a273c0b38029003a088c04f8db30512399c5ba81ef01ee344c66183cb0b21147618086c111fe24048e8819902d6480c6d98ea9019e06ec28e874522a2044a901c30105ce1b348e88be3069e0e1c16183850cba19b436091f116ea1a0c90191d703d20bc43c6833923d620dc3b082410b7a17342c68d12a407474416b8be2a40320dc3b051cf8dd247445f1834f23be1b3436091cf070e38448768de1060239048f88e3d23ff2dd48fec1e905ae2bf28fdc0ad21cf439c03251f9803a011c8fbc19102cd46ae37486c3235601fc06e8167217e06b48fb51278d82338a28ec6c30d820d6c67c85130a3a449c0df51f78d9a47445f1834f070a1b0c3608107067204d42a18cf91986346c6718d0b0962144c78d51f5894214dc66851ab8dd247445f1834f0d9a0e1c374834f23a22f8c8fa8d3723e637740778e2306721b045e98d1f20761ba48ef86c105ce0c141808b751a36386417991f10f2238543dc823d235547d63668131070947ce366812707091bb637687e4a3e30ac437851efa0ca14fa374c6e920751fd636680bd01621fd416e51ed86fe0da2374c6c10dd22f4a767c07f0d8605a40b286cd0052007406e87f503fd348629b84a10a22150c66847f5851206423d7c5af04511e5e42d87f48dd30b9c8ef86b90d821e5c68d867d0d221ba45ba479785ce1b045ba86830d821e5c62f91df0d720d0c3cd88650f0e0ce47708e2303560dc415e82b316ea3a74767822d05e11e5e8ef865d0cda1ae4360837306d234848e782e706861e6c3cf886510961e1c3d788450f2e47a48f58b7505e2078c0f78d130bc616328f5c6c11a3547a634886a5060e08d41bb51e7858616f430e863ca127424c3cd51e586660caa424c84b1091478e38980aca3c3389c8768df6a3bf1b0453851dda1da388a3efc85b0fbd476e34182e305e5476612f8eb6a3a30dcc8e8903a97c71b048e88be2a3af1b0457e51d59c32389c33886650d823774198830123a22e1a8e9c37f1c45474636091cf06a2317a8e7c6c117a542561bb90950f35473617182f0a3973bec2228f04a38f01fc36091c6a39306ac1b851c784ba096c01480bd217d47162df9022a1db06a487651c180fe1b0c8e051c380fe1b0c01980351b1a370c8e0c0dd030a059a8dfc67d05c60d0c3cd8865108a1a928b3ce1d0bf238b243cc8792195433605890cca1970b0c31f487990f20b0c36682c122ce432a295c52b1a6d46f62d48642a2cf0b0443c82c30d8202fc0d786370b6e459a8ddc29b053a3a428cac4432331462e0d7831306e13c8611c8e669b37037488b4879858621e431f82c10d9a1b048dc80bf035618dc6cd818b020a27a409882c30c7e0b0436091b9017e18dc790918b0472359c2d48d42a3170b0436091b9017e18dc8c58e671d56175c103518b85821b048dc80bf0c6e0c442d48223039e3a22790c23b047e350c69f81cf03fd))) (q (ReplayFast.packedGroup 6 0x6ac338866504120cc40a2858b035a064c05f80bd00b64934119822f1db2391c737922d1062494c92d524da466064c92682a92215497e05e80b70d8243cc10a925da2d63912885c05b22aa20043ad82150026001c8855259a2d63b128aac05b0df61ca48aa5257888e4312920d241246643b40d586710cca08241988a10a29b453410d524da46643b40d586710cca082419881ad00b61b0c8e18e4f1e02018c37c883124a62f02920c0bd248208bc11b923321da06ac338866504120cc40a2858b035a064c05f805b249a48b4418925b24ba17e492c9257224e3a1292ec1ad1cbe494c793924b8c723c9272fd24b1cbd496e3618bc0a4b3016c11781450b1602f405f8193035a48cc87681ab0ce219941048331249a48b441880b70d861b042fc9257248e3c4a92bd23321da06ac338866504120cc436186c11782494c92ad05f1ca5494e3a38727032602dc02d86c30222045c066851302ce05ac0de524da49e49549298e84a48308bc91990ed035619c4332820906620dcc920924d249e495c73582d7238d495e0d69255a4123b14929c5450a722f22928c8310f51493e72292091c7949361549233028a162c0d68193017e02f402d922d10621ea41b0524b8c72398a91ac193016e016c3619234a48348cc0a2858b035a06ac0c980bf017a02dc02d86c31c9e39e49048eb7245a20c43938747246b04440dd80cd246948ce0a2858b035a06ac0c9805b24820c049198e4f1e0208cc1178237041a3b4473c8f0324123adc03c924906e618e47828447224b14e40569125038149269048eb7017e02f405b86c30d82449c31c8f050bf23bec923d191085949060d590ed00b61b346f08df7055249041c3911304660dd446c9245a1da37840d58df706ea06b470292390326490e056870b10a61dec1675241a1da1fd46b98033035a381491c81ab1bee0aa46f0819300b602f491d80ad0e16214c3a086ff016202dc361923d02ce05ac0dd808706e648fe13082dca47b43b46f080dd1b4605dc04447f5a1da06b47029239035637dc154819300b602f491d80ad0e16214c3a086f32382368c01a8063045e37943fa903aa47701e403a8ded243e35ca91cc6c30d82110c91bd05f1bf948ce0d580bd016e016c36186c10602470c03186f30dea214c42a870b0e0248cc051829d05463b4475b91c7243e097c1308d8d0052021c91ac16b02cd48ce0d581ad1e02064c02d86c30d82417c77d807b088602b2918c43f0159444e76883011bdd1fd60b590ed032637946f091130fe948be0c980b1017a1b3414a8e3d22260b72916c2a3039601e436087110eb202b410e85950c3e18dc8628f26a4570acc8e4513581aa067403c833f060205448f591510e6144c600c80ad22621b5a3b6c8010ed939be3608e6f1d62020489a5229862647b2913c2b50c6d48260e89208a44b10b476947bf90861efa911c201040a48860e88292a43b0a6490f8e91054e487290fc07d0d820a0412d521d8c723aba90dd173015948660e881fea06b02b422e90350e15485e15a863aa42b03440678e1921da37a28d8c6c32362044403f80cd02cd484e758833f1da1484604086e8a41f3b3c1bd520d818e0b72905c16b02de40ec6c552098d82020413e825ca40f05ac0dd51ffa33e06ea8fec2d705253bde0e78ef6a3ef016c043806523eb467438151eb81aa04428efc33f0499475e28184670a2613ba8eac5131a0546e60d582b306d9366e04e829498bf01e4126416580fe1b3436182b105ba02c4063816513a742fc06e81908f370b1c1bd478b80fe1b34361801d00aa01448fb47618c5e18ea374c6c10dd1162e10381b700c2310419b833321da477c3608c2118be2dd468d868305c6162c3b082f305e203bc11c823d02760dec25587b70d521ee442847618b161ae48ef8207036e018462086c118420ccc62f8b75066e346c171868321da1b343c887870f161ee4432884b10a21e6c3d9834506f60914161823f058e1aa48eb84ab0526470409d458b8d72477c10381b700c231043608c210666317c5ba83371a36274c87686710cca366c198820905c61a0c3618cf900fe1974336837523aa0bc43c8878d0f7220dc3f38761048216f42e885c70b9a325468b8d13043e16342c583a500b20f141db8cc3005e119428280dd237212128eac6b923be081c0db806118821b04610833318be2dd419b8d1b13a606641a990ed0ce219946cd833105c6240402d86cd0cba19b40f1823d03ca07a40f791d71a2616348ea88650f360d14122824f051e1d9c15888550e1a175c2f280ad044a10ec8f2c02d07bd47563418787108a0bcc35480ef237312ac09d49d385c6274c1a182392129366e35c834f062206ac4e991b9047208bc1598e94988343b433886650272366c195479d90b61e72597c05b032e06ec0888765a2a21d120dbc1b71b4e1d948ea8d368ecb477c10381b71b4e1d947088e1f0d8208cc7118e19066604d409383111bba389c5978375188147560988e228ecb06dc6d38765026604947188e111bba348471991cf8d862552690c6c11a411d9669b876523a61d9410386710cca47943b281b723e6369a416c7d90f5a1c223b2c765036e369c09a8e228ecb38c441683f70ec946ae1ca83dc905b38c436082b31c220db40d781b31bba38cc2a191f48ecb1d9471b81b71b4e081c33886651c4e) (q (ReplayFast.packedGroup 6 0x18da8afc0b1017a016c117823705ba09848e1915f0556456c31c8ec924123a228e1c077017a02dc36081c5000e097c6c2917f82de021a8afc71100ee064c0568759017e02f436186c1043a165431b915b0c3e33e4610814b139d456e76692091d19436e02d819323d61c9c418876b0eb21c4403b80bf016202f436081cb054602b410e859505ba18dc130824f049a48b430f833f03663c123fac193016202f402d87f500ee47ac390872710a620c437987110eb21dac86d8233045e08dc380921f05ba449c1308e6b1d12072c1518639049e02b410e861f1d191c060c980bf017a1b0473781cb054602b410e915f0b2a18dc76e426986e6035c366818d04d21fd403b86cd01ae063402d81930fea47ac39088530de61c9c418875921b608bc119872510861cc406a816b017a1c040a9815109d244d47378ed9048a06cc9095135817a487c8938e851cd606cc89a8e78a1b7064c05f80bd00b61b048858063053a0a8c1558007006e39bc10c921f0b2a18dc76647f581ae064c05e87f522160a741518e1f243e38723fac0d7017a08cc11790da8e03035c0c9805b0d861b0438088310e4e47ac8ac47018df21c043fa50dba2fe387a380c7590d9a035c0c686c30d82417c01b8007017a39fc86d82330e01436e0c980bf017a016c360910b04320aa415585951df618dc85947f58d9a035c0c680bd00b6018c119822f249a39fc380d1271da509a606b816b021e064c02d86c30d82386403b80d523d61c9c392883110861c44398815102a6466403b81930ce219942748ea903660cc474f91d106a6105c05640d7832602fc05e80b70d8619c433286c121da06ac0d687f5248a436c06b83311d3e3aa4720926f24e23a448e3825f04c200a40168167085a05ac750807b04d20dd492d8e9524a6487c4188d810e0a021a134d26f03762cbc3a39215106236cc38291c1010e360206bd21124c209a421f80d684d301e403d86dc81af484486d92450356064c02d82691d6e1c04056870f01ae210c002915a8e03484405f80bd0d820ab491d8ecc81af49149088e4503563adc93090db032602c405e80b700b61b0c385870f10a6210c37f87410e4a044491a80cd06e60dd40b38eb102d60b7406b8261010d09a686d92450356064c02d8269000a470c08882a522a509a686d92450356064c05e80b700b61b0c134816700520334088872710621c4405682a5054e08942db8f0484d306ac134878b02d6498486d81450b16064c02d80ad0e22035c41887010f52099412483631da11e2e152829b1da109a60b592610356064c05f80bd00b61b0413480d7015a0a94153923b1e09035e86d9245035643b40c9805b0d8619c4332870b0e1e1c44429884310621bcc3a0872500c6019408880cf01ae1e2c92981bd17820cac19b8b6319f61a0c17990a120351e2e6bd91c11b5509a60b59211028a162c0c9805b010a1c04130824704d202b438588530e8248bc0e7878b03fd1c060d58193017e016c04391f70e020f9c42a870d015a0a941538f050b6e0f8a930d21121b649140d681ab032602c405e80b700b61b0c7808e5b1d8a01e41529261015a1c2c387885310861bfc3a08725246a04441b98375019a00140678ed902ce374416e816b238209840438d96a4c306b436186c124f1436e92287f5035a06ac0c986c30d820be486d8ea91e0248447628079054a49847429273227e49e693a9277a0be3c4a93ac0bf017a1b04222923b1e4d49ce86d81ad05f21fd475492611d0a484476281450b1602fc05e80b70d861b0411e82231e4a00b445b842d1e4e17e478950db8fea06ac0c980bf017a02dc02d86c30d82436c74f8e41232a49bc9388e91238e097c1308029005a07440b3842d1cce05ac750807b24e6215438080871b02487c74a8375053e08e487552738e1a1d0c0568357037549c63fa926f232a06ac74f81450b16064c05f80bd00b61b0403c82a5015a1c2c42986f3249a3a842fc8eaf0c6e169c75583f900c949be01980351b0247046d9526d80b600e41f98064a32b1b0c3609194a1b710fc86d526b855a3b32934c2a5015949961ba82cea1b70be405e90db24ca1bc4933c6c30d82417c73f5265a1b6484417c92450356064c05f80bd016e1b0c3608223045200b42168efb1d7a01e4152913f047a16bc78a50dba4220be492281450b1606ac0c980bd00f6436c2fc8eb7055a49847359263a27e08f411485af1d91498605e86f0a1b70be4930926324ca16dc17c80bd21b5499605f80bd0d8208ac31b81cf1d19498e03d9211248a06ac0c980bf017a1b0491d8f051d9a0a9489f5261817a088c11481cf0b6e3a342d7823d1e51493636186c120bd491687681ad1c0a48e40d58df70fea37a49088ded054a064c02d8079015a1c4c4008833028a162c05f80bd016e1b0c36092411c1a17e46fe842d005a18942ca8224a48302fc05e923d8d8248ee2db8636a46714e422e48b7817e02f436085a90c6d1fd60a2858b035a06ac8768193017a02dc02d86c30ce219941048331246649046fb8e05055248e445b923b0fea02b46b9870b0e1e00cc42988430dfe1d5c8b5822f1bca48246f6923d02ce05ac0438249171545ae05e80b70d8243cc10a916b1bd922de87681ab248237dc1548de1246619c433282090662016c36683871bde08cc1ba88b724894906920923321da) (ReplayFast.packedGroup 6 0x362e75b825f243e00b421684348feb0d6c10580bd06d20be492687f5053a0a8c7238e45243e10d23fac05b0326497c3c1c75b10021ca48f5478186e60d6c10580d71c2201dc18082a9032602c405e805b23d61c9c41887590ed6497c119822f1c8e493c16e81cb067e1c06130824c8def14cc22e435b84163902164c6c324b60d4460542698d86312a105c26906b6082c16486f705f247b474e46f784d20d6c10581b31d52035c70c819300b647ac39088530e82362a164c0bf017a1b0431f820d8c6e169c321420b8366035c0c980bf016e016c36186c10e021fd416487830e8a1d1c42188310db61bdc3ab87110f0236ec0318233041a082c70f8ed900ee0354056801908860e349124dbb8326016c0018dbb046608349188ed89b7702fc05e805b00d60f9c7188e6f054645a46d3c59507c51e0e3fa81b3032607043c1872110a61dec6dd8da71c630a741674dbb836608cc6d3c5391db11e0e0c981bb03821c0417c83690d9a1fd41c581b301ae1e0c1198e1f1db205b429b8dbb026a3b5a3c1c1930376070438082f906d21b343fa838b0366035c02d8da700ee03548c081130efe1e0c88e884310023b6437b8713053a01ac22a80ac9b4f38cc29b911d1c62044c06781351b4d0b263fa80d7032602f405b805b0d8208bc6d986f30dee214c42187210e8a1dfc0e081bb2302387c14e82c904c2098c12d8e1ca30305ac0d9819301aa05b40b78113223a3b646cb8dd1053a0b2413090d8a23b1b0c2898a588feb1c0417c81b3032647b477787f51cea36cc37b88430e8a362e29c81c08feb035c71180770326016c904920b1d6a447415192308e0306cc06b8193017e02f402d915f0e02162c8e18e1f1c2a482470e922d10621d1c71181bb06fe05ac3fa47018326457c02d807701aa47ac59787210e4e05ac0b7885310621fd437987110eb236cc380837f1b1536ce02d822f006e018a6c5cd8b207639d21adc26901ae064c02d835b1b66457c8c08e271da203548f58b2f0e4205ac0b78853246a36343798065207600dc73c518183260d6c6d9915f04d202f405b805b0d9a1b04154910b045e08dc922825b230203548f58b2f0e4a05ac0b788430fea1e9c1c3835d067e361481d8e6aa303035c36080bd016e096c2c58e1f1c6e387431c8e390bf24602922cdb303260d6c154910b045e457c13480d70d9a491470f8e150512063416b87f4a48b1b3406a8b2f02d61fd490ec2d7070d36ce1ad810f01ae06d41348193017a016c70c8e9f01aa47ac90e8b2f0e4a36040b5816d108636cc3d390d9248a3a441528ef9867e0d721adc10f01ae06d41348193017a016c77c8e191d3e01dc06a8e9d243a36041ad816b02da36cc86c8261248a3a44152833f248e40ec7338135006e0724752824d0ed21d9c42188550dee1c943a18065022612cc0e0524781ae386474f8e91067e1b341c38be4a48b098402d921f05063a54733829f047200dc1648063247746743bf435ba43a360406b8e1904d2064c05e80b70d8206ec89a874706b60cfc4188e910f02097c12d921f03a2098474a8e6704720b2290ec0d71c3201dc1348193017a02dc360816f037644d43a3833f10623a44382825b04c200cc043513581aa01dc90e81509df3043c06b81b5032602fc02d86cd0d860c0471391d900ee035489a816b031a06ec3a28747108620c436d86f70faa149c2998ef900ca00648bfc3e7071a0f7277cc0391df210bc81e8efaa26b035c1808e2700ee47640878193016202dc02d9235247600c401980370072363473c8ef9013e40ec130842f22263bec119829d087a43aa134c10f01ae064c02d837304d20be41b4917f0602389c03b9135246a476491d8033006e00e46c68e791df240ec21791131df608cc14e843d222a01aa91dc0d71c4e035403b810f036a02fc05b805b0d861b0403286f310a61b4c00c838d085a149c77d8549071e3be4917c3ff07b9476605e80b70d8207140e591d8a26b0be41b48301032605ac91781bd0e8a210c37b9135246b0f9c05f83ed23563be2917c0d705f20da408781b50d86147289ac6cd01ae06340b582f906d20c04713810f036a144402d806500d600dc119913522254876361872f10aa1d0c90ac51d037945fe1b9826905f20da406b819300b61b3470c8e9f00ee03541a88e9d22fe05ac0c58151020e04d4398872f17f23a9442188550e4a1d0c08984ad037945fe06b8e19130605b40dc8db3182a436e09a854884d30dcc08780d7032602c405e805b04d21fd470c807723d61c84393885310621bfc379871121b602b490a8e67006e018c11e82391d563a5416e921d04c245fc6c05215816202dc02d921500c600c40198d812076027c74a82832375485606b8e1900ee0dcc05880bd058a3a5481d82dd1b0209848ccc03322fd436e36186710cca1b048ca8ea903660cc474f925b23a2105c8cc47f581ae064c05f80b70d861b043fa915f21b6387c2c591c31c2a482470e82a3221608dc71b86391c72491c8b351c381ae064c05f80bd00b61b0411781c72216455415588011c721d6c8e150db8326457c3fa805b00ee47ac390872710a620c437987110eb2436c6c38701006608bc031515f84660a7488550db80b6064c8f5872710621d6439088530de61bfc3fa80bf017a1b0486d915f2216018c1558007006e456c8e1c2190b2a)))) (q (q (ReplayFast.packedGroup 6 0x1b0c31c8e890a8a417c90485391e2a3b24274833f1809082e73380bf017a1b0471886370b2a1c1c0d7835b0416064c02d91e123b23c0403b843f1c1208cc11b8ed10c723c0a733c0bd1c621c1c0d7835b0416035c3668e6705520a7415191e11c9e3c0475b8ed10c72487c781818d1b1a151411b90c49ccf02f47188707035e0d6c06b86cd1c32390474f8ea9054a0a7c7488e950c72487c9048eab031a36047338545047a43160b78539123138c638381af1c6239be73782ab055a3a7a737ceaf05523c12718c707035e0d6c06b8193017a02dc02d86c11c623abc71c8e631e0a3c9c8628077015a1c2c42986f31cde3b3412f81d11b663a32737c0d71c7201dc0c9805b218a02b438688550ece1cbc05886c30d820cfc0e5824d04c2437488281549c631c1c0d7835b01ae1b0c3608e311d523c047198e6f1d8a0cfc8b5844524ed45ae7378ec50396035c71980770326016c36186c1015a1c3442a876704a617e493b4e6f81ae38cc03b8193017e02f405b805b0d861b0412f802d038a07442168e851e2608bc01b8445244938c638381af0d9a1b0c8cc838722d648b49058e311c823a7c75092311d2938c605e92391c6208cc1178e6ea4731b340d78387017a02dc36186c1038a071c8ec825f1cde391475e923186ea13a46254e31888e064c02d8077015a1c3c42187570d9a06bc1c38e09042a0be491c92311c62394c27482c8a473165405f80bd016e1b0475b825f246f00b41f252319c620dd491882c89c6301dc22386c3189638c4918c4e91da548b63668707035e0e1c22380d7032638647138e111c3e08cc1ba88d91c6145ae38381af2332111c06b819300f245ac70c8e271c22387c11983751c61466622380d70d861b048cc858b1c3248b482f9166a45b035c0c980bf017a02dc02d86c104be487c904802d038a35dc70a8075006608bc912c0ad1b773824385859510a61bcc6dd5199888e064c02d8077015a1c2c42986f322d646647208db3249d4666223819300b601dc056916b24161c4441887ff0e16214c37f80bd016e1b0491284e91d7a096c90f826123323642912c1930a72147a905c0bf017a02dc36186c1082a10b4016825f0db945ae36186c10e0e06bc223819300b601dc056870d10aa1f2438888310f52417c8b551c38a7230528b5c077088e064c8898efb09d2455e2fc841ea2271b0c35c86c1067e302c1b18c2109d2139c26e85f70bde3a84691830386060bec81447538d861b043a98e4e97c717e460447539ca60cfc2fc84e918111c1e10580d71bba0d6c70280b7017e1b0c36080bd0e0e37b412f802d085a37f42748de903a237941178de10a8a14e4529470784160d6c70292391bd21c1c06b8ddd00ee064c05f80bd00b61b0415187531c1a18dc2ca8be31c1343f410b4be3846608dc6f786391c111d4e105835b1c0a035c6ee86c30d8249346fe84e90bf233e21adc20b036237a41ad82331bde08dc704863901ae37740d98df7045e37949048ded067e1c1c03b82a90326016c3a98e0d0d861b04129876710aa417c3868dfd088a02b23a9c6c30d8238342fc923686b7082c0d88de90e0e035c6ee8077036637dc1548193017e02f402d86c30d820d6c3a98e0d0c6e165410b875b20be20046fe87130f0310f405647538e0e035c6ee80770552064c02d87530eb62004389844101591d4e154821506a2287a1adc20b036237a438380d71bba01dc0d98df7055219c43328331032602fc05e805b0d861b041ad82170b2a1d4c31b8def1c1a417c6fe8445015a1c2c386885310aa1bfc3b387811bda0cfc2fc82528ea71c1c06b8ddd00ee37dc0c9805b0d9a0b0c1c38be30fea383430f8e308e0f02f405b86c1038a072c12f8dec86b7016c10581b1036637dc06b8ddd1bd20d6c154875310a61dec38382cf22251c1e0d8820b01ae37746f481b31bee0aa40c9875b10021d5c42187a70e0e1e046f6833f06bd1e0606b81b11bba01dc6f080bd016e1b0412d921f04c246646b9435b80ee0aa40c980bf017a02dc36186c122d61d6c3ab880110861c4c3d380ad06ba0cfc6f6825f005a10b421e8dfc841719c4332810f04160d6c3c0834f0662064c18082a922ae442a8c0c6c30d82111492a515781ae384411782330602391c927905b867e2e2a3c0c20b0f02393a718c2ab00b6490a3fac29d017e02f436086370b2a085c3c1d05b059d1e061058d8b1cb61e041ad80d71c221e0c3fa8e31053a0a8c7238e45223b0b5c8804e3181ae384403b8193017e02f405b805b0d82392c1bf8e471c62398c31b8595059e1dfc4218757042e45a492e4e319c8e111c8d486d51c891e0e06b8e1100ee064c02d8233045e08dc7258e47249e38c48f647818416035c3c08d8b0f0638426c5c1b31c9d1e0e03b878106e60d6c105819300b6396c3c18233045e08dc6c583691c8e493c718c2f90546397c22391569b17064c05880bd00b647647688e791e060b7490486392492098475b8f050546111c8d74783817a043c10587811cb60dcc1ad80bf016e1b0c36087f50f0638c414e82a31b16444a718d1d900ee064c05f805b0d861b0421f80ad0e161c34387885310aa210c37987c90eae085c2ca905f1df613a420d838d001236ee1ef83e700cd20ee42d883b0cb11e0e8ec819300b636ec3c182149b7702fc05e80b70d861b0414e82a31da2) (q (ReplayFast.packedGroup 6 0x37da210c0bd017e082c0d98da301ae48448a2819300b61c043a980ac86bf490438381b302921b0c360816b06be108482f8dbf9d1a472a210c16b06be490405e80bf04161c1c0d98da30362052406b9211228a064c058805b0d861b04056870b0e1a214c42a86f30e5e1d9c3e48e6320be36fc06a8157067e3bec91a8421223f00240324dbf9bee37f420c842086bf490405e80bf04161c1c0d98da303624844380835e8e0f082c9088dbf248202f405f8da306d60a9c38390f91d6936fe920820b0e0e36fc0a480d7242245140c9805b015a447c87c836b23a21b04361905f01ae082c90891450326016c056870d10aa1f2438588530de605248f984211dcd47ce05f805b071a00241ee83e700c947461059181a4223ad288fc71110621ffc38688550f921d9c397914503261b0c36081b5223e05540a98015228e0cfc782905f08423bea8a3c70d10aa1f2489ac41b0db9447e0c980b10d861b046c58e6321ba438e82f91571df543763618e8d867e302a731ce631e0a437419f826102ae004c1264d8b8d8639146f28ec50a3e06e48f98c4a8e2b1c540564d739c0a13a46fe42519e4e13a486041498416064c05f80bd0d861b0412881b3036205246d18d8b1d1a417c91e91cb067e431489a8d72a18b38342228dfc9d1b484491e87009b47368c15282a7247a3c126d1d2111d6e48f491c4d8b829209440d880d7041648448a28193017e02f402d86c30d8202b438688550e5e1d9c82f923d0ea6362c0a8801301aa094c8a38e0c9b1709440a487530e16214c3a081b303261b0c19f92151c9d1d4e38788430e4a1c2c42987410366082c9088eb7248a39120a4c14924821d4a6b9d1811cc51d4e22087529a4f0f9c1ee4753887a4302380c6dd088a3b320a4c2510366082c9089241029217be91c925a829309440d981b1248205ac06b820b242245140c9805b0d861b04056870b0e1a1c3c429885510861bcc3a0872f0ece1f24392835f20be05247318d8b1ca60c1620c90c482930524283814b02d606c40d9870701ae082c90891450326016c36186b902da05bc380925923d6119c17c85270a6607043a98d270bde17dc2fc8efb1a460c12693c0d7041648448a2805b04a64744003923500c91d4e17c86b91a4e3c1486091d10bf617cc18247019b4635cc81d870086bf035c1059211228a064c02d80ad0e1e210c392870b10a61d0438380bd1d6e1b746f69247207647ac73582f924c5094606b820b242245140c9805b24ba36fc1af81b524820dac15380ad0e161c3c42988430e821c9412887531c0a438c72d475384a2082c908925d01ae0d7c0da924106d60a9c6df914503261b0c36084e920be394c88f8dfc84a3035c1059211228a36fc0c9805b24ba0d7c0da924106d60a9c056870d10aa1d9c36186c102d6052c128814b02d6035c1059211228a1c1c6df819300b649741af81b524820dac15380ad0e1a21543b386c30d8213a482f8e5302da05bc6e48d91207643641308e8c86bf082c6df921124ba035c8a2819300b606bc92f833f054a02b43a9870d10aa1cbc3b381510026093413080d7041648448a2819300b602b438888310f521c1c05880bd24a60d7a6dfc0bf017a1b0c360923d24ae49e23a9c16b0416484492e81af24be0a9419f80d7228a064c02d86c30d8202b4386871110aa20c43b387a924821d4c79382519cb6417c0b6816f1e2637446cb85f921b209841284753a4be0a9419f86c30d8213a4860835f1b7e417c3a94dbf82da06e460a8543025e04a46df50c18d861b048605241a482082a92fc6c30d823c0482f84e91df5497636e84e91d89496e75b82a71e09438e0dd90e323d53a3606b820b24224514126825103923a342fc92669bcb39140b68db68e0337b46b98de521b20724380525980b6044a92ac22905ba0be41b9835ca4a70dcc16e524f8416484406b924b8b1649268b38e38884317e4210524581ae082c9088e1d0326016c92252478416484472280d71c3a064c02d86cd1b0a06340b792431d8a49160d88ded23d644d41a881baa4871b0c27489baa4730a94935523185f2088a916c5392069489687c8eeea3b346743e950c58bf2107220cc2a5067e005400b81570832094a182c30505fa40a2383c7070c7d399e78081b11bed1c1e383820a9c631c2c05648b786ea0cfc5504707916e190a1adc78b053e3ada105c0d7032602f405b805b0d9a1b041ad8707035e399c1058e191c823a7c754919500ee38c41c38e9506ea452c130825b1d22151419f853917b938c61058e4101ae386403b8e670326016c1ad8ea9232a02b438588530f9e38c431c8eab0a720fe422e420b9cce02fc05e86c11c6218dc2ca835b01ae016c1058e3300ee476486286c10d86482e82f843d1e2547661058e3106b608cc11b924b1db143160c980ad0e1e210c3ab80bd016e1b04704916924b1082e73380bf017a1b0471886370b2a035c0c980b700b61b0c10590c52332476412f802d038a10b4704807b1c5947668a28e1d039638228ccc6c30d82110c8ac50c580ee082c73380bf017a1b0471886370b2a064c05b805b218a071400381cb04be1b742219132a20b446438550c5887e3822105c20b046608bc11b80d71c6245ac30e90c5220945ae70f86391c6d441672f8e46a18b02fc36080bd1c6218dc1ad90c51db7169c76d50c58d82) (ReplayFast.packedGroup 6 0x96c8e58d8ca3a31b04361905f028e01dc02d8009002a019c0a9822f02d639e481d84348dd310ec0a3807700b61b0c360819f08a239bc056870d10aa1f2482f86e91d1a1c4e20d91c30db91ba602d8451087601dc0cf8e6f015a1ba48f983e70e262004419838d07c2165431246e98e1a21543b3872f033e01dc86086e9083247428f9c70b10a61f3c21d8458a3a31c3442a87c90876051c03b841b2181472e130808aa387053421a4de58ce219946f28123025e0ca26f2c19f018202ec03b86c10052033406d825f02ae054c19f8de4a37b02b48a78112a3171b04160820ca2b705140ca91b51c9e447e18f8370a2271b0c360842d810610b2888c2a105563a52882c3010bf22e1a84fc2b101850c1639787670f920c12692c2bf1a493c161f6845689cf10b41cb82b109ce030a76dc2bf2479398e02d85951c1208cc11b8eda9b77016c88f4305833e01dc1824d25a37a18da4c2c3751309348e06b9164828f051c06b91788dd31c2c42986f31d9a02043748eaf1b66456a463c30122151d4e14f82a91d291c0636082bb04191b5636180d709d5166e36184eb88a614c20a3c6c30d82417c0a344e380b6082a0a6c2af243d051e0a3814d1e4e3c4c22284e31e0213ac76285f90b363aa4912863e8b37053436085991db208cc538459981ae0acc3a9836c89d701dc06b805b0d82020437482b91d52097c1b882ab038a074417c8e85045e08543ad88010e2637dc05644e3828e0534793844500ee016c0cf82ad015a1c3442a872f0ece1f242719211060a3b12271c147029a3c9c2228077033e016c15680ad0e1a21543b38ea909c63b142fc833f0396094a271c14d1d52051c793844500ee067c02d82ad015a138c27586d51db208cc04082ad015a1c3c42187571a4a1ae436090e904c209740e281d11c120854742859b0b320bec13690288dab020438588530dfe053403b86c1055e487c12d8d9704c2099a273c0c7087113761b58f04829b1b04361905f0299099e019808a829f02b43898801106618920a6c14709d23c5c92b81a100ee016c0a68299015a1c4441887a904ce3af40a78efb057a0acc7508ed3060708cc36a414f829e0ac431f414f89d2053c78b4267855e18fa0a6c4e9028e3c5c26e84e724ae068403b80d700b605341338ebd054e02b4386870f0e22215442188310ece1c943ab87a906061ebc77d837105f21c023d7c33f0bef15148e18e5286070a9c06b8ea106063bec1b8836d05f21eba181cea103960a9c69181a100ee1ae419f824d04a60d8c30c85f70605099e02d86c101021ba412f8ea1005a07140e882ab1cfe02b411780371b75053627481471e2e495c0d0807701ae016c0a68ebd054e02b43878711108620c43ab87a904ce497c1b8836d05f21ebc75083111dcd1ebe02d90f304663b9c1bf8ed284cf13a478b82a703420cfc1b182f9029e1ebc31d414f83420a9c889414d8176051c2748f1724ae068403b805b0d821ba412f8ea103a20aac73f80ad045e00dc88241478d861b0482f814f1e26138c2758d25029a01dc02d86b9087a051c14c82b5057e0b0415d8ed91d523c0476282330396067c056870d0e1e215442187670eae43a412990f304ce17ec1814147829e3c4c21e8451028e3b144638df7832a396a3c1c2330f05231e36086370b2a053c789843d00ee016c91e85a71d523c9415181cb046e38220a3c6c1029e053403b80d700b61b3404086e904b6097c754826103a2030c74282d9045e3b6414b829d21d202440a3890c8f071e0c879475386fe3bba380c31f23d635ca105c0ad213e1c2a0a7c14f0582497c0a782bf056a0a6426e84e709d206840a680770d861b04105905f0e0105260a480ac8e03016c35c8d231da63a8421f81cb046602b4704870b0e1a1c3c429885510861dec3b387570596094c10a86190aa60c0a105c14f057613a436e414f8d861b0482f86c108a218dc0a6814f041613a40d080d71df61c041b68d7301aa1d4c83885451ca622de29c88c68ea7035c1b882f90c863b4c2d4829b22223a82105c4e9034201dc10580d70d823bec75e836d087e0204374825b1d420b5c769823323511b666c882930843099445b414f8d861b040a782a520be13a40d0807700b61b0421f80ad0e1e210c3ab84510c6e165491e85a71d423c5411b916886bf0014032414f89d2068403b814f04170d7c36e414f8d823af404086e904be07140e8820a829b05340a5814f0db210846fb82c10ea63c026fbce0501ae1d4c780837106da0be41b98b2f1cb5108636084210d86417a6dfc26310f1108621084e90db2053c0a580d71ae63bec160837106da0be41b98b2f1ca51b660a686d90ea63c04160918b1ddd1d4e03b86c1067e3b1404086e905760d7c12f8ea91e2607140e882a91d0a08bc02d86c1087a3824383c59508a218da36cc42124be0b0406b836d231613a43808083089a030c16d86d88e033bec160918b1dcd1086274814d00ee1b0419f925d01021ba415d825f038a0744105835f81021b0415d825f005a1b0c226842c8417016c3608ea11cfe114421f82a9045e18dc2ca8e0882931c3c8ce806681af082c05f80bd0d861b0406b905f247a493a06bc14901ae082c9089145032602fc05e805b0d861b0438381b30362368c920835f20be1084380872f10aa1c346df80ac8e03054c0aa80d5067e))) (q (ReplayFast.packedGroup 6 0x139426d90288f173a846fe8233118d1b7600b80d70d8614c474644e78d8601fc06b816901ba3ac46db91871d210d6e3c5835b1d61138e00b858b0d861b0427184e709ba1b742fc8ebba0be3bea36ec4e71d760abc75b44e789c6035c36186c122b61b7490882b1218245cc04184e68dbb1b0c360905f09c639bc8ad80d70d8619c4332915721da43041988531055e43b400b858b1d1a453c8ae86dd1d4237f41808b8b04920b4454f515d8d8601fc06b8169019a43b400b858b00b601ec22285f91d2245746f6514f802e3a34361807f01ae05a406690ed00b63b34793914f00f2495c8a951818e2202b28abc0d722ae45ca860c6cd0d8643028b9c0172495458e6f68b2f1c89456e06080bb09c6005c06b86c3089e3a348b192112472456c0b48029044a459e2d7863aa2c7005c2278e8d09c639bc06080bb01ae1b0c360915b21da05a401480cd04be417c760515d86021b82760c43b002e162c02d8ec100f202b438788430e4a453c2fc8ea121c637f28a7c05b1c1a438c7574ec18876030405d805b1d823a446f6807b060202b48a791a4a2b710ec06080bb002e162c02d86c30d8238e482f91671c5a48240a6825b00f638546bb8261015a00dc8b9808aa22300d48fd50f9834638346fe90e78bf237b2871c301022142ce1548e9089c70ad400b80d70d9a1b0c2718e2700fe448c0b480dd08a242ca860c07f224605a406e90b3a166030a764c07d0869138e36086c320be18e476482a500f2005c06b805b22f23a341af80ad0e16214c3e790c11e2a0fe427150c18c72187481e845907f23c9429c8e5e9d93005c06b86cd0d863b249088e1d00fe448c0b480dd08a2427c859c0c703213aee00b80d70d861b047138eb700fe3aea764c2b5002e035c36084510c6e169c87386dd1d223b2403d843d05520fe48bc8e8d09c53b0600b80d70d861b047168ebd1d77458c0b44e8d8346069c70290ed1c6539e675e92091cfd392e76984431db12f8e1ba8bda859314c47804269859209a23e4c37504d11e0e36186c124ed1b5621d8700883f0b041b882f906da0dcc02d8782802f005c220843d06be1b548604147867e0c045c040678d861b048ae4017802e18fc033801708a2462a033c01700ce1144692406781ae1b0c2288be31c96114400b814700ee016c36186c100ce3a7c82f870104660a7477d8eb7015a072c3868e6310aa18dc39787c9017202cc874826104ca098c6c68e7900a2027c0b5841f04920552033c1470d863a3400b86431c960a7c228870100ce169c1f383ed07be0e5475d4e4b802e051c36184510e02484c6054d258d823492033c07700b602b438788430eae1c3442a872f0e16214c3bd86f3028e3a4475b823300ce00140038157042a0d441674de59cde44448594da3a3760a8c74a48959bca3b0200bc017112a10ec220843d1db6430244ac0170562035c44a819f22b52f8e2988df691d714e4474489597c6460400b80d705620db487c81470d861b048e8907105ae23ac124889497c743e400b80d71b463b6c5f191791e012f8e908814701ae1b0c29886c30d823b14793905f067e2f8c7894da380ee016c87c80170562368c056870d10aa1f2490881470d861b0490f8e4b21c5487e87c8edb002d392e38888310ffe005c90881471c954856061920b80fa020c21a51258a22166287cc0170562484406b9125069e0dc487c915b05f20c7c228836b00ee016c75a82a7015a1c3c421872523d637ca8f9c7650381460600b90f9230147463618c0aa24b44942278df6a24b005c90884510bde051c03b805b0d861b04056870d10aa1f2489290e39d6e438c26e5125802e484422885ef00ee016c056871110621ffc0a386c3224a3a348e5c44f1d8944969088e4b8d86302c28f833f0a7239126fbc19f03423c022ccc5390a8a1b0c676401781ae005c21d916506bd005e2cc80170566035c1b681470d8623c4838459981ae16648bc8df68b33005c228836b0566035c1b6837f1d3a035c8bc8e4b01ae0acc1b68373224a1662725c0d705660db41bf8e4aa24b01dc02d82ab224945fe29c8ceca29b45340564df7834237da89ac2a321e53c0e0b792429b771f3c22e46e990aa1f2200bc01701ae1b0c37485308e27020415780c28dd3113c00bc14700ee016c36186c10dd20d7c00b8f011d3e068482f8efb0e2639bc056870b0e1a214c42a86f30e5e1f2420d838d1a4e4742389c0d7056a18e48738f031d6e0fe415184e286bf1b0c360843f2415005e37480171cde1b04361905f00ee067c02d80ad028e0d7c8bf8e8d0e1a21543e4814700ee1c4a1afc70d10aa1cbc38588530de6067c0a3807700b636ec89a833f06be055a89ac70d10aa1f240a3807701ae455c89a4dbb8e16214c3798dbaa2af0abc8734017828e035c36186c1056a18dc82f86390b2a439c00b91571d1a3a428abc19f028e01dc02d82a9015a1c3442a87c909c60fe420d8f148833016c056870b10a61bcc03380071c11005e0cf807700b6002400b8eab07f23a4420c9268a1cf1b04040825b1d130b64061441980b6439a00bc017033e01dc02d82a9015a38243868237045e215478a8e890e5e1d9c20c92091d911ba60a3807700b61b0c36080bb018210ec3748f010342417c2288efb1cde1374056870b0e1a214c42a86ff0f92106c00491cb22ae3ada8e5c6c1029a) (q (ReplayFast.packedGroup 6 0x30a106c20d0606162c8bc80d704a23bec92f84dd0bf217de7808e4f0d861b042a2853919d109468bc858b228a0cfc128871d0bee1e0a38ec33f0d82166e22285f9060b232c1824251a2f2094486e458ba49206da28fc12b1dcd139e2738efb0f5e3c4a273c5450876035c2738f011d523c9c02f8305a1c20c12273c6c30d8213a486e8e4f09ba14e42fc8ce886070ad400b8303083f34dc064845124290c0e106845122f20c0c1b5c0171ac604ac7774303a2f2151415a8017060614ac92f84e901920cfc72988b701850c0e8bc8545056a005c36191d1067e354c72780c90a7223a406142c9867e091e27491d0841b3af41068ecd088a3a4402f8e1d01ae451412380ad0d8614c438888310ffe1c3442a872f1d9a111476284e91b16054c00a9146848f3af476684451d22017c06b80ad1d9a472c38888310ffe1c3442a872f1c8a111475b84e90a3e14dc44a420d856a005c6a380c91c3a3af43618e4508a2166c06185451d8a13a447540d781ae0a941518e9e81af42cc75b406789d23bba00bc0d700ce091c16482bd06da0dc41b982f9063e005c10691b50606112c860420d802e0834164401780ce0b2406b82bd06e20c441b686cd0716107c03382c901ae0af41b8831f05f20db41b992112182005c181845306d5107e03384e705931b04361905f00ce035c36186c1059201fc0b4802922c20b248768067083e005c1b544e590621c7200bc247002e162c8d985f9236d107e03380d70d860b041b6837106e60be427583038d8601fc06b8169019a448c0b590ed048e0c0c59781a51cb50c0e6f0819b1c090b261648247014e019c00b80d700b61b0470c8e1f04660c0c04091010572097c130836d06e207148784303802e091c053806701ae45cc20f8e1c848f4934033830301ae0af41b883112422139412380d700ce0dc40308c40848f019c06b836d002e162c8b98e1d0536092c1238e1f08a241c416b889089cb019c18180d7057a0dc4188836d0d9a1e2c1c586c300fe035c0b480cd0052448c0b58067057a0dc418f82f906da0dcc908805b2182458c05a843b00f244ac05684e51bc11e2e033830309cf035c15e83710622005c71144e3a37248ac1bf832c8607019c06b86c30ce21994360830305320db41b8837305f2138c03f90ed224605a4196816b005203341bf825f1b46458a271c06701ae0a641b680171c320a748e98e1e86070c0c03384e308820daa271c3030876019c164918a8607138c033878b05720c0c03c807b1d790c0e00b858b0592019c271878b05720b042f9836b00b602b438588530de6139c2fc83031d411e2e361807f01ae05a40668029224605ac876806700b61b041b6837104be0dcc17c916300f202b4385870f10a6210c3a08725037604446f044e38592005c70f8e2d1c3210f411980171c5a01ec03380d700b602b48d4870f22e6387442182c10eae460c1b842c980ce005c06b86710cca0acc1b6837106fe477419640678d861b040338ebb002e019c8f08e270d8601fc06b8169019a00a4271858b00f60b2474f92111d6e0d6c2fc84dd057e1e2c68f81a51e02114c6924d1f80b61394056478b88763b6a272c05b0e1e210c392923102210b2600b806723c20b240cb8e4e8593138c0338ed1002e389c361807f01ae05a406e8dc3230e1bcc429870b053a01ec02d80ad0876110c164420d8c7e113469240678d821b0c82f80170b160834033921122e643b487c820d00ce48448b986c300fe035c0b480dd019a00ac01490ed2472016c2728dfd1b923af401a80790f1602b421d92570a623c4a3c5c05b0e161c3c42988430de61c94032811107ce0be43c544e5841a019c90891730d8601fc06b816901ba0334015802909c643b400b858b0be648e402d807b09ca02b421d8443088a43ba272c0170b16484402d870b0e1e214c42186f30e4a13942fc8db7234a00d417c806507ce1e2e111870181820f72272c70b10a61bcc02d8dd9006a018c032823f07ce3ca426dc5af07c1019e00b80d70d86019c85e8e8c80cf138c1068e6f0e0243b426d878b00cd136e1068e6f09c61c0403f90ed0d86035c0b48029019a136c68f843d238e098403d86c300fe035c0b480cd224605ac876805b015a1c2c387885310861bfc37987251a46139493780871b02018c1418f2089cb01ec2724d2380b637bc8718e949a3f4574691914e8e03005c06b8e3922e6387c7168e1900f61114380875ba2f23a32380c05b015a1c2c42986f30ef608cc04086c10e0200a412e826105951c06040801700b636cc0318e15006200e40e8802f072a38aa36ec37503751ae68738e0c8be73b4c75885f91db91396130823300b643a226dc6c10182097c760420d89c6114469284510dba114406b86c30a62138c22884db00fe035c3618169041a0aec015875300b6139474a8e9124de3aa403c83e5232a169c0568eab0e1608fc88c44e589c6114426d807f21da035c3618169041a0aec015875309ca08cc2f983e50d72231c6fe46b9839601e402d85951cc645a4221875b1c0a2004180915489cb138c769807b09ca0f92106c6c1041917ce4638dec89cb3ac472581cb1cc5136e3a9801701ae1b0c7168e190a62005c3808e1d0396162c2f985fb00f6387c1198d1f00b61b0c35c8e8d1c66466470480ad0e1e210c3ab90e921e6092434a82fb1816) (ReplayFast.packedGroup 6 0x3bea0a3c08d2422051c78987af1d79051e6fb808d056248448a2872f0b36032490881470c76012c0e784eb0449051e21e854524721b040a382c91e4e3b1419f85f90392232c8d682528593151436184e9059245fc722472f811a091e2288eda828f1b0c7358e851c7a0cfc274878a811b023471681471c4e1d4c70f86cd070e3844123863e8db306c48bc42479c4e38640db8247082e1f22123c07b0332017c056871110621ea438588530ef60dd43609265229609841238e1d06bf02048134247846a38dc00b8d37036e0924132835d1aee0844062835f17c1023612381471df618fc046851e8dab0aec31b4599809601c2046c4531da2393c0ca8e9f053a017c00b8d5300ee1b043c0870b10a61bfc8b280bd016218dc321835f09d63634018804b02de023412691a08a3f393c78084e90b31139e2fc8f26849b020436686c1226e096a123c1470c7e091c15d86c10102097c0e8825b04c2051c3a9819f00ee09347508ed31cfe394c02f822d06ea1b54875424d828e1b0412380810576097c0e881c5003e093405880bf0c6e139c28f80171a8634ec8d1805f06ea1fd2273c01f002e147c6a5424d8d9a1b0404082bb04b6097c0e8829704c21d4c0cf8077002e1b541268453018603142738d4a849b1d4c0cf8077049a139c062865d88a2030a273c0171a8634ec8d1805f06ea43aa126c6c31c8e3b64274854522fd091e0a38247049a3a8475e81cb00be3b4c00b8d5b0d8202fc05e863701621b341c38e5306ea139c3fa835f046a3c52126c6c1048e02fc05e86370162051c36686710cca0e1c12681b1066210d445b833f0cba005c6a18d4b1a7634cc1ba830116f10d7e02384ea849b1b340a38387049a0d7c32ec0470a3f190c275c5df00e1091e0a382471d7a0cfc76986cd070e394c1ba8be489cf3af476986cd0db11086095833086bf1b34149818d06be0cfc27384eb09d2396c2108d9689d71b0c5ed8aa906ea09946bd44e78d86391c6c38ed902de13a44bc435f8d863ac46c28e451d8a05bc1ba84e91315093600b86c31a8e352c69d852b067e2f8a123c2471d220cfc0a38e950d9a1b0c1c38e4106ea2f6c27484eb1d51091e0a382470ea61b343618387086a13ac062805f033e01dc1af833f03961e0438688550e5e1d9c126826122e2139c0b5815502a203546b944e7818a1b341b5d16f22e10d7e2a286c31d623914762837509d214e46224247802e351c19f86c309d622420a3c6c1028e02dc05e8193048e389c7168e1900f6017c154835f0b1638e4904814d04b6111470a8d7704c209421afce190552017c716807b032602fc05e80b705861b0431b916b0b2a10f41af920904be38540e282311c110d7e716843d017a02fc36086370b2a01ec70c81931c3a072c154805f002e34dc056870f1c46210c3ab812b043a0c046ee4247848e005c6a986c306be23ac770435f86be0daa20fc1e1005d0c0e02380b106050d7e1238147021e06c47338e4f24be4492123c147017a02dc00b86710cca1b041238d5b1d420d7c1988dfd0602416c75e825f0bee197478a435f848e005c28f8d5a848f051c05e86c1016e0d7c12f825b04c20534904824700ee064c273435f828e19c4332835f0662091c20f80b10e3b10d402390f70c75139e38e84e68b37005c366852b1ac634ec86e8d47029a06347818d2a86bf051c0d882471cde064c05e80b70d820d7c2cd871d04bd166e03b86c1112a0cfc164859b1e4d0d7e2a280170d8614ac6b1917f1a75091e03b8147032602fc05e86710cca1b0431c86370b2a091c7508f1500be0aa41af83311bfa0354180865d0396439410e465d9cf208c4508435f832602fc0d88e531e260d7c056870b10a61f3c91983e707d646ac7834247a38619c433282470662051c03b80b1002e035c32e8435116e0cfc4748d4312ab011c18148e9802e1b0c47483011a6637cc475c13712a923a60e5805f017a02fc36086370b2a064c3618b871702087420b90fc916f02c400b86c31a8e011c29380710eb713442a4465d848e0dae0da8146848f051c36080bd0c7202c405b86cd0cba19c433686650362091c904814d04b6097c2c6818d05ae007c1b5812b00e20ca4092840304d22b9427489cb1e4a3a142bc8f0a86d701dc00b8d431a56358c69d8d3f00be0aa4221875a848f051c0d88895067e091c0d8836a912b15143618e4524ba45fc76248918a8a005c361852b1ac634ec3c5c5391809107e00b8d47067e107a3c1c40f08611d6e01e91768e3b18ec2fbc0c9003e43da273c0171ad611146a1805f09cd051e8e1814689cf005c6a18d3f1a560aa4128c03d041b486c0454147828e08343ad8e26841b45e46fb4147a28a1b0c10681470b16094438e8efb09ba17e4273853124be17da273c44f09cd1c76338866506620cfc38e8ea11bfa0c045c5471d867e19c433283310d861b0438e878b0f06302435c85f906023aba3c1c71d0d8614c43c1478b889e43743c1c4e91ae60c04754471d867e1b0c3608b81170e13a42fc90bd1e4d107e00b86c11a8634cc8828d6a84a3051c2c586710cca083419886c31d6e3a446f68301217a0942181c431080601c2128c6c324ba2f020a3c017056a107c106830308a245e415a8147019209420a3c6710cca0cc400b86c31a8634cc6a9852b028d0c0e15a80171a8e032422882519d92))))) (q (q (q (ReplayFast.packedGroup 6 0x2340d782b3019201f406180470ce219b4144807103c204741ea802e82d31eb43e64147829a02b68e1808d05660dfc1b680b1016e48a4338866d0cde02b421a8047224e01c409881e101da00bc1da8430815b0be4056808d05660dfc1b681b3016248a48da858b00f6005c6a18d631a8e110c15181cb05ba09848d740ada38602b206bc8530e5902b604682b306fe0db405b9229236a02b421a808d05660dfc181836c815b005c6a18d47054617e40a38d6a811b02b40a6808d0e0e02b487680d7016201c421a91c1081a04f206bc08d0e0e02b4876807f0d9a1b0c891816901ba064409e80c50b3502b606b808d028a005c128921106b602b48f08d531df6393c02e8197026201ec6e180cf026e3bfc12381ad1e021ab43904247811a05148f08e4f01ae3bec0cb805d24220d6c36c9122815b1b3406b8387011a43b400b80ad1ab63b4c7298dfd02620dd409b8f11048e06b47898543094214dc61e42479e2243b46fe8dc9019e017472991b7224605ac0dd874510861c9408984a1239e3c4a056c0d704a248441ad86cd070e02340568131026e09a402e81a3048e02f40d686ad0bde36ac72b8e5b019e128435c45ef8a86068c2f783750be51ab622192748be7017403d807f0d8617cc0b3816b225117be76b85ef1db117ce02e8029019a088c17c86ad0221091e04680d724220d6c13481a300ba01fc3618169019a10f412385f30d73044c356c72710621c4436e45f39cae12848e78e5a848f0234891816b01ae48441ad82690346017403d824706ea44a2123c0d724223b5c12385f31a42473c76c426980f6035c908835b0d9a0e1c04690ed1bc237bc1ba82690d5a091c8624269a4221b0446b82470d7102b603d90ed002e352c6998d3b00ba068c1ba871d1a5e033c39781ad1ac6110c056870b0e1e214c42187410e4a0704088811305f2144c134472f802e43b4699805d00f61b0c891816b03761d1c4188711015a10ec22185311ac51c7600b8d471a961b348e08d2b0526099455f425181ae02348768145002e162c12891e11aa63bec74f8e4f1da2065c098807b053a370c06781371dfe1c7489181ad1e0210fc390c4a123791c7677f8e4f1d3e0a740cb858b0db305ac03d87810a7a44bc3854251811a43b42c580d7002e09446ad8ea11da646dc7298dfd02620c041ba8dc902ca04dc3908f1110a61d0429e81c084a3023487686710cca0cc436680d7070e09a43a98145040e162c03d841704a204dc35681a30db202c438e80ac8db3023406b90ed0ce2199419886cd070e09a40a28207082e094409881370e0e01c41f390ed0b161d4c03d86ad03461b74385870f10a6210c3e787250e3a06b4397816b0db2033c6e68dd10a6a115a397c1a321da162c03f86c302ce46c4066830102263a942508ea88e3b43b42c5807f0d86448c0b4816b019a1b6236ec07b0f011b660d1870b0e1e214c42187410e4a04441808e950dba3902356d0ed1bc237bc0cc8375015a1c2c4298741038206ec700853702d638140d6912284a309a40a28207082e01ec3a990ed0b1601fc00b86c31a86352c6998d3b0602068c1ba80ad0e161c3c42988430e821c940b28d2f01ba481c0b34165819e044206bc0d7011a059477d8ee1028a478400b8d530e0e03240988dc3019e04dc77f807107ce393c0cb92111d6e10f429e8251040e17e412384dc84a3017417c81110e42214c6dd416581ae484404690ed028a1b34338866504a20e141958165040e47c490282950d5a007c8e080c709cf01c4203813c84a3023406b8251240a00a485f81ad21da051410386ad003e02c409b81930a8a139c7298dfd1e223c4c2f7c53709423352273c07107ce484487682470bde1ae402e84e68d5b035c90880171ab6351c12385f91ad5094612880c9011a1c1c03886ad0db1139e31d85bd09ce1c7472285f91cbd1c7621e807b2459139e2738ec48d5b091c06b425185f2035c908808d21da005c6ad8d3b1a66351c03d819900ba0a941238d6b088a17e4199816504c2188c417883510861eb4392876f0d59053600b8d4e81af02341288efb002e354c03f86cd0d861b0406b814d055e097c0148167032204c477040d7802e354c38380c900e20f9c03d8e4f028a47840cb90ed0b16035c21e80ad0e16214c3e78ee1087a005c6a981371dfe1c3629e84568e0f012403f86cd0d8647e236cc7830c75094604690ed0ce2199419882508b3701c4206c40d0861094612880c912aa10d22c5c05d00be37a2128c145040e43b403f80171a86356c69d8d3300be0aa403d81990602051c6b584450bf2351c8e39209029a098469f82511a55051e03d805f002e1b0415a843d015a1c3c4218757028e08740e281cb04be351a0a3c2b50d821c1a046c08d2422051c123858a828f02340a382470c7d147e0e78204859302c405a8530828f051c39780171aa6032438e4147828e0b2436c80171ab60324046872f1e2e484475e819f0bde0ac48a2863b088202b428f859a8db3017436c8dfc8b370324158870d0e22215441887670f52477c2cd923e8a3f484475e80171ab607140e482251cfe012c27542c9811a48448a2872f0a3e0b222cdc33f0192067c158837305ae3be492a82f909d6007c902451f856218ec2fb83058b5e0892164c19f242217bc00b86c11ad6351c22285f9067e0c120a3c1470a3e) (q (ReplayFast.packedGroup 6 0x4722718c01d03fd38b61ca922e9c5746442164e2780aa0812711c03b00ba021c0b291410dfd021e0bb808686bb0a7c1ba835c9c3f1a1c1024e1d807208fc1f980689c3315843064e15807e0832708c1a901c60582706c4d10a8d38260438d4b03793816064804d206d38060d183010221214e15181cb10a537f601f808a9bef058489080eb09f537ce01b806887ab15a41ea4def89b214a26f6c02b01be03841f285b58b6216d433c43a1845e1dda1cfc3a1073e19e26f4cae3042d09461808251221e08526f0c7050111377628981bc9bb3071c6d98dd195c608526e6c441200a169c6e4c40107bd370e21f87c69b6f06bc0614dab86fe0b721c0c3810da1368e01983ed1079365e1fb8d8d80ca362e37e8d878fb211726c0d08f06ed35ee8a0912c9aef156c8314d738a061ea26b5c411027920f641e80649acf15342c14151867e0a9406b919b02a2004c1294151867e067c0a84d6385161b426afc1b31a851d460e4824f0ea207e26adc62b0185355e06d81229aa716541ef4d4f837a02246a5d1850e85351e22783e49a870b0481f4d3f889e0f8a69dc55b0c2534de38d87029a670e54697c44f07b934ae06b81529a4b0b8c1a04d238fb2117a690c02d040933a629e81bc988b10041ee4c418b4e0f92602c0b301620db25f1c28d0da12f868ec845e970f1a1436847658a6e12840de87650225262e14e859720ba085a4bcc48101f525560d9852891d703ec474c4e50dbd235e1ca83e4919716541f248b7a33a01a244ac451072a0f7a448c3f7108121961ca840107a5218e160836e90c30f04837906290bf129c42ec7ef0f15216e1fb88598a7a117a42ac39507a5214e0439189049d0e6e36587b706f10e661cd83990cf1212e0318843a20e1d9a420c44108b120fe18387930f0d1df614d826303921df412747518ea21da241ec6f5230a0222197c7770eb2414c3b34327864e19ac1974839888e1892106c075041920de02f8e08906b017c8a648338d2246fa418c197227d20be03c91de905310fc9194823853e4992410c07523ed05960cb8164903b065c8af426780ea099a295c0170a552046361904480c7016c031406980b601a2032c05b00c901ae02d806a8c0b1aec30246018d761802301c6bb0c0517fe35d85fe8bfb1aec2fe44ed8d7a13b22c0c67f0b01160e33f858282a301dc0a8421580be0852045c0750115093e03c824e82a701dc0a9415780ee055a043c075010d107603d841c82ab01dc0aa421980be086210ec05f0439085e02f82168437017c10d411980ba0462089c05d0225045602e8114822f017408b411180ba044220dc07b0835022603a808885eb1a0c17a42f38d060bca17bc68305ed12263408488891b1a04246448b8d02122a243c681090d0bc634182f084a701e412946a58cfa1a921a0c6bf068113c635e84f089df1af427743458d7e0d121a1c6bf06851aa633e86a8890b1a0424245858cfe16122bec67f0af915fe33f857e8fdb212c3f6480b909620423d7c85b0f5d1dce42d87728e73216c39c46db90861b6a3a8c8430ea11c6e421871a8f8f214c71846d390a61b4a3dcc8530f8d1ede3dc87b68f4b1ee43d247918f721e423bcc7b90ef11d8e3dc87628e7f1ee439f4809901620223fcc80b0ff11fbe40587ee8fcb202c3f2473d90161cf240cc8371051204e41b881c8f8b20dc3e24801906e204a373c8650dcd1ffe43288228ffb219440c47ad8f5a20d23ecc7ad0fb11f0e3d687c28feb200441947db90022082236c83108d91f3641887fe8e8f20c43a346d790aa1b5a3dec8550f791d3e42a874e8d97218c36547c990c21b2a3d7c8590d951eae42f86ca8f5321743654659908219623c5c83f0cb11e0e41e86588dcf20e432c450f8ffa143a236c7db08d9006637380188dc71b8c00c46df8dbe006236dc6db00311b5e36b80188da71b4c00c44e380b6138a3c0c33f033e0a941ae477780be44d23b3c0d500ba430a206c19508191d5e34191cc8ea71af48eb472f810241b22c6c6870b19183e360860e84bf020412f42578102095a12cc08104b1096e040825a8e5b0204812425d81020972357c6850d5d1266344849889fb1b0c27e46138d82184a27fc6c309fd1406361850089f71b0c27d409f80fa027a2c9c6870b25163e343858e8b231a1c2c8449f8d12127a24dc6890935125e3448496893b1a2424e46118d82184230ac6c10c291836360860c8d631a1435846b58d0a1ad2359c6850d65058e03f816282c301fc0b0416780fe059a033c41500cd1c9e34c90768e4b0e748234721809640e238ec0171ad51c4600b8d628e1f005c6af470b802e356a383c0171aad1b7600b8d4a8db3005c6a346b9802e350a356c0171a7d19c600b8d3a8be7005c69945ef802e34aa2cdc0171a6d162e00b8d6689c747fc031440d80ee03440b6815087ab159c017436b8f1a0d6e41b877686070d1c1474269845a0b2a128c19f00be0c048f5424786ea0b320dbc7cf08b5051e8aa80ad90021eaa033c08d0ce2199403390ed09c5019e04680ad06d244740a381b7011a0acc05691ed0d861b0467c808d06e206cc0334147811a02b48f68e23015a02340a391ed06d23ad416b86c323a209245734147811a0acc1b881b323da019a056c08d056619c433280ad065a06bc1b6911d028e02b421a80c90cca19c419686cd06d6) (ReplayFast.packedGroup 6 0x3c9a950c44104194a7e2b2802ea53b0e3c20d529b8b4e478227cc0eb09f242ea6bdc19d1af61d9a94cc04507d615e41d75297889613dc29652958ace10a43065293a5264a5449281ef126d4a560f481eb12a14a4e483891b03e6242261ccc39186212c46294c39895a12d461c52918cce197c3368673215e4a3e1588224a51b0a04945c053013d1fce346854d0fe61a92944c50508ca121293fc8470a0a119493f4d4f8076353a938c1bd24e21d2a943c27f05b94a1627b8162a5070be41b3528186fe0dba93fc7df09093abe231868f094e1fbc757527d82ee02226a7c1771a9d34de01d8d36a4f7418c93cc673093949d61e592749e770a741518f3a903b0c0440e527784d6022a93ac55920c549ce42686a8a4e31f6422d526f8dda1aa2935c79105ed49a634786a6a4cf1a94932d0a105e5498e3798062a4c3072c41b525f8c3607cc17b925da30616128bdc2a322f537661178dd8a4b7469c10b5259832e070292bcf8522fd06de3e381b69b7f36fc36c406780ce1c2a8b1c50522c5462e8c591daa4ab175c1e952538c960bca927c84724971e248bf52498d461b9c42252478a9e185c2bf52458ab21632921c54d0af9490615488c6a47f1e2417b523d89ee10d269bc1771a6d48e632b864b094d48d68a08110a4671fcc354522f88561832915c28b05b948a604e8438a32b0d4c1a04f35908e3cce3c482f09e6307bc3ab4f2fa32a1aa2796cf2d1e663cac0b78f309e5b3cb479781731e693cb60bb816d1e5948960f9861b0b0934de0448d3701f5487e16e8642a363186c8d8521588c64272909c34705ae0e2a908c69b066a1ac2904c4630909481e8c182f0a3ff48ec165510f86923c2a08cc21d221e04628fec34b013a0a5a81cc34b207147e613e82dca3ef45748ed51f5846608bc7dd485d8d26217484e51538d9e454a1aec19906b942460ce819f212147b6339867703c147ae0e382ab042d22de45b87d2a3c311441ef511f857a447a8efc0b5016618da27ac4f5217547760d382ad06c5475e02e81a523c5474e057839700ae00ba8e8c2a30439473e0738122a39b031403851cb849e1dbc3d68620a2ef45dc31051c99d1a1aa28e1c7ab103217f28e0c7ff0f0d1fce423880f0af905fe3f9817e899313243cc51bf875645862a7857c8c93192432591609ddf0eac77751bd885610da8d9c55923650f261a5809d05250ede1db83c9005d46ee2638efaa0931a0c8244763902e1d8c12051b99f9e3f5c2fc8fdea36f08447ee51b58f5241cc1784de99bd201a28d9c5db20c546c60f58584a35b1a6435850c5a18a14fa8d4c4d30d6546963c591a38fca12128d0c6290c7946661e09062a32b211c3c491daa3230bcc8c5c79110a21a9a8c4c4c3092d461e2bf918390021e327c5c3471f1545fe17082f2a2f30d2403e807f031945de3fa91e2a2e741cc3ab51719f0e05bc7aa516fa19609d2824d0490ead45ae34386d0a2d3211c3c48756a2cb153c2bf516388ca121a8adc08300fe456a8b0c48722bf0bcc8aec7910fcd456e2378500a2af006c01281fea2a7387c14a514f8f5620042be514d903217fa897c2951f4f006c01282049f1701f404091fc9ef31afc3d74f719ef23dc2184c69106113de68978f8b02e63de27b8cf711f4d3e163c88f8486130c2435391478dde21428a2c2e320fd44fe019806504cf47d413351379e02121289ac80f0f5e19342bf4f8590a21a927b8cf8502ee3dc2897c16d02de3d7a896c2b703ae0892895d26d2253441c08851258562434a138c6830f121ebc13882f6a247464c1a0511d83ba077c33c511980f20a6c8f1510980be071c3694dc9872a3722882c23f1fb943f615481a722d943e60d58160a1e711441f150f1855e09f40e88256a1df408435250eb8a9e160a873c67d11fe4062872c5f90ef9438e0198088a1c317e420e50dda3b21162862c8090f9125e60218978a18717e431150c181020ae406150bd8c1e417a859c0cf01aa3d42847c0e9217541de02e91bca0db0164017505b818202d4112801f00e1411e0d480e302453c462248f10a08b065c8a9811686cf06ac15c8366a07f41cc3d95039813a064281bc2b306e1409e2a6857ea04b118c2568486a00b1ff44064f298a9a4422793c0dd02c13c961df849e9e4319cc8314f1788de1e6278ac46f092d3c4e2628efa9e230e741ef4f0b8d861b42783c68520613c0e170879105e13c063f287c89dff140c29f4efb88de126277cc6171c953bbe3ef880f0afa194c2424ee788de127276ec6c10da13b6e2f290629db311bc76bc3cb09393b4e25f86a69da30f1424f4ecd8f56206430147718ffe1dc2764c3cb0b213b163cf907323b53b0628884fc9d6312c475884869d7b156c3064ebb885613ea75bc55f005d3ad630e863a9d631f94757c84f0d4d3aae3fb87e1090d3aa615c836c9d4b211c3534ea18216127274fc55f0aba00ba722c50b1c893a5625d90a709093a4623784fa9d130b447444e378a0a38da746cecf06f13a160838498830303dc0c04e7f8ef209e273cc4b11c8d39be09a818a9cd71b2c32286a69ccf156c2c64e6390ae0b8c8c983449cbf23fc3514e5b85ae18fa72bc2e30689394e26490749c9f074412c4e4b80f601e471c4e4791fe1a9a722c07700ea39060dc817e9c7b1d4c3fb88490d4d38e62a786029c6f11942784e338572))) (q (ReplayFast.packedGroup 6 0x253c2838b5aa7fb140c285894ca3230b848c853fb9786140c5de53f98cfa391a9fbc68f19994fd625f8c74a7e71a343478cdea7e3041c24e4e5f8cfa397a9f7c50b19d93b3e0dc8ecea7db173449153eba0421a8a9f4c0ef22fd4f9e2858958a7cb15642eb9062a7c7021421c53e183d2296a9d1d3a321d54f7e25b8b50a7bb07ac4fc53db8c2e186449b53b98c2e4ee29ecc1f315e1328625a8ca09e071a0c7814ba7974e140c5d453d79596140c5664ca78c321eba4d0c9a10a06141c4d149a1994e142c4d046eb8dd61a929eac5c518dd4f4e30b90ef22c14f462338ca2a79f186c3d751a3a34645829e6c3ab237e468e8d188149997118c66549d983e607bc4ec49b78a1a26da825d04b22c14f163c893c4a79712e41d58484936f141428489b6a793202c3d94ea585c220ec75253c78b9a29629e2c64b05e14f0e282850916b54f06282850919d94efe2588cd4a77b17a435b53bb89762f0a9c1c50d27054ee630c8ab8a6bf485c9af53b7885a113431d53b58c322a2a9d9c68323694ec60f48a40a2bf457c24653af83de27a285cc5c5096e42e29d6c50912cd42e685c86a6a38b153434691c4a7570b8434a86e6a753185c30c8a849d6f164c2c683cf1d6d4e9e0f789daa74b4df41bd532da65a32b29d1d18305ed4e8625a8b40a42f485c3215227a44e190a977d2ef20494e7e8128c42a62b4c548bf539d896212f463951378d0244da9c8c69b27214e6e0f98f359e6a40629ccc50913854e5e07b917f153d4cae07b850d26f24cac98b53958b9646fa9c9c5dd27230cdc358538f89622eda9b1c68d26c54e3630e863ea717177c31d538983e64e1e17082f0a4d749ac36553858bc618ea9c1d37915e14e0625884bb199d4dfe0f982f69e073c0c365537d8586190a9bdc53919fd4de625d937781ee4c5a9baccb50a1626b21cdc1b907350bd68c182f4a6e3205440b87910fca4dc417a4c39987230f298bc649262d4dce2588b50a6e3195c245536f8b7a18ea9b6c4d71fb14dae34685c724ad4da62ac85d70b194d9e0dc920ea6cb07bc81353638b7e1a92327c78f0f221f94365864f09154b4e969848aa6c31a0c7235329a65234029afc44d0c6d4d7630b87aea6b7119498853598d76153c30b9357a09615fa79ac2e11e694d56160863ea3871aec2a7861723853b3676688aca6a7476c17982e117094d462e885c514c54d3e98586a6a69b4284354534b8d222ee29a4c28308713a861e68ea0a68f0d1c5c353458cfa19fc5b74cd1897e12dc668534386a24baa9a0c4cb0f314cfe1e68438a67b052c72b52b38d1e4aca99dc0290056097c060842ca63b02f405f931ca67306ac1b65337828a395a74ac4bb1d2a1aa299ac02921754cce07782f2a6630b8417a532f878248a2907d20f0d4d4cb625a8c9ca65712c46674e398c2e38e2994c4ad19b54c9e2e68a70a64b1a1c8184e95908e1f7c74a53118d76154c346883b2621451635f868322894c8e3f28814a643113415d931ca63f077c0e8858ca63b097c016842ca63712c466851b3878246ca98cc1a901c6058a98bc6a725ab211c3c487df25a94c568ae8486a6273cd43545311908e1a92929c7af0f52211c83992530d494c3e0dc81829e033c04245530d8f0e0bc2631c4b5097e318a985d23f108d4c2629c81b69d9f0dec76786a4a5f3118c97c53078c2e3132401d07b10054c160108204a607196c3685301889a18fa758c4631d614ab69568140a0cb419435450819cae42043ab52ff8bc6163297ec0f720494bee1d59060a5f303dc75852f787821642758c68f1d614bd602c8438a5e70f0c21c52f18f220bca927d24f20314bbe3f3879122fd499617080f724ca4062976c1b925d73a3480c52e9879e4b9e0fe8590a5cb19f43408b4aa5c70f3c21c504580ba4112970c8470d454b7e246915d05ed3b3633f8ecc82fb06e40be52dd83ae0adc12f4c77897212ec2568c76a5b70cec09e52d99cba14e479152c9a5924b5e29a853d1cb13b3635d86171d994b5624392d38cae0bca731c6bf1cc53b362a78ecca5a323fc35452cf857618fa966c69116214b2e25d84ad16ad4b2672a85391e314b1e19d8ee8a58b12e425d8b3ca5871aec5ba52b3896a391a953c1b102451d960cd876490671afc41940fd808603f23f9c5bf0fe546de2e391b6a1fb017c87e4251855209426f6c4511bd9262e11a898aa54b1a3c9534d4380fa350a93bc03d24ed46fe30b91be810f00ec043482f854a20ba410c03310414a760ec92b2a52f01649525291887a4a72946c1ad252d49f60d69284a39b031c9465159807649f2875c61721d5447e0d7911e90c706cc43150258a1240920b2c05d02c9392e06490f69023005c408487180ee1b04361807b22b1059e361816700561b0489080bf085a06ac04644f5835a13d22d2c5a5252121be02391cc8e5b0adc396486780ea01e443888671c9621ba960c8b710514afe03b80791cad4af622982bb01854aee2278e2c9cff07cc13c4e4b9c9607cc73f882aa573170c0f5861b204d4ade15882288ebf203c3af40fd890203f295ac029003a0812959c30d044d4ac60e78226a55f441c03252ad9aae050a955c7d308b125562298954a3a3072c8e852a980aa0432953c4b108c612a227ac0eb09e9350e0628d428e1b0fdc38652a584fa16240e88202a54711bc27e4f27835a) (q (ReplayFast.packedGroup 6 0x536c7d981e1005e03fca6e54df9f660ca2a2dccc51a1a1424a2d8ce51a36118c30c9136a9b7098412d94d981820f7a9adcb4d16d62cfc5ac850920c14b3e8f08ebca3db477c31f4fe79fe63f041318fe6965f346c1248c22864b027419280c705ba0ad431d886f013a014c19280c7085e0b741588067055e34ec06080bd07760f2c03e86870b7a161c2c486d1030e06249ad854529922cbc01791ed0a024b3aa64cfb303c22cbc017535b885e14bc27f805310de01f4a71802f03c20bac9674325864a190a967cab115fe2bf456a8ae715f62a7c173867d26b54a9e309862d04ad3fe656184bb15810c9621783249f670baca6c4f9da9aa1b42192c3250c7d2b1e5638aef09722b4a40ec1b102810c9604e92cf29b616242c3805310de01f434391df1d920eec19294d50da2061c2a284531abe18dc05e82bf165e00bc0f082eb06764a9c40e4b2fa99214c240ec81d1e7a27a2192c86f02d6537c06080bf08a60db404686d1030e062427f94e50052135c636847929ce08a485782f9064a0c5c7ce8f931ff23d0c7d980cf165d539e26b81e105d60cec0a154e580a621bc03e802f29c7135c0a194e1a9ba0ceaa6fc05310de01f431b82bf05820234368818909ae04ec0a1833b061e107ca6ec11d02754b3ea6d809d259e096a988c67d2621536e75e862b1b91534e5788ae70a262b7a79ed4d31e795366176802ea9af0afc11254d5a1620232a69c239045a3ce2a68c15b03153fd67a28ff504663f72a65c473005e040c24c527fa99628a24f8c5c513e1318e93f8c62a99f2fe43ab8b4ca99b027421a4e638d06398a962d2c5176149fe25e84bb191142966308c5d185a30ec625927f21493fe67fc8ff306ea3eca79ecfd123ea3cf2a65ca11202e287aa64c4770a01531e06f80e10cf1531626a86aea97752ec7e882371e79530e19b8328a9830d2c76e4d0594be084468254bf81220632a5ed3f30d4952ee11a823f1e7152ae3609054993352ac21a4c25984a12dc6174c6598ca12f42588c7098cb326425b8c64a9730eac82554b798761e6c524525da4ba0bc27ddc245082a180a1b7c0b301620dba2fec54f0bf9207679b8f991f723eec7de881d1f5952d6a2986a2a96714442a254b18d3a16eaa57c6bb19854e9e0f993a6a95b20b422d5473a8e609eaa55c44b1c5517862f086ae899f133c2a450ad89a642b29e8c46527a150661709419284d4ace33e92b2a95314145dd54198956506424c54a788820a9c8c051b58cfe46d2a0cc0ef20fd4a7ea0c857e8ac7158c94f54a5877e10c2a48c6170d7619fc0f987a920e6202ca4854a38b9a2982a50c3b90939160e30d8582a93f1f643a554978cfe525aa4ed2730afd481e2848a3ca1d7481c87545838cfe07cc3d4880b20e60bdc17880ef0caa160c24e548d8c2e523271ec4b51c79526e2e689e8a93320b422b549783e6391a939c80124e552562e68a04a2cb45943544ea58d223a92a49c44508355246875848105ed523e30d861715a152363519165a0424592a45c7e91089522634c85dd0d61521e34b8cd4a8c351843c353dd83e64f729e0d3c11969521604c8190a907020c06153af83e64ebaa40c5090a0632aaa21c5e928854ebe9d78a8aa8ff0ce41c2547d8a9a20ea9c9c6992725160e1d28582a8f714249eb5479820e133424c54778a9e17faa3ac1ef28d9412e35d904a84f307cc912827928e71de440b54718a12140c5a1546f89720eac944546da70e460c8b2546b83e651a6903916484871d7c1214cef8d7a1aec677514d8f56153c8a6459f8422167aa33c3bf287946d60f991b4a8cb0e7c1f253598cfe4d6271ec68f1c79518e20a83a50861518683d84eea8871354a21545f83d22962a2ec0b50a5d516e35d8d1aa8b30afc111545783921b6ca2ac76918bd51260e89448a8571b4c3dd83ae9cf31a3c73c53d5874a4f92735c6bb2855391e735879105e219443258e4694874f5463585d114854e762af81fea5c702649714c6398c632d2962cbc709722e82244d26f0911321e1708691060d2cf6163837696672ccc59e8b6909722d2a599cc87258a12fc5994c87967212f45a24c77975212f45ce4c6d990e31dc6318c6c990f51549ce8c86a8ab326c65984b718cd321e64384af19a531b665184b318d9514e348868d17a1514633e87ae966b12d459a544f896a2d3a968cb630a262d62806c67d25a13ede29a853d1f6d3ed67da8539201951361548dd8a8971a443478b90a0ff1a0c83f4e6b90a239aaa24c2af04b1511e34786911769511607d88930379510e19c86b6a88312d425f8c78a87f176435a543d820e132c24f543b820e0642a1cc4ab093d4cce2308657266550de34784b726c150d60f482f0a86716eca18c45107b94cce999849ca85f0514278542d83de2792a15c6bd19f150a60f49386a84f1a449b054258f5e508e3d8837a830706e4a098182a8431fcc57c541f84d60bdaa0ec69117a5506e81188470caa3ccaa0cc64b240d505e027809ea82b03bc255930ba6161aa2a09c6830e761cfc83986cb0ca20bcaa08d183204d05f6285817ca81f186c3f94f038c363c0aa06c9c70c3624eaa05c46709d9489e913863aa1371a6c266909a9e0707cc78154098d3a159433c5407818202d416e863ea80b07cc0f789e6a807013c063809ea8032d9c2818b5ea7ff026499f53fda7fa) (ReplayFast.packedGroup 6 0xaa43e3556f806601925cdc6910d1e2e6a1a1c2e7068555b60d68160aad71b944115569898e1522ab3d13d0e8547ce0cb91f302210bd617a9224aacb0a6c16755638f861c22ab0c04b20c608127dbd2b502453ed67db8fb4aabf075c15b8222aabb11241ce83e4aab7330c2638d0a8c4f111c313555980ba017c185555788561402aaaccbd098e340aa0dc2bf04514a7ea0d8647253d506ea0d86a4aaa703dcaa8c50d262d3bfe2898efe8ddb1bb49344ea58d063a92aa7c43d08b1431628590c4aa9b1b0c5c3554b8ac216eaaa4d3010c561832aa3c365071155160f88756aa87141c3d7551b8a9e200440c951b0afd48761a3921ca29b19fc8a6554189d23ea20a4c05b029154fe8578226aa7b16bc6e454ff806a03440b6815329fe019294ed29d07ca51940168317044d37960d284a11bc954ee1ce905f217a15841f241df84b6095c0ef860c8a6f14dc0cd81bcaa730674089553789020eb2a9ac55b0c1d54b6a9687b0aa67476ca98d15d2049462e347918aaa5f059401a92aeaa5b1e74a93552b82961d4aa94c0f722fd549e1718342860f0b9c183519f8376467c0325525878a3b6aa91c1e32615548635f82e30dcd547e3c486bf05c64ccc3735005a00a1682a8ec2e706a20c1aa8dc9b703c60914147551985ae190a93cd2790b21545e8ce8064aa2b06cc1b854778b6e535a21bc09d086d17f630b85fc936f185ca3b49a1936e2682990c6092641458630b91609a8706cc6a153458d064d128d4c69b066e46a241cc2ad107147a633e91e88dc301743705091832a42426e6c43d1b99544e0cb8de4aa230fb4a87c03900c9508e0259096a83f507c138c6c504de09c4a11541f8f5e1ea43d89073283e0dea9e7c67f279d44d633f9134aa1b03dc8ed550b898e1262746ce8d0d4954261599354aa0f06e4285853eaa0b01f40418436aa0701fc0418500aa0318c432043bd8aba0ef483154ffa27a1bd2962c3490321161e2c392c4a9fb157c0fd858c9fcb18a4318825e9fc73f946304fcd9f9a3d341178fe2a9f70a5414b82d104bd309e31693390c7d09d61248274984b309425884bd184d47068e085fe90f31b7443c85eea9ef43eca7b54f9879610e20f6c1ed0ead53de2988544a9eb098c1bb54f38d7e1aec61054f18d7e2c7aa77c6bd0d7e302aa76c3bd08e21272a75c3cb27c953a6314860ea66b4cd412b54e7a3be19020c3c18729cb1c9421a54db8a1229226dfc6dd011a36fc35654d98eae3052a64c351162152de2e885c514d952d6157825a93a71b444e9818ca8b714bc27f5339855e0ad4307527f8ab64da431490f10c1d487e1578256a403016483151a18bae468288dc5c7146143ee05e911a90f3440443c82650db1436e01f80889c6306ac85d4beb805238c25f3cbe717d612f45f74be789762f9a843ca3f042232ba271c22f09c53b5e00787c69bcb033c08941bf85ae0a5a0c3c1870d0e0d240df86d1210e19bc0c28ed6837f061c86d81be859b0ae412f41bfa6d20d241b9886f00fa05ac34386d10cda05343568591085e02341bf86dd0ce248040c5859b024e06542f980d524fe14cc0df87430e9244f437281530a5636fc1308091051e0b346af912d1bc936fe36090fb1b7d4806217808d0d82445c04e825d1b7d436e0c3834910de1a1c90f86d1029a436c90052e58bf2093a90fc187069221bc343921f0da2053493fc13518da1c3a90fc187240301441a486870da2480404e81fea4030d240c59117805a00a436190bb222e02fc8fad113011947b60d791ce98ef11bc9f8458798ee12fc2c35083a1060bc2858c4ab0a9142968218430a1471a0c972503f865204bc1984187830e4f9478884309fef0b0431b4fe9889e0f7a7f3c15903152cbe5978afe9fcb308c1a88bd49f93031c8f64f9da07e1d5a75ec55b1d7a184c0e892a69997109c2184ca98c3229c25d0d3d1199632a25ccc15b09f9161e5cc8b9d09762e820c3c09d030e175c9b4805303fe024c90f802d0e010c9634e8fb30cf10c8659f8f351745061e1928261030e190c90b920c84e7324c2e38a38830f0c941308187018e0b741dd94d8830f10bc19283210c7e014c3438f9d0a8a114c0c385890b0e21bc03e82731a76477c31b8d5f017a0afc1dd94c9067612247f2868b9422287c1a88a2884e70c9413086870a9212ac2a284530a2253542c385bd00fa09147e482bb005200b41e580930186149423c911d0d1609cc3f588470d4633146728463094d09ce3b987df074a01f40428093018614948528fe704e653727f3cb4d25122d8a190c42f06413cf60f4908086430f2c190833b0b1216f4192886f18da135c7f38ff31f823d0c12282391e793f967f28fbd04c63fba7e4c25d254e3af279ecc6d24fe29cc3cf88492969122679e8f3723ea3ee2190c3cb064109ce0f482c704e50c862c3805300fa1a1ca6d83bb1f66122419090b1057a19e499c836d044a06cc01484ff08f112260468053064a0984a6d83bb00fa3ecc3968d3b041216242c383a50d0e135c6368fe71f920c5c18a867908c2516c2de886f297a211c3ef935b1fd2428c2444fe990a21edc4269201296e292461d837503d209025f3c4bf17cd3f267fb8fc904c63fa2a40c1e90ead4f06a4093c0a9c70cb40738678a16342c431f54dd94924a2452c54db80a60c9426b83bb0b12161c437807d259e)))) (q (q (ReplayFast.packedGroup 6 0x1ca487f85af1a820aac0e3821c89cf34e416b92c105f2033427380db01ba34c469a819d02221cac3ec8d58a5831a1419d8d4c9ab3117c29e8d5d026a3532273cd390d0e4ad469e82d705b20b44273961b0c7235a42208d590fa211626accd691a5a00ac011865f0cc61984130917d230a021c69482810c1e351415381c9049e17e46ac844b2086030c27b811b01d9139e6968d390a8a358441485390fa61f548a88747033600740de816d258238846a680e309cd4b0634392b50d0a0cec17c811d02ca378c69895bd026e03dca898dff238712c45b44ec38d0e4ad476180372c2d3b0e34392b50d1219ec13092c100ca1bcc37a86fd233646143a787d92c3a3c8c72c8e83010e08f46ca82811d86072422c845f03f202ac21e96052386093ab0ec43f08b14b066e98dad1b52373c11e92c0ac37008c3318661208206c40d680ecac3320b422c5617806a36b2b0ad12d224a0a52b09c44710615846342833b1de1454e016802122a5583eb0783eb07d20fb478e8d65026e3bc2b07c3e72c1e21bcadb8f0d07f23552adbc0532b6d583e31d83e70d0e1b3c34482d12c22583c21a82950c120e5c1e9801f04bd584678683f907ea355478481371dc5583e343868900b210d41cb83d2ac1b0a9c861554b8c52552ab05d60b1f8a3f741178f44ac17582c11b82311e6d582e7dc823d1e71582695b955f29d13fd6a5d8ff4ac0f2c2c54b81f317853aae2328eab09d95816284850b122514b6296945b018557fe0748160a50f2ecc5fc83511875485e6018bb906a2310a358c9ef13b2288a00dc63b0c56006c35786690a92149c29781ad2aad14a635f8bec8037134c00d90670a4d006e31d862b242e190c00d8529035a030c06386b1251a10d2358c529035a006c31d862b250e14c2294c63b2bfe10ac269862b242e190c36086b1170d006e00d80272bb214a41e95603819258060268070abff134c29352878c86149482080c7085610d2358c5010a5e19a433980b10d62184c19c9286abfb134c35755fb8d4257cc0c355f988c612c424355a781ee569a83cd01920f2405aafbc4c30a9157d61e28f21231154161e59504abe7020c03e83c10865516e05d80b7010601fca2d5171854a1b827d1c07d0046006c03f818d02193e1e33f91c28737142c1cd4f81a2e23e027bacf751f4605cc7c34529817602dc8ad84c50a5113be23384eea84b142c35f81b928493dde0b98f76abe33d542bc8f60abdf0ce435855ed8106020430955eb82de06f2af4c49507a5579e1e085e50872164caf2d03b0c850bbe016802b05dd578e1e59278a8eb185ca3a52f1a2c24f4c40b864b25e12fbe2e5868f27d525ee5f7897b0a1225da5f7c50b0a1a2fbaaf0c02b08ea55b6280956d09f5577e618850b130d4fae9f59160ab2b172caca55dd8d9256862e695a0abb7142c28489a4a7df4fbc4dd45238846148c27d55d98102020c69d52e787a24b9aaebc55f03f63b22aeac2e501e20bca2d2d12d0b4a183aae9c50b0f5d572634395c8aa27207c6ff95131ca95746160860eab9f109430655cd901e3cce79986550b01328e342868919462d02ae5d23b059d570e84f85ba839b071c0e682f08433071c1178218ab5b1a143448c6ca7c332ec0f78a46a7b3272c0f789229a431a447c2938699474b2c5a84ad793f22d940f58a82903f207cae184ab0d0a4b2c2a48b50935f016469083d293334f649f08ae8903f570c07b881f194612f425d89990eb626ba40fc0ef2b861a1c3428ad70976293c66d81ef2072207a56bc0ef095656b4ae58ad6a207440c52555cb8d0e40e42a493d9199d2b5e25585490d0e1a146678cd3253e186c81c8ad6ab930a2410055c78b02571632a82f0ab871a24652481f840214f471d46ef8dde207aae0c687009608140e882010d9e21bc3908292ab7f1b3c2048e4b10de0a4aadec6870d1232b451f81ef1689568e30d95a2ab770a7410b55b3a30a45624e4c6870d0a56cc4e44ca38d0a328a825c6172095328e5ab86850d12328c07b89b29d1b1a447464cb3938203dc65955b9809a2152adbc6870d122152adac0bf208156ce3438689134a12ec4de55ad89561a14ad695b3149e12ec2a48a4aab671a1467295b189561a1c25d85cd0a92333aad6c6850d1256b465155af81ee2462ad6c6870d1232742e68a3a935f1a244d78b5101ee326aad5c69d066156a617182490689167e34a859eab4f143483f55a58d1240c2279c1eb248d0e8e1d184f308594d3607791db09564d32793c5011e4e13eaad1c1f3253d56860f7929eab3f0f2c24b430784220c1aacec6cd051e36fa713c1cf1c4d566e3448f0aa88b033c0cb9444ab332aac53b81ef13ad565e8fa8397011956569ca84bd27d553a62b094e8a0bb09ac82e559381ba038427e55918c523862ac7c6cf03153dbe0bb816d1edd5636154821aab17066438a55898576097aac3c6950422547284ad01706a24252ac2c6810a1a1eba7c4cf891c1e05dc6ba4f8982e605b46bc4f839eae3e0c0b78f8893cf299c4fe81f313cd2dbe0f481eb16dd352e6a58b0d03d22a626a5c1ef03d629d20e1c17722b2352c0e15575806e55d2ac1c23f00d5560601b8064aaff035408941d583aa389aabec3490319428625b868f0ba21a8c8509434aaf7361c3a55579832e467aabbc1d70b520892abac23900c555ce0b3859aaae3) (q (ReplayFast.packedGroup 6 0x360c6c7813b0d1203b4410818502d60be44218df51c4a3bf46bdc53d1af5210e08a81c904ce018434282d7108204ec34480ed1042061419d82f904c2210c6ff8e2f12ab25543b34843822a0724133806102761a240768821030a00dc1308d991bb620bc3b4876f233a1f6403288432c1d36660cc826700c21a1416b884102761a24076882102d60cec17c81150a7a06f43a291511aea045a6c7c2f9024e0c546da8dc11b620a946ec4d8385ae1a14420833b05f2099c140811500c203bc09d83151b063afc7518d7985463762571c07922e10e860e482f90ece1c8c394917d21fe20bc6e08311074236c24aac72322fa20ba420ce49022a099c1408eb30392016c420823d1de218e477a844112aa1bccac0951107ce56dc7714955854e01e4130919b0f8e093c0c9819b0bf204fc776844b1dc9210608a826705023acc0e4803704c2018c37a86fd0e9e1f640fc88411dc610bc772843d08b20f9cadb48418af23bc431c8ef507da2102133c115006e0b5c13380650de645044aa8d890d0a0cec57182f91ada363c0978d7902ca35c26c7cae31ada364c6c1c81f1aeb15248e14ae38d0a0cec17c8135024e364c6b8854915c635e24aac26712a92b8e8e18197022d099e342868707ce583c2f58639022a0b5c13083f715c6099c34286870bd636cc2d786851d323a8c19d8135025e0be46d88de71c4638fa133c26104cd2b8e2ca8d9d0b5e35fc1178db315c647aa4aac261227d2086027810c8def553c2fc840d8fa21ba420e4115822a10341f386f7051256dc73d46f787ce5392206c11501da1a24130840d0dee25547288d8f104205ac0bb92a91b892556130843512aa44fc6bc49558d0e016410281cf038a1a2413e915301da09846cc92a9227e360c6bf8d6d054600d403286f30dfa466c3ec824f105211644aa85ed1b2a02a46ba904309b253fa6ccc6870d121b3c130816b031a20846bf89550fa64674035823710ca36624aac82908b2365442dc43b035a04fa37bc6891c7639ec6be882102d605dc6d684e780ae0432206c115051239ec2178115051239ec02980ed0d1239f42068065006a36b404e810c881b10f486e411585a20b5c13083a500720454853828907da01948ce86fd0fa61034aa78e7c881b0a2403286f301ae0a0473480ed0d121f644148e8309ce48a404d845f08b2043493e8533088236b47098e8b081a255419f8e7689cf136427b8e13032a1a2403294ff0de61be46d680d70e8e013c086816b19d2054c74080d50252378a08ac0391c76449c1f68d79022a37f209fc6870d9e0b64744871300fa44ba08ad5170e0503b6343868505ae4ad427380ed01b6037409f833b026a0be408a8e811bc6384c71d87670e561f6442d41158d121a1c6ee801d00560f4c076868505ae04fc09a854907ce0cec17c80db09ce033437b958123861bcc37e91410fb2045442c8dde9bbb139c16b8685027e0cec17c80ed01ba036c37b8ddd1c5237e43b390530df20fdcac04ddd85ae1a1409f833b05f203b409a80db09ce033434386890dee0fc4ac086f30dfa45043ec8549238604546ef88431c0e08f42bc8a4114ce12ec52d48438c72382c220870c8def0b5c342813f06760be4076813501ba036c2738e2f2c3e37fc4219580827f03b406d84e70d0e4ad4738813f00463a2421d8061005600743428689028258741e986f71dc504fe05f80ed01b637c406e8e210d0e4ad473884e700c200a433082d1027e06cc77684fd02823ad477195111bba1bcc0e391411d321d9c17c92049d6b00ac00e86870d120ffc1e94ddd89ce03b406d8687256a39c406e8e211c9237c403b803700b6033401595110de61be43698251071e05bc7728d8907ca417c14094e884a3067482987330e8e044c6ee8152827f37c432d866306563b7c1118e99045e071c12840eda9c2198c330811b01da1a140d6813f0d12151475a84d69d8751dc8b34eb585a200a4a7086630cc2046c07681ab0cb60b5c34284e700c204e419d8331044a06b43678fe707ce177c75a8ec2a9c31a1c95a84e7027e008c744843b00560074b108dad006a538421d86870d0a1a241e98e7b0def0fb437b9510ac431a1c0118e8900560074344961d07a6588237bc6fd0fb21bdc26b5621889210c2b0ec4e7006e10eca70c3e721ba019209fd4e109ce018434392b5019a0b5c7408037258e0be408e813f1bfe587408890530df20194b0fc4e700560074343868907ce0f4c1f68f08ac3b0be405381a31bb23bf41888ea2a58f1a1496354e189ce0b5c255854929c1585e01a8d96a9c30184a7055bd9ce236f4ad8d1c3103d53862558687256a1a14b0b91c329c239c2273c01d09ce392cad851c38d0a1a24b0e91c3095a12d45a551c3ac3a1a148e195bcac3b1a1c342961d2b7a12c468081ef14bd587634386850d1212b425a93e0ac2f1a1c40f8ca31b5a36a429e9102ab630b6400e84e700e20b5c34392b500461a1434482d10c76585c31780c30236587cad8961d0806101c19d8e711dc63ba474c85790462290453384b1149956c62db863a99371a143448c9b149656c4669561fac2216dcb0ec65b0cc61984ad5832d035604c4076561b8942207ab0bc63b2a2700ac6acc45107c931d62588c7489cf0b5c960811d1a620be434392b51a7a03343428d3909ce0f9cb0785eb0c72065c08885951ad2) (ReplayFast.packedGroup 6 0x3b604381311c91021e06c80ed0d0a1a2416c82d7022a0be419d92c1010e01240928071021a04cc6f883e702d64b1c0cb853d19d20596691874a810f0b5c342811505f20cec6de826102ca362404387050e8e05dc06c92c10d0e08646f8812d258e1524ade8ce903263eda10cc0870e0a1d1c0bb803b0d0a1a240cb8e0919d214cc963840709ad059616b8685022a0be419d8dbd01b24b04144886f1ce21d6cad88407258d045606c82d704c204541218267258234c40cb8219027234b41888e23019e05946a88d290e460a04144917d1a8a34f40e48ae3105e10ec21f8d35027e06b46b0421985ae036413382431a624b0410c811501da196c33186cf05b20b4409a832b094a585411283a1005a10ec1f244a5843e3b0a1d0c1970d1201f41408821030a35140b58d3500f203543b386e122a20a9c3a28d69037a357c29c8d6084cf086416c8267008e013421c4267880e01c2121c21901b204b412142198a92099c10c81150742049477495ad00da0cb4ade43a184ce086408a80ed0d1204f4024810d013a0cb436782d92c2a0a5427581d71fca18ea10cc2190281099e08a80d90d0e1a1416b833b062a099c6ae813b1c4e34f42a491c30a7a440c651426782620454133833d1b95099e098868505ae045419d8311062a098419e8dff04ce3bf40cb80cf02ca0a04144886f0e461cac75f8e8107ce45f43ec81c9105e38bc4148ae310b63c6219ec6850d121524636824f849e07de22881f6865b1a1c28f41f7a8ee16dc91b411581b2196c331868505ae098408a8d4103ee3a8c74c833b026204ac1988db11bce207c71184a11afe3a9c4378d43049f102431d41f7826e3a6208ac0d9022a07dc10c8243825e353210cc2d701b24b0408f813f08761a1434482611aba152463683e70a7a11746a687d1024e461469680872b6234a41448d3c83ef0454092812b1b7a045416b8125025a152409580d905a23ba436782c304c256c4738912704fa06446c48eb302ee021c01d885313921c0c8d3877723a2170c1219246822b045402f80d90cb6198c36786850d120b6416b826103ee0cec198824f1a6234a40cb80751c4634b47d181351aba152429e82190c7235a41558441036d08666ae863b1aca357c10c8d60849f198c32d82d70d0a04540fb833b066204c409b826104ce1b3c0c886850d12152429e824f1ae236840bb881f134612c44e0424f8a7a152402f8261032e0cb46b6824f0c72392c6eb8031065f0aac950424f8a920b64130863b08a2482c09f8d5f0356093a196c68705b20984ad88e23103e35f42508fa70b32365420481b32081099e6c98dff1c46372a127c24f019e388c7c487651b29093e6e98dcf0433128464d41f781b2196c33182d905ae098419692c11b1237c47118dbd009201c42018438822b036432d866305ae0a2408a81f7065a4b04b088e7110de101c118875b1dd214f450341f78cc6197c144828103c2196c34282d706760cc431d82d901b20a240fb828101da114409f81ab043234c46a28d651a6a08c4197421980fa011c4378403005e0e7421841f780fa34f46f1886f080e04c47408dad0c76207c2508d5f1d050456144828101b208640fb81151a79086614080d90cb6198c16b832d022a4b020fbc1f7050218e419e80d9022a34c46a2821900f2110409a90451aea357210ccd311a8a34b40cb80790882033c37041f78c720a0406c8d69022b011cadf40d981da1a1416b811504ce0a04420833b05f20364188831303ee086431c824f1bb20cf615182ab1d95093e02d8e8f1bce093c7568079032e414ca53421983ee210416b868506760364189831105f2099c1408115006e03b4130960f2b021bcc37a914122761d3c1278dd904320aac1178595038e1ddc0fc8ec70af23b2c75c845111ad093e3448de702ca1d9c6d88e17030a20820fbc84105ae1a1419d80d906220be41338281022a390c6bc8e3e81b30b5c342884106760be408a8037108604bc09a80d91c9a36a46ef81a3019e044482986f903ee583c72e823d00d107de420868505ae210c09780d91bbe04d46d480cf1c9a068c6bd833b05f218e4730844115c503666bd80791082210c0978267022a00dc02d80d91bea066415281f70c72382c220916d233a0194a8883e72b6e37e20fbcd7b1082210c09780d91bea0a940cc8115039201e4133803704c2583c7039581047a1bcc37a814923361d3c21d882f03f204fc6ed8579035a37e4701842f088637ea06cc1151af6072403c82d70d0a210419d8843026a0be413380370cf609840cb89551a3a37041d082a51b4a093cb078dd32b0208f437986f51062466c8a0874f0876317c088811703ee07e409f833d01b2476c2b681ad0f0e373c25286e6849f01e402d86391bae110486f916d22fa467412795110bf237142178dc692ab0454331865b05ae1a14420833b108604bc19882f9006e1a1c4aa4d7b8cc6196c16b868510820cec421812f066204d417c82670502045401b86871bd636d4721895582ca414c37c806507ce583c2d785ea90870b5c342884106760be41338281022a018407686891b06363c09d882102d606144218e1b1bd63afc6bd8e429087099c030868505ae210408a82810676360c6c7813b0d1203b4410818505f209840e488431c9a377c4aa8e0e9087099c030868505ae210408a82810676))) (q (ReplayFast.packedGroup 6 0x98c7b383fb00d61bcc8ce914121fa3d7c0d781ab1e9e3d4425090b32a71093e08b8f5700be064c89980771ea206a40d5824e863b158430485ba84c7045c7ab8193036206cc7a792411ebd093e33d8f5e828f0fe42fb4121835e06ac4c58f4e822f093c08b8f2b18ba051a08bc121049e016c0d88f67035e3d7c08b819300c64674131955f1eb210fc6b8426398ba093a090c24f017a02dc6b78d6d006e00e47aa8f61039e0894111869d063a04846a8424f849e098a429c9a31ebd098e7a782631ea5093e429824e8bef10fc0a4426384c60e8e0fb8f6a84c73cac08b81930882098c1d18003000a00dc3708f5505420a9c7ad8447a1e23d621d1c11704c6064c1d18063001e44a21d1c05b022e064c131884b22663d4415681ab1ebd093e0a38d6f1ada04f41868317049e0e7ca3b8d831b6219020a3c0bd049e088a08bc1471e9e0e8408b41478746051c08b43a3aabe3d6403c80bd044600b400f822900ba02c408b80711ea60f9c2db8ca31b9e3dac7b28f5f054e110429e8d872b15051e0a380b10b5e087c7b48db11eb608ec7aa804b0b3208142ac84032ac1051e05880bd21a608941148f55005a360c7b4823b1eba3d6c19985f705b9045e05e8f2b022e434c1148f551ac23d3c7ae8311028d045e08b8360828f051c7a941179e5602f411e8f551eba1bc418a83111e9e045c7a9426385f202c405e82232abe08a40e78f591eaa01e415383a31b56098c79543a385f202f41118229049e045c1b0c5af1ed1051e08b8f69017e35bc6b68f5d0b5e4a7208bcf2b028e3dac08b823d1a3e3d5208bc1471ed6045c17c85b72835045e7958193017e0d847aa80371096018c7a886f30dea06b48a087bd1ece045c08884a1002a3d9471692991ec10d860a38d1f1ed5051e7958f5f032602f46ee83611eb608fc0a3882305f21dfc378919d2aea3d521b0cf2b07463d440d68f67088e37740c980bd016e016c6b78d6d06c208f47aa8f5d039e1bc489282f9062e0c342d9867901d635447b0926d22563b5c37943619ece111c1b082f923e23d54418c8311073557c03c8f5886c33d7c7b38447032645543fa88390b2a449444488311ea9051e1ba823f028e0d8268fc0bd0b6e434a1d1c10f028a06d403b8ddd017e18747958d6f1ada347c01681db039e075c7aa83e5047a16e441890af088a0e8c7b14d1f9bba3cac22080d500ee064c05e8d1e9bbb02f479582a7055a0a847ac8f5f1eb6075c0d781ab1e9e3d448788f55006e08f4918884a9bb720dc3e3800724c5375e90580c30566479c7ad4625855610ec312431f80520c7c6de4dcf843e35bc6b685b70b5e16e47b582631ed242bc7958dcf23da3d3a6e7c1cf1eaa00dc11e81d71eb20a9c03c82bd004a36ac061843b089e3d9c0d283f9029136ae0d98f532c263d9a131c1d7039e0af42b2802d004a007c03885af19460f642018f691b6e163caf8813d0bee36ac13143a38c1e0e8a6e3c8531e5537062db8d589b330a9c7b5829b1eb616dc6cc4dbd835e048a6dad55f1eb136c61588ec3044936a621e838f0839369614e8da18c723d6a15bc3e707e60f7c1ca8f60829f0adc7ac8079057e3dac02e82990882053a08cc1a300ba0c0408c916d232e469c009821c8233003c00881189b3303247958f531b323d5c0598225005a02d41f24d9daaba3d8a6ccc079032e0a8c1178dd91062490417c843f08823d747af8f671ed6218e1bf88629b2f066c7a94d95858636240654d8f887e48b26c4c0c90812190a6c1c4090b5e416c1ef4d7f8192030a6bdcf531ad2016c0308f6502860c541898f571ebe0aa40cc87c70006365a6bcc199053e1f1a6b8c079054a45b26b4cd691ae235d60978f5c9ad304ac21e84411ec63dac041839d2aba1c946b4869d0b6e01b4a6f4d71887635bc6b68f2b02860c5418c830f1eae35c411b8f6908823dac2d394649ae33cac17c843b1eca35bc6b6814306320c3c1898f5f07ee01aca3286f30b2a44ecac64d698876020c21f84411ece3dac1ce83dd00de357a6b0c22f1eba0c547ab4d51873241b26a6c6391ed535166f792909a6b0a6414d829d05423d647ab95771ed534c61bf8f5c9a53048c7a74d1d88a218ea2fbc1d7039e0a442fb8d28849f073c00f8f551a3a093c0384d2983ee18ea131cf591eaa3d6c14882631a5134760ed81d71eb2078c05a80c91eb60a441318d1d0812100c7b4858f2be234a611d89e09a3b00b41ee4ca3880e326e1ee80b500e109a6131826898bb0c547ae4ae387ce1c924e4c2a72395268e1888f5c93171d9c7a8495588065802463c07924c122de17c885b9eb20d9e1b38f5090a704dc7ae484389ee417a420c597046a0a743bb807900223d644c58217057209843ae825b0f5a17b43104777853a017c41b90e9038a072c130872f1eb11d9600180111bd11d3e3928f628e4701ac795467b918e3d3a2b6cf51032a3d4a252cf53032a411c7a843a182563d7219ecec52a4d0cae200929a81230d2c048819085a3317460f835117a1099e5e78c5906a2306a121cabf153e0d445584219a0322f3a09fcaff15e212ec56a40ed9a920dd46a840d9916e553a043c0d9010e03b469c41158bd618ea076c0870d0a0b5c076833b1c9103b607680870cb6198c09f8137025636a472a8ddf067a207c25083311cb206cc08a413f810e392208ac44f027d) (q (ReplayFast.packedGroup 6 0x16548e8875924a20d747a945b3889e11247b384e91ec515b616a80e31e9e068c02e82450ada44643fa802b0c4e3dac62e85950b6642f47b185f90c4115b6015843b0ada189e2db83e48adb10ec7b584452a763d8a073c0e31e9e068c03c805d05aa1ccc8c080e71eae0bb621d802b07ca16dc129c4411ed5039e39a80ad0eda1cc48d381cb060220bc10a82c70f01038e01580e31ed635640718f6b01ce03946b78d6d0b69038e17680e701ca35bc6b686271eb60abc1588f591eae094c3aa80e30b2a45ec1d08f2b046e413c7b440e384a60bb43138f5b05623d5c02f80e31ea215b403b82d50ed6437a62ec02b07c9094e0718f5105da189c7ad82b31ebe0abc7ac833f05623d5c0e5856d01820b54066802b22fa44f412981570bda17e426c842d1ec5189e17680c101ce03940158d6f1ada189c4c5cf57094a0f92313c2ed016600743138233046a3cac87b8f6890a7349c03546278882017c2b682ed01c63d4403b80e701ca0b5401591e30dca189c7af88231ea5189e06080b30c4d15b6071856c8c4f028c6b78d6d1bae3da482783e48b733d8c2ca955c85db0bb47af80a306e20c4c7ae42ed85da039c0728d6f1ada16d42dc4607814608d411b8f5b1afe3caa2dcd51305db3dac30380e31ea201dc16a819f05da3d5c02f876b0e2a05a48f187f50056214c7b385b90b2e3da4aae83e11ec6100427492911ec116e616a86270bda16e2429c02b1a8d1dae2228d9c8c0f3dac1768f5700be038c2ca85b9088217b42ca8f6b1ea2067c03b82d522ed16e60718f51033e0bb47ab805f05aa00a412f8f5903960cfc2dc882f1eba09840958f2b0882231c1178beb1ea916e603b82d5019a1dac8be873321be055c22284d920be3d8a176cc5d05d912962d985b90cf10b5616a84a510a60b5401582ad1b823daa252c2d505320bb6014822285ab3d5c14e8f5b0146008c14c82ed05523d7c06182a31eb200a439782d51d510bb67ab82a31eb20a747ad82a91ebe0aac7b58299019a00a40518d6f1ada114c7b3837106da097c17c82ed1ea60dcc1bf86070a72538c19191f31e9d10360d384a506263d7a18fc05b0a6a10fc3e387cf1e09076e2208f63131617e41c7840c828f00b41f2955d1ab20f8421d844f1ec63dac7b3807b1b063d5c0eb81db1eb218542fc8147080a10242008f651e563d8429a838f081a3c120a3c1d71eb20a9c0e78f5503b63d9c7b48d871e5608f401b8147034a069c7a7831f1ebd361e7b48f670806101c7a985470b1e57c49bd4d8380f6113c7b383e700be0aac7a9875d8336363a312c597055608dc10b875d0f5a18926b0c61d038a007c2ca85651ac20be434e821f0b763d5c72582ab043a3cac89d86f32a223d8420094e49ac300a4051812288b300a40518d290882165402e8d2f1ac23d5c0eb8f5900f20a9c8f187c70fea1f3c31085f91ec62b8c22c4d619a5e071401280a30556358403c807b1eb23d8c15781d108923d546bf8f2b045e085c89d86f31b653586155805d08820714051916d234e08741808f5d1ebe0acc9404d2f832e3d4a26dc1a3233a01746b88f590de6003c3e382a91eae16dc89643a38346017468f83990de646748a08111001e328c1d143999ade35b4a888f61073201941f383f909b63da268fc1a300ba000c002803702223d548a891250b6e3dac651c441055a45b2622cf5f03323d4a42cc3e710b1262e7b1874f887a115a20cc45101460ad49058d7e849f0a740e382170eaa43fc3de824f1ece10fc8eb826380f61d3a127c4511a7e4aec1ee85a71ec20e3494c8f68835f0a9c97241179a5e044e1ce83950865028e0898f2b01460f9c0588f5d026e3d94b0083e91ec1044e05180bf07ee0fb44c58f648147045c7ab80a3088210fc21e8f6b1ece3d8c0d881b3035a0e747a78f5f1ea20c040898f2b04c61d9c11b90531ed21be41958121aa223d82089c0a3087a3d8c0898f650233101c3924113822e3d5c051843f1ece06cc7af81b11e9e3d4c0d690b30a7a3804691872a8147064c7a980a31ebe06bc0d581b31e9e42cc7b381191eca128408984190e5504661278dc6814704841278f2b01463d4c08b8f5700be064c15481191e9e06c46c78f668233045c7ab805f0146064c154916d234e0c0410e80130dc1028e08b8f57017e01ec03b80a31ec63d441ce81a9035606b47a78f5f1ece046425083dd080e3d92127c1171eae093c03b8003001e3d440d481ab1e9e3d7c9578e00849f3d4c08b8f57049e3da411b82631ece17de03586fd08331f64414424f822e3d5c1278f6b1b4a093c7b58121022e3d5c0c9841904663682127c1171eae017c0c980bf0556084e8b6919d2a223d841ca8c44841f3d6c6a68f68824316540908f2b1ea6083c2048403080e3da47b08f650a7a347caae81171eae017c0c980bd1ec60e3c22b87d30fa21f3c3df86e90f8e4a6420e82a3053a3d542f68f591eb6074413e8258841f02fc1f141218b2a045c7ab805f032604841278f111ec601ec1054121822e3d5c1548213041e3d7c6518120849f165408b8f57017e35847b28d831ec237247b482370bee000c1274d83822e3d5c02f81930072544412786f3042245043e38077001e3d4408881a91e9d358608b8f57032610141ff8f691ec208dc01c81491a3f01ec6ce4ca3a20e01aa4c5ce2d1ec117de08b8f57046e) (ReplayFast.packedGroup 6 0x1ec6988f5f034e1c543d686232c1a17b4a5a8f5884c710047b084051eca02947958d97063d093e061802707bd045e2ca824e8227029479581170b2a044c176424f814a0d747954113822e482c051859702263daa08bd20b014a3cac01180a31ade35b408b8237047a3d5c7aa8f5d213e47c40e78317061a35442248432822f045c7b5920b014a3cac05182631eae093c38980c31eb20acc03c917b1ebe469c89d86f300d6029479583f307f63d847b292bb088243f47b3426384c6045c7b5920b0146427c21d802307b60d9c018904d043e11621b3c0a51e560fe486e806884c70294795826305db0d747ab42b7a15e0892131c1171ed6028c12787131eb245ec89d86f3014a3cac15b80a50e45093e0528f2b0c4a072c7ac90f1038e3d5208bd20b0146044e15a865c814b029408b8f6b04c611446c483e2814b044c7b481171ed610647ad920b004616542db8f57053a08d4052877f0f0a469c3ec8217038a071c7aa804b005e0e541ce8f611ec60facaa740a585da3d6408b8f6b08323d6c0898f690b6e3d5c11a829d0b2a098c7a983a105963d3c1308d9506ce3d541278f650a7a02921b3c04b24310bb608b8f6b08323d6c0898f690b6e3d5c11a829d0b2a098c7a983a11e9e065c17688c684c7045c7b584191eb611440898f6924163d4c05180c305320afc15d82c11eae3d647af82350396098c2ca8217234e1dfc41142639ea6045c7b582c11ebe066415d8f5900f210647ad81131ed20afc7ab823500be0a64411877b0f8e10f47b1839d1ab1045e30e81130c7502960528f53032e0a7402f81131ed2482c1fa8d8f1ece045c6c4826308823dac6af88591ebe55ac3eb4263853a017c81a40a5853a044c7b4807b014a00447b1839d0892098c7b283f508ba1f4c8d388cb042d098e03d81191ec5044e1318f6b0812044c94d42638812098c204838d08820e847a7805d06ce3d6c69a8f53032e4c221d1c4090b5e416c1f143679eba10247028f6107423d3c09b8f6506ce12841c6c1171ecd0d9e7b283e91ea614f463981170a8d0d8e7ad845108923dac7b18225039e075c7aa8f59047643920a3c147060908fe22783e5047e3d941fb802d071a0e747b1843d225a535c7ac86f71ed508fe95d83631a7e3d84aae840500723d8c7b4835d1eb608fc06c436387ce0fe47b485af1a7d0d7695b832b9eba0b5617c831506220c5c1868f4f07463d7a0a7c233233a01aa090cf4f034619ea073c55b0b21038e1ca832a815b0ac405640cd89ee14c2056c9a30445008e0718f4f1a5e038c7a780e7015a3d5c7ae83011ebe008c7958121019a165417c82d50146053c1ae92811eb50d7616a8121019a16540118f2b0466231c7ac80e31e9e039c1808f5f05f21ddc1ae807706e60d9a1aec777059e004492d877e829f0acc15c8f5b1eb208cc46340ad80463cac09080cd01ce0be40718f4f00ba00a42d792052abe088c7b48f5b1eb20af411f8f5f034602b488c83510dca5592011c0cd0b2a039c17c80e31e9e00a47a981970046053c7af402386ba038c7a78f53032e0484066802301460f642048d891ed2030c16082b3057a3dac7ad88411ead0d76015801d1935094e05a83dc8243094c0908f5e84a702a4066859501ce0be40718f4f0052053e1808f57029e088a090c1211e5610ec01180a305da030c160825285db362408b843f1ecd0486090843b019a039c17c80230052028c1ae80b305da3da411f82371eb6427c7ab435d84463d5c11b8f6905db169c1294121824210ec01588528243018421d80cd01ce0be40718f4f0de644ec220843f1ed63d9c17685a71eae3da4180823702423d7c7ae886301950486066859501ce038c7a780a3060245ec7af90c11eb1033601583e501c63d3c16a80cd0876113c2248f671ec6069403d907701c63d3c02e843b089e3d9c0d282d508923d8c03d87c70de600ac25083e11eca0ffc2038f612a223caa073c0e7089e3d9c0718f4f0876069406682d508923d8c03d86e081cf00ac1ee83e706ba414c37c856d1e5604847ab80e71eb65444ac18f612a7a3da2073c02901ce0ac41b141218ada3cac1ae90530df21ca487f81208adb0d7439587d9080e3d4c42c8f6482430f9c16a856d046e3da420081208adb01a4003821486bb038c7a78d2f06b91296299852e86bb038c7a780cd0221055e2db864081d708dc3b2883481cf038c7a7805d05aa00ac07382b105660abc7ab8f5f1eb2068c03c815722d9039e0718f4f05aa03340158023014635bc6b68d7f1e563d4c0cb81110dc2414c03b80030df23d4403280e901d60f9c1fc90511ed102b603c80e31e9e0b540668029034602b47ad80e71eae0ac41ae86e106c711047b585b704490d7615880292461039e0718f4f034601e402e82d506020d7421d844f08a246047b38f6b24a24772056c0e31e9e068c03c805d05aa00ac1b18f6301ce3d5c18080ad02ae10f48b640ad8876113c22891191ece02b47b540e781ce3d4407580e901c63d3c0d1805d005235bc6b684a50ada030421d844f08a208ac88c8f671ed60be4056c0ad23b915b66b68d6f01ce3d4407480eb094a31721b1c0e71ea203ac074802b1ade35b4224898b08920d760718f4f03460b54015830102ae1e9c1b14157a34e232c8e840e7819a038c7a781a301ce055c26c85b30ada3d5c180802b07ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c7ab80130143268c04180b3014a3cac11490b71eaa08f41b0401381b23d3c6978011000e3d5c00980d91e9e0294795805b2266001401b86e11eaa0be40a740138106008c03c80771eb23d440eb800fa1f202443974007801e004c7ad80a106e6572c00780a51e56018c0888003000d028600780110142001c088c0d91a5e3d3a003c00f010602d40528f2b00b61f1c8b691330de6469c003806b042e0f9c6d340a181b23d3c0528f2b00f201dc0508f591ea24a0c8854013801e004406c8f4f014a3cac7a9819722163d7417c837f002601e403b885a802703647a780831ea6065c05a80a51e56016c3e391330de600e4090400f802203647a78083016a02cc05780a51e56016c1198607045e3d6c7b48f551eba0dfc7a98197042603647a78f53032e01e403b88b7001d004606c8f4f010602d40528f2b00b63d7c0d180111eb604447ab8301248208dc6ec8f6900263d52088c0d91e9e029479580111eb63d4c0888f5f23e23d544188157814a3cac8f88f55006e0d7406c8f4f0346016c11e92052abe3da40ec8f590b5a35c48ce8398802304440528f2b002208e411981db1eaa073c7ab4011814a3cac06c8f4f1ebe068c00892411ead004608880a51e56004401b8f55029f073c04180b30445004606c8f4f1ebe068c0528f2b00b644cc0888f5f01b23d3c04180b300f2000c0088f59029e3d540e881db02ae1bcc89d82150de23d5a10ac3010429076e04180b3014a3cac11982231ead055e05280631e55053e08880d91e9e3d7c0528f2b0472053c7ab830110f9053e41c811182223d5c0528083019602941958f2a82230be406c8f4f1ebe068c04180b5014a3cac02d92411bb208dc1198f551ed23d6c009c00f0f8e45b437086f3234e004ca88821d1ec216546e4400f81b23d3c0528f2b00f2003c7ac8111252e414c7b086f92a21044e29c852081b335d47b280230146048c6b482f9010602d40528f2b1ade35b41fb81131ed603647ad8f5302860b541898319061e3d5c7af9465055206642ca85a701d63da20a4c4b5097630ba089c113022f03647ad4113814a3cac7b283f70046028c0918083016a02bc6b78d6d1ea6050c29e8319061e35eca32839f0de63584017803100c9036605280830586032a041c08301b2113c6cb8f6681b302947958113022e3d5c119808301b23d3c0d18f5f014643047ac829d02921bcc37d913b0dca45ec16582690b2a09847aa90c707c9036608981171eae0a740528f2b0466008c051812305f20524379913b042a086c00385952aba235c7b180d91ec105260528f2b0226045c7ab8233028e04860358f6107ce46aa041c0830226045c7ab829d014a3cac11981211ec200e41f681490eca01ec2dc412182ae3d6404080830226045c7ab829d014a3cac119805b01460e54090916d00f63d8c22480c305763dac0a7859515c61d920a7c07b1ec6112408b8f571b9223ec2cb8f688243053c1ee814f08923d8c03d83e10b2a04820abc0830226045c7ab829d014a3cac119805b00f2231c88c916d0b2a1fd48ce81471ec20e540a78f1123c23d8c8618f6a829f02947958113022e3d5c1f3814e828f00e41f680688243020c08981171eae0a740528f2b0466016c6ed4083887e3d9c08981171eae0a740528f2b0466051c0908f5f088210f47b58f630106357a0a3c023014635a409141178226045c15f90ca822f044c16180a3022e3da490580c306c6044c1618156822f16bc0a34113814a3cac7ad81131ed2045c7ab85af06b9045e7ad80a3061a045c220843d1ed63d8c15a9482822f3d6c0898f691a9a3d6c08b81db1eb20a8c0528f2b00b60c5c03c916d234e474417c830d0046028c1768f630106030c159824f1ebd0bb67ad811703b63d6415180a51e56016c1768317861a076c7ac81cb1eba3d6c08b81131ed2028c0548c4505660dfc061863905ba020c7b582611ec617e44e4430d83b63d6415180a51e563d747ad811700b610ec227844908a23d9c7b18f6b05da10340d28f4e85db17e403c917683b7029479582ed1eba08bc7aa8f5b02263da402d80a30e26076c94b844f089211441bf8f611ece3d8c7b58f531ebe0fb403d82ab0332363a176cf5b022e028c7ae830d0e260bb421d844f089211447aa8f671ec63dac0e3807b23d60aac87f831f106d0c367ae8f5b022e044c7b480a51e56016c0518f5900f20a8c8bd91a721fe0c5c18680c30876113c8f18f67063f10348eb8f4e861b3d640418883061a3d8a18bcf5900f20294795805b056a0acc7b58f5f188a328a186c5a30b4e18547b585f911090bb67ad81131ed2029479580a30e264a5c2248f611ec6098e01c80d8849f0c0469441db855e47e206cc3ed01b1045e0898f6903b618e47b581171eae16541318f111ec6111403d82ab014a3cac02d80a3049e0abc38982dd089e09f47b38f55045e00dc6cb9132849f044c7b486391ed616541318f111ec602947958f59049e43247b0424f888a093a131c1171eae044c7b486391ed60aac2008f6104c6028c3898f590b2a557422080a51e563d8c127c38f0bf210743e5919d2a21076e08b8f570b2a044c7b480a30c720b4c16b8f6b0556093c1f3840508023d947b082630e26030c7ac808303b614f47a94263889e11247b38f6300f6098a127c0a308820294795805b049e3c442278f631ece) (q (ReplayFast.packedGroup 6 0x119c35188471076153c8359554861b19d433583e1286612ac9b485bd0e4a0f742278e91061a1a3c25386a3108e211467c8c0b0d1e19f46418b6319e6153c2fd8bee861b1c941ee844f1d2239ac9a587ef0bea0c323f7c6a3108a211c33e8bfb198e33245a7854f27d617ee1d2951e8beb140c66e86171cbd129e34784670a261a8ca4584a687a3132c392943107c20f74227825f03ba0bac33a866b03b250cc74881d30c2a39ac1e884ab099a4da42fd93451a3650c41ee844f05be33943f585f48bf713342de86750c2a3a445df8cf719e22d84a3a8a5687a316f426684c719d634246698b69178e119c341869707a24da468043d185be19dc30b854f0f0620042be83a51936127212fc4cb0e4a0f84ac883d1098e132c26683dd0176347c12f430d99c61c9468584670d1e144c25387ef109e1a8c64a85cb20d6344a12fc72507ba113c06080bb28620b7c33b847b20d6127410983a51f66097c9a285fb1a36339425587eb0bea0c323f5c69717a917ee25585fb283a1a9c42287e919c6119c25385131a1517ee25585fb19ba4d2c9f585cb18f117ee9a286bd09561a3c23385f524d2211c41d854f2aa917d623386bd0a26129c3f58797107640542fa85fb1fd90f4626583dd0e4a113c74883e12862133425583d118e23204347959118fe41ac63e863b0b7a523451781ef166d0f4626684cb0e4a50c41f083dd0176113c7488d1f199a33ec25586750cd619dcac88cf9093a0e945f78cf326d2175c1e885bb0c823ecc8f84d1f820204240174c9b892a10c2639c1952bd531760ca94fe988b14249e54b5f8a0a3aaa213c4272bc109d630c82748377065c0dd41818a1a06025aec50b1c8127261199104878f132c1e347a78cbe1e9a10bc337042d268e360934690f344e443c498b8d823c1a181c2d70605232e0198068918f0cccaa341a9835243d245bc6811cf1224e34091a4910b185ca3448838d06391a327c6810c9d218e30b91a290b71a3c85c485988763732429c61928d5212e30b946c84f3186c13c48418c3639fa0dfc347037d20e6299947a906f0baca0448358a1a4de2418c5cb26a1023e04792f2905f015484b47f3833a55fa3d6c2bb0c12393a3d3c6670cea19b418747858216040c2b142bd857a08a23c0d32324111dfe08381870ef7132c76847778e2613b23b5d03328f1132626486691ca51d962f383c120c6199ca62475f8b9e1a5c2a6875984221682112c225224a157c2c647558bba0ce48d64735a3de49a2399c1d12b111cc616b9223037d1cbe28587a88e57132c78b449b8692566a1e3c109078e126a394c21f03c11c8e8e78d5709311c6e39284308e2b0d441a1816d25d51c4e20a843082230d1c08846ef87a6014c21a46b58fe60e949b188472a3e211233dc22d20b9197661d80f7132919662ad81870c9b0f0476d462780f246ba312c0572bd1188e177839e8c0f142c49645b982960d0a2d9c6910b5b19f4901459f83de12922b6c6bf05ce20ea290c03f075a558c04444a58d061eac36588010f22129226dc61b03e6203c3c484a5ab8a15fa246c0a10ce6555a22ccc97191212d463c4449a0e2004a20cc3d50c25103616081b3081a106491e82c8888f065c0de441983660b046af807f081b55f41b643f38a9a1a4c32c43e585c649721edc46f08563c9c24e43a18c2e52e2041c55b0142039c8de81d100a20a0c04143998b52506a1c6c3c10b250d9e2df868d23190046222801086c70e7c1ee4361805200b475b83d286bb1794733432b86a230b218fcce9112625e218ec7a90c9a15f218cc3070dde167a18bc3472b350c4e06e8162861f0e7c1f0430d899a3432176ca390b9a323a16ac53f100613b2165c52517310aae016825704ba0aec94a426983de068c17b42598976397a127c569014108fe014801d040508f6a39857e846f1afc9fc421da0be0c74a74421b96ba27dc54092b916bd085e26a869b0d6908563168d5a84270f3424e420f8c9a408a0edc6292715075e1a5818a8347460c2c0415783de29620a7c75f248d048614893210869045e1a4838482230b5c1c140d98a1a03dc8fb848c81970f9c0c340ad8e3603ea054c5cd1495029e0f18ec8814b528c68140a3836614ba050c42b0c25020e04f80b320ce0962018d02d05b9008e81d902d224d004e1a4838680230e3c870400f884a3862003c00f05f2004c7ab80d91e9e001c041811723e23d546cc8db4801f029404180cb00263d5c00380d91e9e020c0508f5f001e3d646cc8f55039e02b2007c0a11ebe004c7ab801101b23d3c0528f2b0106008c0eb800f1ea2212c01880371eaa09f40ff40a180263d5c00880d91e9e029479580070156029c1568d1f1ed6018c37984db2469004e0528f2b1ea6020c0098f551b661bf43ec800705563dac14e8f5b015602d405186391ed20fe4414845d094a3d9a009c007053a3d6c15184468023001c04180b5016602bc0088f57053a0aac303820e8023001c05580a51e5602847af829f1eb60cac0ab4007814a001c0658082800f044400380a901b23d3c04180b5016602bc0528f2b08823dac21f843d00223d9c7b18f57073a3d744318f5f00264902088c007015203647a78083016a02cc05780a51e560be40088f57088210f47b58f63073a442c009c60718823da2008c0a51e5610fc2208f671ed616dc11f40078022) (ReplayFast.packedGroup 6 0x12d451f4ee586ee3b42054d381096212ec0544ed7a9362bda768ca290b9a3162765c68f1d8f33742e68a509d870e54a184ec19d72126424b83b91a3d3ae623884731a3e0f3424f4eb78a5e06b42804eb38ce61e1424c42ed85da17447594eb5810e43ea759c5cb14d13ab69d48b7496c314345b04eab8366030a39ac5030e6931c62838c709d53143497c4ea78d3a118433b8331021e12a2747c4c31e2d3a1625a8a4c98eb1aec6894b39abb614344de499b8a162ce21a1c99b0686265a633c1d7192d116636095a48687266c2858c6683af2e8c348834303ae14a4647899f08b255a4644850b18ea1a2430b861b192a52ac5644459933e1a446378e8518da1a9c22c88468adf11942b74e85991e42c4637899f0d2211644238ea70d4511663c49529167d0d0e0eb832b1d1e2e8cab48459068531d675385ac98d331d46344deb9c0231ba1a1c99f185a4bb464441179bd6045c81b81b30a89075e0eb834906863a3c75484ab1d0a19bc8554ea986921a2476e867d0a522fb46478ba31912325434886170a9e1a9c423856d08c22cfc9cd94191592140c18b8c829d4f173451c4e8f86862e8c6478c6d167e3cd40f78a389cfb185ca8d434386862e8a6c3c24506050d0e3488bed191e28e485885cd167e07bc6c341d786562e8c73e8bed191e55a422c9019108e1e741a18107028a075c564939b167d39f65d18bed191e39f46374e7f813a063273ecb3f18f212c48c5939b01de40e45644b8d81ee499a31ac6330c6a030a195ce79171a39e41958bd69cf32fb41a88ba29cc31c9470c425da23a097272cc67f229d394616d863e9917142c2d64735896a1cd235ac54d0d1a19f435a44f18b8e322a0bfc17f09e139361d280ef2871203640687ff136d2e76239849892bf257c2858b9c9c97092471c4e4785c6214a721d17f1c8303bc81c4e3f874a38a69998ea4966b2cd459c4e27a2ca2dd26cdc34b1b350bbe17783629c4b19dc1b14e238356062a710d1831ac11cd628987349c371f94afc499b8a1a14244cd450f9bee13fa184c377048a0b0c1e4417185ce2f541a8830921220de406a817102a6035c2874e1786922e1a709c1ef0a9a0b849d5930c9c1f3cc48c192b89c17134c2a44e098696027421b818f082a50ba701d5910bd5147e28f92468adf15b42b792888a3f147c40b4a358b9a16fc51a46ef8dde419a700c4b118f137f61ea86789bf710ac75d84ff205e11dc0b04df98d7a40aa6fac3b9092d37c610f94b086cf0b8c1b34def8b7a190a6f5c349071537a6231856c9bcf3f2c7a5822f1fc1377e07b92ee9bbb3eb429c8fc29a8308b46a04ddb88c6224a6ecc5112815375e06a84d902a5373e1a894f5202d37361d28f1499ef0b8467b46ed89621bb4535c50d14d5343e28695f899231a643594c8d88c64922535c4b1241128de51b8a6b1a1e173c6484a6b8b92170c6464a37946e299c2e08a6a9b8f0f2c93d464f8c9e0bcc32886571e010ff62a685cf07f9163e2f386af0cce163a0e7c55f039e1632183c351060e451c6754dc185c61e243ab883b03c6152c2c64db5809201c256bc99915ad36ce7c08f7502ee05b47b64db1a5a22daa3bcc6cf0715147e3bc8274874749141e94253872a100c12942058096073c28f8071016602d486983a3235608126d3c441255520b6347934a811710f422b882d01153676239849c8a3f147c6ce81cf040a073c6d3451f8bca147a6d5c6c30cf211d623b8475005d081602582050ab255826d3d28f29ae19026d2c4b10976292a6d0c44108b936760e7804b078208126ccc04b0409147e025851e8f8b4aa4273859087fb20043e288130b020ff411785a09b2f1afc6114d958d06143407b926a9b1f020495e4d89835657fa5dfcbbf130535862a681ef1ac1361e8b486a29b0712f425d8ac29b034ebc4ff8d7f83d607bc5454d7b85725742665cb5909622d321dac3b51995283e5038a0f0976281263ec643086a031c6b843b78bca31f4a7e83b6847b186c16381eb047935d60d6844b217e00ac88946758cd619d42dd4d71886a4a2c2184d6f83de3cc42e194109adb4da42eb82870c8535a60f187569ac3170c2c04d5bab3e19cc764485d8966119c289885c9aaf0d2c4e84d5189963c926a6d15d22c5349e0dc814b1a4d34d635e86bf163134c60a58bd49a5f0d446c095869a5319fc8254d2786a2424c5ea4cf78d22499a678c67d24a50486090863e93e327c459d85d113f533ae34685c70d49338e4e184bb1359334e9f689ca9993172c9378c44922326742e38910998f54b41bc49f18b8e27c2148c07d05210db6a84836c99370a74a88823323fd08ee11d875698fb31f48314c81805600840864c7f98320bda63ece9f03fa164a638c14b28c2476a628cb0112b603dc5be4c19963e260c07b8bf897f701642c48864977f2efc4ca4befa9922c7a5eac35106852efe1a8897096c314244a74b4f85c6295e0f78884931b577c2868509131928be1e88b708fdf2d944a881b9165518569838c508c172dd44bf80f717e9033e0678d368bf7182c33c42a585520a947e745f585361d421e8ccbd2656272a186c1451d81097e58e8bf1181a25f441a8c1883b303946de41d385be12ac26384cb0e4a0f742278e9104be0bac33a943103ba185433583e103b250cc2de83d103a60c3466a94470cfa39ac23d8ced2ab6))) (q (ReplayFast.packedGroup 6 0x15401748578c32344a2e2c8570c0209242e24911943e173460d4883a7b6503242bc06d140217345c2470fa91e2b3c30c8cb88ceb1aec4e742db864246cc19082db0cea1c3c2e689370a1a142c56795f715d11c3e483850d0a16276cafb89de8ceb0c8433a85cd0e1e215c2559019108e1e24a1489510a1a142c5a384c316c9215e3ff85492bb62ce4656470f80da25a4286850b0a0e24445e18e8f177919d619086750e1e246c286850b0a0e290452d8e8f14a91c3e190870f09564e6c484850d0a1627cc26189f88e1f15243ff89192c0a28fa33ac32100da242c286850b1222281c26187fe85b70c8416d8ead0cea1714348870f0b9a24dc42b84ab23224ddc0778d51159d215e19085490ffe2ba49bc8ace8e1f1c3c4f046758642186430d8601138e29940f48f35095615243ff8cff26f232e216dc2db0b8a1a44190891d27f212ac2a487ff015117160368a990b9a275216dc2db064219f448e87af0f521ec483985c5095615243ff867510ae1734a148b2b0fde1e6a42bc9ff1e060b8483f891b01ee290233ac6010cea24423ffd4a51e2e417a2e2c06d27f21a442e28a108e633a1452d46758d7601b433a85cd1a962c346ca89688ceb27aca488a088b8b01b42e68d4b11062c3216dc5c50b7a2474190938b0c5e190c16d87310eb6439c05483bf1aa2436421c45c58c022474190938b0c3a01b433e88570ffe19d4a5284150b89247635d932718e919d6190875b00da1a844888675141e12ec2e68bc2922301b4a4a8baa8ceb180435d86748c0301b45e685cd141917167c3860104922e121a1cb9f0c322a42190c3211d4e0bb2190c91d064217141a18a428b8b0c844f84343868642c42e2899d0b8e280c1908910933b17141a18321133a42c4aa943438b8a0c841a14c5b8a1a03dc8af45c58b8a2476350818705d9171619089f10642290c190806d0ba2171425e8a0b0d221a9c42387892a52247255dcc5b0c322aea488d26512210d0e4f88a43068624449bc911b18d5380643c8efa88ab12fc80c88510f6e1a4484481b906ae0d64907845521d10c862de82ed24ea0bb49b481e306423da463785d11ec50c8619084bd1c010c86176936903c601b47b585d106413dae0368f5d9eba28427b4c06d169a3cd45d94f6796ea186453e49198a1a142448c4ca9995227a27b2c50d27313d8e25b8a3a9ec314349d64f5f88ea057c2804f5d9e6a27fa70dd50d01ee386c3c74c9d896e12f464e4a0380da280a7adc24920f13d663c494289eaf04d41c24f558796164a41cc83927ae14145704f538776418a7a8c09508693d3e028805503213c862ac839528652d865b089490a162d1277ac3c1087138ae1e590629b4b1aec5384d6d9b4a3bd210fc55b0c9901b62de806d1e42087a292cd1f2a150a262928544843f01b42de821f04e71a1c31d864304e60a2422692271cce0a1c76e428985ae10d4a6a8d6284e7190c16b863b0d0e4f949b4862f1ada0eec368828923e9087e03686a1030e09cc9b490c727ca4da402c85590d3a1a1c90585bd28663ecc10f863b0c8631f46d586290c5e40ec715436586660d9408f832684431a7431882210b753cae65a84b5194905260a48c3d096230c2792c09f2076539a790c3c11aee46cc31d8451244d32166ac863a98d732144ce8c6b26f22cea772ccbf2aa62732765c3cb1e42567a757c5bd2a313a9e90585bd1d130ef41e58dc720c60db62af8d1e84e752dc1394289a2260db43218435051243ea6f7c63b26be31f251ac61b046d20c62da8d7080db01b43b0c761106128ce1a4943a906329a42e38d108ec316fc2e68a6c89e320c451a883109e228ca0efc1df0c2116dead78a3e80db01b4199876106ca047c9b785b7064d1d86905806d0b7a190c3b0907090f311bc7934731a41616f4838950101851c3e30b89e48ceb3b2c9fc45b5816251722d8d3af13fd0f661a3873087af4a4c2858ad6878f1a24361846f0cf101b617683c700da06cc1ec938a80db0bb49c581f705da01b41e3869d0b7a0f5c0d592a3043a5292242c06710f10f1e176806d24164dbc1eb811f078d0f5e176806d26de18bc31884cb241616f4061806f077e104a1e3c3d703ee56ac33b83c71f6511e69e38cf288431a24239832487b318bc1ec406d80da1444176875b01523b1c7578f0087b31d6c297423b8d7e3062118d553139501b6176806d03ee4e2a047c6290c7501b61768ecb0d3a16f4aa58e0d015253cc353884710a21e243ef87b700da0d3c7638f011dca02942318509256612142ba8a6916e208ec60d406d85da1a74905808f00da11e4075c4210651023e07586c305da16f490583d71bde08c433186751f6618c41e186d1011e48ac21c42319bde03ac36182ed1d9616f41ec8e0d01521a9c42287e90d3a482c198903f021e047408f84131d1208042da85b11d8e3a9c952867914923a8c1188e808b6b16f490585bb0786158a075c2ed07b2482c9b7863101d601bc03680c3023e56ac23cc3d71f6503ae1768e0d01524dbc9058def01d60f5c7928fb3018e4bca075c3e70d3a165417c903f08f23bf478c8ea31aba069c154843f01d511e634e903f0e1e0f5c34e83310b6a047423c4f258b7a1a7410e82ed07ae0f649b786312416030c08f95ab1f66190c16e83c3013610ca780ca490b9a32f2054c0a91dea17349964ef59476) (q (ReplayFast.packedGroup 6 0x1ac230ac69101de041c92b8b2285b70b6c30a87178d42061a30fcd2b0e2d0b6e30a80a50d220b6c0a486a3108a1aec30f8c31187a118c8d98c4f0aa63da4594461f8c2a029434882db02921a8c42386bb0cfa46cc30f8259265e186455d8ab519422a8230fc38d03c63cd4591461585b61854052869102921a8c423867d186230f462684630a9e15b45ee4615814a1a4416d81490d46211c30a861e8eef027474a461f814a1a4435d861f1866096481c93b88c3f1a443518847104a1e2435d86171f62096427046158fbe03bc9278b23204a2c9216dc2db28ce30a216dc615020e187caf181e305b5187e05286910d46211c3cb81070796578c9f88ee703c6118479a8b27164a144c3bb4615814a1a443518847104a1e24407861f189a18542a79161248e0e940f18437156d187e052810718b21aec34886171b9a4f4c9fc83a50a06187a820cb052bba281281acefb1e2a03bc1d292f0a067029434886bb0b5923a60f18d5a8dbf2c9455a8853187d11b68bf8b2a80331a4435288470f1245fc6908041108a1e4c1709559104a1aec33e86170a9e3be49e981e711d256142d9883b2baa141c1c886df003211b43e184b7075940ae2f295f491d301043528847104a1aec33e854f1df24f4c0f3883b01a60e4447489789fc31a9442388250c2e153c9e98fa5204507ee0fd859096270b845894e3f8d4a211c35d867d0a9e4f4c41d83a51fc127969c380a513ca3f94a148e3e93cb27946e78a1a997332e45228fe783de4e1a4eaca0913aa568c4f5472f8d52212435d867d0e5e40346568fe7140e288c4854ff9a65e061a7f6c54f293a3e948b04fe78a9e185c0f7949c9fcb1a449c386eb045a321a7f0c46123111d662a987589f97078caf14ab98f124e1c714917e871b17941c641038216040c74f4a238a1640324ecc6910d46211c40792470c2e211435d82e103de509c23e8a208d631ac45118ab928522caa358d24713b21ac40f58a789f871a443518847104a3ec276fc0a50cfa26743d78cad1dbe568c3974fbb8a12581a589c2e716252ade5949389156d1db630b9019108a1aec34882e108fa4d82371d38909bd13866198ab327122c8a26fc0451df2153c35d869105c245fc0f38ea52ab20e4406986e30dbe1db423684df09c217f471c8bd5054e317a7d8c6171f613ede5828bab2b462a4a7c4c4630d223e227d8d48d0a9e4fac7d2c1e3074a10da7d1c6172b093e262a993110b420bfc9524f8788c64c42397c9410e5e2c2a7c1c6192ba5187e7738b268b3b154c30f859c9f032edcad18a949c53078c07795e28ae73cd41d285731c513dde3419520946f0d1ca5f47eb89e228da183c68d060d129e34787ea841f12d425340258c8a083a00fc025003d044e21f81129be315946f84f538356448205dc0b501750c6e2ae8f5283b30c6c0ec4f7588e252827b7c6cd008e01240c847778a061dda7b5c6832a3d3a562848e9490cf1a0ca0f467b853a19ea18ec67f06390c6634a83188def10f437b42d58a060b5212cc50904b1094606a825087e7220c4334225856208921b0c67f07e5083e362820e803f007c1b04dc38336370a089c19b02253da634193aa959b1afc8244ac7959a2b1a05dc0bb2b691546407867d2b46153c8b08a95151a0e94347951e83af1a840eb44379b363eec21b43a7874e15442be4e3f86a22ab2429c2e110a5373635488470f12203c35d854f1c7e45826c1cdcd27f92b367fc8d83097e2b327b1cffd1ec3099c30d824288fb19f42a793d308fa1b9a6f5cdeb096e12f46524f599306141c6054f2b9a1614246614f25997a14246814f17a7de140c28389c29373140c28589b89e07263c2838c469e032eac2848bc29dbf249c2858a96974f2e9c28494a89daf30bcac289889da325fc2868bf49d8f19f43d485ad1016191c34786910afa2eda704c3a51c113a9e5d78b05152656a45be4e8f8a12296a742c1b3206d06d60a081b51b79155e2ab8555285537a60778ee69b2b42145744cff92c212c44b14caf93f212ec9d049bf961612ec58249a7934e142428689be934f32bc28589a699a712ec9b94cad9786142c4b44911a71e2eaa190c68f0d222eda0dac14301b605020acc36904ce4d4c3f78fb0814b029419080a989961ffa052c32101520294997806d0b7a54641b489110d420cec7708edf2061046e0ac811b036932a63ab9387170932862a98de898d712ec6504bcd9e5612ec9df40a9814a16f413980a8923b021c36840a986421d6c48e806d105a02a4353884719a63c0476395532b0a1bb42ba8b70977b3e0c7b78f771f4911369c0932c814b029422683210b7a0e345cfd2e3273a1932052c0a50ec128962df85cd14492ce665f84bb1a0d29965e284bb1759113605283210b7a190c913863b0ec211345324a9d80a23c92532c38d078240ec2194a55970612d45bf42db9e6a2ca2052c2db014a519c19040a5864246cc0524a438d0e40b2052c3210eb602922e2cc550a1230ea052c5c5014a142478045c58b8a1d6c1904a03979212ec5d94601816602c405a83710891171619091b3271618742e2869129e63b5c0528f0109761a9c87388471d5a3d6465445c5a9e601b430085c5133a45345e74a019ec22ea4285896093e3185c57e499d933a2a6430b8a9c933b186430d8bcc922301b413385cd1da224441a88a109233) (ReplayFast.packedGroup 6 0x348200cc0a502b205c400c8cca84bf334c5a084b51689006600c8231889a1d6c0bccc9d18d105c60ac80f1014a097c16d817116e21a4435288470c2e1aec348875b169a5614aca894682e3029429982310d221a94423878922fe348402088450f260b84aac88510f6e20943ce86bb0c2e153c9f58ef90616214c0f3876d26c23a94aea850702f2137c234817123921b6c1ab87690f96317c4db94931c710b6e16d8b7105b6097c0ac80f10eb61a4405286a5108e20947d881d72b2a29f47ad8b1485b71a4407880a50d4a211c3c4816b06160b6a12fc15901e20294350846b09462d8417487ef2686097a251c46b02b203c405284a3046308c465e44a38d221a9442388510f6e1e74185876d156e142c283817112f511ae2358159014a128c5b28b53168e118c2708777275113865b285092065128e078846b0d22029435288470f120b6e72182da88d705ac0ac869101e2029435d8617061616b434880a50d4a211c41288450d763ec41eb82e71eb611f453e43d7962a142458d430b8d2252349f580450d4a211c4128ef90a9e185c42287930f3a1e2435d82e122fe079c9b08ea50eda5564371846908d623aa0f2c10720710566078815903ca55a434880a50d4a21443db88470f121aec1858d950e6218643cd94290b6614ec5b2430b89561aec34886170a9e4f4c81180190b660e9456b85031e2a513a0f2d56902b203c405281e505b61aec3488617291a0f5c2d941e5814a079416dc2db150a3d6c58e42db8d221a944228793108e1e2469082db1eb60d447f289e085b75664a148a1883cb1aec30b82db0b650566ab480a50d420cec0f2830b0d221a94423878909c2354439580ef22fe4ff41748158861712ac34881072ad2127c77d8527074a050c9e9846d081e402c29a8d0283cb55a407880a50dbe15cc0f287ef26862c720f2c691014a1a944228793108e1e248bf80ef1aa207945268fe506a22ff20f2c691014a1a944228793108e1e2464781e514b63f941a88c0c83cb1a4435288470f1245fc6908041108a1e4c170955904c221443db884f10121ce435d867d0e2e575476784552112541c72282c5045a07941ac8519061644c425185550dcd1c5e34886a5108a1e4c423878912363f941a8897c8ae7029407886df0d221a9442387890d764fac2b982e927fa4f9c26c847b0d22029435288510f6e211c3ce817116351b7e34886a5108e1e247e18e4316e118561a88bd502da3a322f8c99b128d138634884ab08da4f4c00c8d8305d111b623693f5199d11b625b8c8e88ab391422a42e98d76185c2d942db820e1a4435288470cfa153c9f58dcd074a4fc477384610ada2c6c2818b18846f0e947734149aa0a575c75c959e81e308dc0a482db0d761a4405286a5108e1e2407882e909c218642369585128a50a448744e194f224aca948ab285d355a40a440f18d221a9442387890d420cec174846d01e22aec59240f18d221a94174846d108a1fa44268813108e1aec33e846309621384078850d128a261c4b985d71b81138626885e5201111b64268813108e1e243488b23270e078c9b4861485d31a4435288470f12131c81584e105d212dc2368b2489c31e24590846d91d24e1a174cb13098e40242eb82e908c219cc98892e711aa575c23942e9898e567a11bc46d05b6029434886a5108e203c3c482e909c208dc2f88ab5164517c661289d889c31aec34886a5108e1e2417485f127a6185c36f84e1090622da174cb2b131e54a4619423784c20f9c34886a5108e209440788450d7619f430b854f1df24f4c92383a5008a17c438b8945164a228c59180f30962120c23183a9086208dc373841505d238e42fe86db054e515238bc69127a61a94423880f248e01144128ef90a9e185c42287930d7619f417081e70b66556441d8ed708fa034c23490688be31f7c9258945164a343c591446d82920b6c05287170d221a944238797098e1aec23680ef2376126424f8461074a4f4c61f8b2b1856311c78184b7284e3a942f88dd90a8111b634886a5108e1e2435d867d08da45fc30b93d3128a1ebc1d285071e2a2c9a38bc0a51aa21a4435288470f1203bc2368b131c7d185661a8759144107e635d8f828293052416d80a5185218543a6898d01e31a4435188450fd2213440988470fbe03c45928b2116461c5c83040f18ad61a4435188450fd2213440988470f121aec33e917f270e1ebc0f180410c324da44c3952901e230bc4698c350aa607e47b449879312261c7c489908e9b1854052869118521a8c42688130e9a0f2c9f28b2d0eb227ba3a6c0a50d2230a43518ab9108d07e62d08469042244240e6874d03f11856052869118521a8c423861515422c8459595951645185605286910d7630c44a28b291656142c30a4c31814a30a46e68c5882930b6caf38148957754a44c4414985b61aec34880a5015205243518847154225145958fa316452a864c68aa1156f1aec33e935c954331346198835131d185630b85ac85b70b6c35886148e2f0e947c493e516591ac63ad87168c2b185405282db15421d6c348847b184a1ac2550c0ef15412ad68df8b2095431aec34880a50cfa1a944238789154245fc36f8b2b08c6153c589883a95431a443c4882522fe2cac59284b11f61185605282db0eb61854ab48c248c2b1a4430a86b1a0721a8c423880f0f12)))) (q (q (ReplayFast.packedGroup 6 0x1b2426c850327f6581c8b241fd88f61e743c481fd161a2a645c293532b52551412480d11a4a08de07d83550c3d07f6407855122c208dc58441e59726154458140f3814e1b2400c80a50d4203cc0e68f01137e568450741cd895605240b88cad1616259c2839035177505c625f85030a1605244b2872b12bd0526a33901281e71b2439781e50d52211c412880f0d9228047f68f00814f029c22a80190d7602943508a030d52403442388450fbe05240798ba916162ed475484a312cd052630c8019014e280c22a8a9314ea2a5423192090d1e0e949f28a8d1536154c7bb40f394061aa442887b7109e202442287e9108e1f7c0a484df02e2227c5828b07128257e40dc950701e647241bd843f0a360a7c37092a482e3137c0b88ba5106a258a0b8c4df14061aa442288470fbe1a3c5d98ea91d62118c90483a527ca25ac2a98f7718a105265818b8f172220d4231877712b9029e00c8455014e12ac80985e51d95029e00c84552a0a0f2c35d80a5201a18640a48b0b152e575c0fe80ef020204249858e9f014d052605280190d52213c40488450fd2213440988470f121aec22a900d0c320f2c350814914ea2a54547888f0efe4f94999868f039a249c54d8ecf06865754a8385530b3a42e4150851b0dc212a20a4c0a500321aa44278809108e1e2439c88452a0a0f2caeb81490ade17d40fe80ef020204240b88e9f160e548c76441fd83fa49e20b8c68f2a0a03bc080810909223a7c76481e3269e25040dc81710e6a2c222fac0191606512c99993e5172a154c7bb8b788adf0f2c914445580321aec052856f08aa2f0c30b94470b59115625a84550c2e2eda2b7c0190d7602948068617179d15b61d28ec68aab4eec5d5453b9a96275222ac67d0d761ea4424882d0d490c36352868f1f024b3200cc30d00322dd422a801916ea0b8405286910d4a211c3c4830d157a50d451344e1923e03dc522448ba852247a22ac691014a1a9442387890f3a21143c988510f6e279218ec6a5108e2124407831c87631f7c2b7430d861a098400c8691014a2dd417083b10ad6115424592670c161a4435288510f6e21143c988470f3a1e2469082e124ce01041a8901706ee3f942fa448b80322dd418683b108aa0b8434880a509c2264a22ac2e10d2202940a484ab24ce38a479a43b180322dd4170830d0d22029424586a524ce211c3c483b108aa03dc65c4455938e1a4405286a5108e1e2429d8b7487631a4405286a5108e1e744078b7505c2499c07788491a421a8433e8d510aaa115426391bb2a16127c23083a529e620ec633856d076215c466c8c170ae712dc38a456d8a0e05d45ea8c0888ab2dd41708691014a1a9442287932ab2211c3ce87890e72499c13086a118ce334438a8c1718223f9c22a4555814a1a4435288470f12271c29dcfe7123d122e5ba848b18ad13865c68c3689171a4405286a5108e1e247f38a26876302941d88ec6876f21bc14b43b1863a33ba1cbc65309150c3600c8691014a1a9442387891c862dd20fec1fd1b390c2e3ad82fb813a10e481c8549299a0e5c31242e990de3ce20acc54f27a63e9492340f19df217f471c82a728ad034e67385071379006600c80d301e242c4255825f02b23b2c2f28b3482b312fc9ef40f181a600640528d2103c612ac6ad838d1bd5034e00c80f102b2034c17d8691014a1a944228793108e1f7c18582e927ca0e944ac8b4d14d62d62174c691014a1a944268813108e1aec1d882e92b0a18641868a7e87632d241db85530b410c2e4ff8273163e175cac38b7285f703c4069801902b20bea17fcad52852292217dc691014a1a944228d2103c64da4423878922fe1e4c3ce8ee518322f549a1958702da248a087c75b030d034e35080d30eb6061c00c40d382b2006434880f1014a1a944228793108e1e2439c86bb0d42138408781cd09ae0bec1708d2122fe55640f1804126d2034a17dc691014a1a9442387df0d762d842d986191ece29fc18693d524110736326838d0abe450c77a410f89c2056400c869101e2029435288450fd21aec35081cd05fe135c19d90090bae4324800830b25623f641d880ef027a043c1db847f05f64a945aa42fba622084417d89f925da24221dbc9f304222d221d8c6a109ae3e4c64083e08617175c180c7a70b210bfe1308691014a1a9442887b7108a1a8433e85e5236619341e095f3071a0cec2a59003076e4ac48048fdd06023e54185847f0dce0bec17f83771f42326c0968f44861727cc8db8b488603036c0998fa11e8a0c0464d8376839b1a4435288450f26211c3c487390d420b84690917f2ab2078c0209369071a135c069c33b21923bac8bf86870ad6164418590010ce6152c3338ea52a7e034c1c88fd90762073484387bb0da6391443644e18032137e35084a383fe061a235ca7d0a122a0a186c691014a1a9442287e9109a204c30c8f671f122a1a0ffc64d071a157c9718ff903fd0c2e2c890010a9611fc75242db90de381414b4159aad2056400c80f1014a1a843bf82da85d3254c3ac890885b7256416d8b5103724d0c58b42db87964f9434886a5109e20244268813108e1ce433e82db05d22d9c5ad855308ce15b458d42e9aa0e06e4289934316310b6e1e593e508de3b9c077817116ce1d644fc4171aa0e0c340be4159814a006434886a5108e1e248bf80ef1f96) (q (ReplayFast.packedGroup 6 0x19148a749db93ea29fc95c8b54857302f415c881291a733c4322865124cd1ddead187768e53153446940b7803a02da2b2c5650e5127663448edc88e311c46fa417f8a0e05fa42ec6bd10b91bde1c786f684e31b2413840b7816e3d7a4ebc6831c25275625d8cc88047572401149c789b62b522aac555201927061249122937312f43244367955a0d9c57c490793ae27744838e1b13b526de53a8a77150e29fc53e82e70a9a26ae33e84b11919148e9e98847108a0e947b542cba2f2148c165499d9cb6187473e46df8d1252aa012c0250dbe16b24cdd1832449264ead18b4c932327a453495a313fd24264c88ad7097624224c8d0271671263ea4f8828931b4ebc59f4455869611524c4c4631eed261e2338f7692f72fe45a68cab267a26b232ec65d1661040e33981030939259ea2089671911042e085819092e7531c3e2496b9b663dc4796944d17791ca6175872884bb1a7412d825d018238924b3c4b719a9102e20585488eff2dd435d877e8c9303dc32492d50d45259607b8cf084771a4435288470f1245fc11d85ac92c71afc50f4751a59a16b2151c2a30ea11b8637084bd0a5124b64968a912a5229ea4afcbb9188626d438a8c0292bb4bdc0c3494788c624524a2d12d091124ae7a18fc1045e08e47ec8ff30c72169248bc4bd251124462de8e670149242665f8cbd12122922487c6c11bf9242695c8ad491d7277c28489da91d32bb430b8ae88b0f228c9ac8586901b203492348d58bbe19023bfc77f2019234e34a82110b86401495c477f8efe16b245bc245082a34ea451d3291975227e233947c87533b641d44895a63632c22c3cce11a1212b46604227844e161c0e741fd83fa141c2868a3c911f35b452f8a4f095a291a436c6bd0d7e2aa2435c9c1135612b44d948538b7a35dc05240d39372034a426cfc9013d204e10a860e85570f54155802e8fdf1fbcaf646df8c8e1b7a3fec54b0db51cbe7b2937487430e84286872e8eef1ddc286850715951fbe33995028fbb5574218474d97aa1d3480b47cb8816419a3bfc68d0d2229923bbc92f0a0a24ca3b6c50918191da65ee850917b11d661d283da8e9b09140a2848c8e630efc21c42cb8596030a397c5051375183678888950c1908ae060822a8e5743cc31d4717895e26aa312d0b507c515562d985548acf159c155c2ab0c491b8e60a8c5506a22f2230fc61f1a0d1b8635e8caa8dbf19fc9ab43df87be478478880c103bd1b6e953860c8da71af435f8c068d63475467941a5834a3eaa312c4290c250b5623382d48c3f33d42898cde8beb565c21c42598d2209622cdc195032e166c87685f2859f17d41fa82ce8bfb3c4496745f5859e0fa41fb8f48859f0b3c1f583ed1e9916763148e608b0f557c1cc95348707435489283828adf00841f0456da9d254d42f542cfa0220fe47a34063853a08cc167923b00c506d60da83848ac716ac1b1427d84fa51222a8c7fd0fb914ee2ec91ac892303048c7447d8366028c060837088ab1b0c8b543a9abc654141e594ed087201446ce95d7013e02d4216906a874326b42838caa86832aa42828aa4861b25642838b628497092c4a685051291092e2868507168508de4ac850d169907f648b8505122507c6407882522c2518c2fe41e5993215020b8c4271f6505262b1832481e7092c8ca40a78d1e12d472f4019814e00645e940a7814e05c400c8149105a029400c86bb02e2029c0f8861901e6249c5498a751d522a52079c01902e2029c05286a5108e1f7c3c4884501e61a8419d82731766079458389632a1a2dfa0f2c5e50d0e12c423195f9241231441d2843910de05343688be30516164431f854b07323ddc24489ea814f029c35880f282e355a40534149976614344b840f38292006405280f3061a211c407853b248d03ce07986c90d760064052817103fa08dc34781e5259a2e94aa98962846f05c40798019014a07f4130854f0d921aec35293d32046211c42283a5008a1e2441290410a1a120c1d4847d128221ac8ed82e503ff1c4c07841fd905a3f820b8c82d014a029c26393d3074a125c78a8471214a1502079c0a5003203cc35d817103e2185c5868969175624449bb41f18b5a07948064171814a006405380f30d7605c45868bb71756244498b88b701de40e44ce41718d76185c2d6875b02e10796347864b19fe4b34ad38ba482e31a3c33e8b9b07422e92079c019014a029c26386bb01e6185c0a4c019179d03ce2d6868f160e33c4077856d093d029e07980a700321a840f28149140207fc2c3414989560f2c0a481711e2a259c2838bba83cb03cc0538019014a1aa4423878903ca07c411b850903f908de582875716f907c6053801901e6079450080a508aa2e9c26c816b0d52211c3ce878903e214245858a9703d2281a0f8ca93171e2c145be8ea703e20b8c8ed82490682034411b445594021a847fc41e5814a006435488470f120f2c0f2834303c6115458589672616141c0778ee7177511562858503128225946f4930a86875414af18ec90202042474f41e58796041caf18ee703c6079428181fd96161d5c5c141e596121d5c5c041cd83d60b1c28f40f3814e1b2400c80a501e607940e68f01137e3edc7dd929e83cb03cc05386c900321aec05286a9108e21144248edf068607947808fb70a9e3eeca4e41e582d6041c0fe81e48687) (ReplayFast.packedGroup 6 0x3bc0f78d510efa259c83c461198962e5c4ca8be5029638f490b883288d32f2437189c3182a33b40a5883284b34b3435288470f3a2cc45b18b1f12b234c4588424b805215cc4d0820729de20b435285ad108e1e743ef8611179a11a41258259129e33dc38a8bf88c23081c41686a5109e20246d88b3116d6256466595068ae7081c014801928b610acac894530d4a211c42787390f3a20242b9846f1d223804aab8511095605140d685b5042a10d43088085048a1d4472b8be513062d7460a475196d62cc4a8389588ae7081c014801908565644a2986a5108e1f7c3ce857300322c7c598874d162115ce00c825908d233dc3a68c1888d328044bd425998aa30ec32e939e805311a4afb8029040e0064291945302be1a9412c82070032148ca2986a5108e1e740af94ef0d4215ac0eb8573022a18743a88d210b7212dc2338ea50ae215344f28507139916e690b8c030b7226d23a8cbb917a21b862a6885a8ae7514c3528845108e1e743c48207178233dc37089bb199a15cc60546e198922f6c4f086b484b3211c3ce945316c62cc412c8b111a622c7a234c207003200a42919453040e006401485230eb611a2291c6c10c5253a431f848d810e09fc3684469840e0064014815f0d4a0a1442287e9108e1f7c2b581d708d2245c65284b708ce1514288909d197d11a62b581d729de1a94423879d040e31945e08cf712be32ac1d0894f286d0d662f58642850b211c3ef8b63169a245c59f415fa41610ac44f9067086a014c04a828b050a18fc246841902be08520f3ca7d122e2a02014c207003219fc3ac85230d4a211c42788510f1220243db875100522bc449f8abf15162a7c44d889d1d9e422428595d519ee3484170829f06b2277407780410ae2079c3628d511076259c56f950708d2146489840298d4a211c407861b00521b823a8c2070eb2148c00c875120ce0e943bb861b13263d9418e477795e22b5449f883515151d6634889072599148e10380190a460d344ec46e18d4a568c423830d0dc1148e10380190d4215ac29185b30ea30e8435288470f121b8456a893f272e2a2a370d5a31a6a4f3a2d9c1db0eed148e10380190b66148c31485612b2218fc917842529ed16ce2a484ab167e267caa98c6e8a47081c00c852307421a9442385b30dc212f49e78ad48b6716cc545863595aa554c49f45b38c36568c7778b4c8a471a842b58776816f158449a842b084e38640508255005e02dc7a88634840f081c263c0a50b9a172c2b58a3905cf076c3b0424b99c6249a11bc6a5108e1a8433f94ef0b5a4f3c56a813f153e2ac41d88ae6840f081c35d8617046e092c17384c70d222f244b8850b13c9131e1258237040e0b9c2a786170d764f4c1d286a5108e1e2433f89e526663c5c41d8f1505c212ac5e48a2312e10b9e12582070c2e1aec5b58959259a322a125c2370d12081c30b86bb04960d1c78582e70c2e1aec4f28f59098e1a449fb850712e1131e2a785230d490b9e966830d0b59092e1258237040e4b3430b86bb27a616b41d2830d098e3c5211dc61d03e108de1038237047616cca3a8a49040e08dc11d82e70b67185c35d85b32b4228122d9c50d12c908ee11b8207047651d449142e78d22185c35d85b324ae120c9e9423b92b60b8c44281ef121508de11d82e70d22081c2a786bb046e2d32173c2070c2e1aec582850d0ea108ee103854f0d764b344a189411292252c17389aa846f2c7c17389ab16b1081e11d82370eb2273c3448c21068e41547858207029633e23acc2370d1252ac11d44e193ca0c743ac94ee846f08ec11b87fd17a61a44690925703de13823fec7fd068e3e2c44f94ef134225ec348894d0b6525ee4b88a030c922eca4a6c9a10d4a211c3c4894d129e280ca948ce2929f1924493494d8f3a1e24a67897b03c6361a493c67f130626b44b883b11375227e2158f0b0cc2197c27d8501245e06b47a88214846f08ec5ba8347046e4b345888b4d0ffa2dac25d86a5108e2c7c3ce867f1ef20b9c1d88b631e16198432f95570142051412283448ffb396c316921d2a2a1512014c46f08560f6cab683a500521ff42be42599a6a19fc4a18941129a254c4a582e7113d08ee11d824b920e4ebc690423b84762dd41258b6b12b24b3454594f10a16186c2d6424ba59a2a2c30d94f10b5a0c344f783db0c520e94a078b728477092c11d82592b464e0c56a4907ab462a7a12cc24b04762d8412c869116d62c7c5458b4d097628d212cca75137e2c04585861b0d7e288a11dc259141e26b44b88f65047509664928943128225244a7861b0d7e0962125c56b04961d6c2a481d70956241c5ba8bd30d221a8c423878909b654a456849078d4215ac50c83a1105a1a8c42387df120e26e44e34907969a4bec5ac424b8ad61a84510824b147a186c49289271a4207bc4834a3d849615ac9498024944f19fc3d791351a6a21b60f9886c9443273c50cc9ef0c521dda507c61b127d26761a382d71339281e3dc8dba93df0a249058e510c7e35c42119070926b026c1e191bc926724cc2818507126924ce570850b12651dde215906718fa102c2f5424b8eee092a4f5c44b20e1245e1d5891693cb403418e8e4d11a527868ed875701de15c47bb84612a15277e07b82f70af64b4a4eec31d074a234c0778ee72b4621b4ad190d10b590c7633e831d0c8e))) (q (ReplayFast.packedGroup 6 0x292c52e821b142d0b2e2b58ad70a120b440f582ca85a323ac0f7846a84370b8c10d42cb83e627ca155cd0d0a123312148c0b5084a35c204cc3c3013246f2142c5c1049509665b485091695092e23184af2799086e231821a83cf0d240f3424396d24b2c5a540a19d7648bc05095570b6a06b46c7421b8d26086a0add22f2aae3aec315862d02b616d4296421b8cfe3ca20f8cbf90a3e330a0efc16d0ea5075e21281de834b536c530413f95e2142456a410b96d614245a64097812e042a040c081052102f605d80bd00520064360856b027e02741a591fd0556488a09fc087206102f60d2856b0d4202ec00c813f017a0cec0f883690eb20804ab4854909561a8c423828509b6090c9d78fbc827f1d6c05ec56b027e075c05d801906d21a8419d820103e202f425f8ad70dc63ef20f8c567085656441ef40bd81760064350833b027e02f42ce824a827f00a4a3380bb0d420cec10d825903e2186c09f421b817602f442380190ac218a42ef922f0435096635080bb0676006405e8847101e092c1b4856b20ce0e9412c8ffd05a23d8492142598ad608043e5840f1f8224ac2d8424b81760da4293825904963fea12ccdb12b46534a125d4ef017615ac7b0824304b24034ad1824a843702ec2b583691ec6086a155c09925e909de21586ee84b340348e2929f2801092e42887b7108e1e74125850316122c646e78b26849721443db88470f3a2ca45858dcf163508de09a90388437289c41c95a3040f4f0ca388b44837731ac44a40bb8176069605285cb0ad60b9c0eb419d88e2532a0aad10d070902ee0aa80bb00520d24855902f011a041c519842f0939064e239890e82ab00a41a480bb020e388c1b8903726a9046e08d81a51f2d046e0ce81a11f3d045e6b695a104bd02f635486a50d22081a05dc02901760274abe82d7243a38cc1e440bb805241bc08b8029205e086c05d81b317320ec49e08691046d02ee0148349022e046c10d80bd04b602fc05d81e70ad6004c0aa81930c72080482f808d08621b4442a83ff1cba3a1c78e853d15ad064e0c9856b271606ec902802d085a0f4c21841bb849616ea0c9c665260505560148349070a064c1b9816b09b2443ca68815b179a049c7ab8e2f1bfe395477e8ebf067e0554ab381ba843700a408d8117017615ac905860104360dc4160938b18c609dc1d88d7f0d220964970421b8692079c81786a1089218bc31d938b09d6086c125d05f10ca10c210dc423086a140482384d7030a04ea05dc029205e045c08d83490d4215ac155821b221e02ec3bc8385206e11f45cc40bba21e0d240f3820106e605ac1258013256e02ec0c994d102623d5c16542ab8ad607c430d88e90976523a125c49106fe3fdc31f40bb8402482c0098449296a4adc05d421ba8a61a8c423880f0556092c13b40bba05e108c10d84fb0bd602ea155d24716ea568c1b3424b8ad62b5c6a581ef049651c43bf42778ad6264210dd02f0846140488783b502ba198c20f41f18ad6514c877890883cf0414a4241e18856056c27f411b8052045c837811b03e257b4300902f096a06b4aab8526823700a42b5811704020d2476e811b1dda392410d8e708237046c014906f2bda180415c837103560d2408b8edd0ad639bc5e68276823700a4837840d022e004cb0482c301320214af686010ad608041a48edd0cc640bc0b58385096a064c08d82ab03c209140f38c6325ae0f9c56b8e831c76263c67441e7805215ac13b8e6f03ce051435488470f3a136c72b8ab084ef080472a8e811e32086e29c8ad683cf1aa4423880f259a3aeca77856b040200a4737814503ce076c10d89db136e36c471e93dd1d05079e3ef87730ad6075c0f3861b04ed12d683795ed042a573c224440d805241bcaf68601081a0ae41b881ab2af91036014902f1d760d2476e80132c1215ac100811700520d241b9816b032255f41c280dd026242ec7ab8193179a0b2e7408ea31caa357401b84e283e306cc6bd8370822f00a42a48545095607c408b86a9108e203c3c484db05964ebc9238757155907c604e921d081a396a08bc0290a9212ac96686a3108e203c2a2917906920b2c5ba811703e24584737861d074a06b431f89eb08610b2e2a4902f20de151461391790692180408b82cb1cde06b499a881288d300b498243b1920e2c4212cc80f0f12491c5e9938716e9092e348867f0c361a8c53e8a7715020ec44234207979212d45dc40298052172c2b581d7040e00640ed82070052172c2b581d7003211a412582590b7e2894270875b183e33d46938d0689c316fc350867f0ad610aca5284e1134e15cc35f874d0f3e1e9483986cb0aee1d5a2b9cbf3106a303a270c15f0b6509660148259162111a6125802904b2081c00c85bf0b7a273431494e90c8209141618995212a260a12cc2070b7e172c2b581d712e216f400c867f04b211a45e886290c8220b416184e1179206e4a12837b0aee3e72270ca5526ce2e0a234c54903b657dc25595531759096600c81db1729092e1038029162200642df85bd16622dcc31494e90c8209141619095163d00a610380290ae6096412580190cfe53bc78b84e108d2184437581b90e2a1a4469082e11d1a1a942b88351108e20ec605879d08ce16e238ac1b917822e2c39a814b242e331a375c207003217b45df897113061a4467b8d210dd6) (q (ReplayFast.packedGroup 6 0xdac08fcc150a122fe204cc09900da0aaa04cc13f04c21cbc04c8187173e0e3204cc13f05563c94ad1810a81271cbc101821b0b7a04fc0ad81a501263cac0e685c51e4a142416381eb03e1024e101872f0436516c09f826102b6159c215815d2b2217ac04c843508323ecc1ea80930e5a48bc10a80a103c2047c334908d066107360ad813f0b8a30540e68f24843717940c342038b7a17742f485e30596080c10d835e840704fc0ad83c30ed20f5c19782030a9a4ae414a823c87871b24792810b1ade0f9465f83ab19250a4e9e492b884b30b1c0f486c9108e21443b98789052609ea0add3c10e5e0d2409f826102b60964785820105960ccc73842cb827e09841658ad70a1209720adc15b01761cbc9e086c3069245ac79242598e5e4f043618a4282b7056c1e1825888471d8c95c415b8e5e4f043618a4302b617cc1e1c72f27820ed63618e1686bf3a3c520415b8e5e0d249e086c3170e04fc26e81f320de40bc0ad85bd1c8e0284211415ba7821cbc817906f02b61cbc1a493c10d862e1c785813f04c21374211824906be18f4a5a83b486bf04fc13084dd084609241af83b5840239a2197cbf30a12303a13ac27522e61dd2103c06d2b45080e3b68bf0831f063c1229336827f0cbc1558449065e04fc212872f013a11dc1a582070406078c8fe80871e161b241e142038d924a7c1019470840f1b242fc82072b420ed22fcc72f06961b0c2fc86c9253e097a101c6a92042080a224c32f08920aaa1e1c2072b420f0a2fcc1e3123a47f2224c13f084a1b2422483d72b42285a224c32f0bf204fa101c6c90b0a112410145f98e5e11dc5e68b6b0beb390479745f399761424680447788ee0aaa2f7d1db0f0e464c171834b1b3609141a281451cfd13765fb8509182511de036872f08aa02f4792415d82ba11dcaab44858d36530a212c72f08aa3c921e4cbb30a122f221ddd1fd0e660f22197c685065e0eec3978f070d864f021ddcf0b10710cbe397834b027d0b6e0f18910852b205c3c88293a86a0bdc17287b7167a1e6c0cc8d370a12353a126c6990d5d072625792148343109421a40678cda4ba422a80670636163483183c12bca1b340d080712c0602cc126829283431b0c36093b7011a121477b814c80cf072403385892691019e36081c925ba115436686c30cda09842c883c107760b6cab986ad0d72017c14a82970bde019c01e932110221c740d0832e852b0a049c6929b0e39072633686cd04c217d414a8591051e10bc702808d00ce1b6438586ad0b360d3c88f8639039210f426e85f30bf20a9c02e86268beb1b0c360858920be10c22cdc59b0ce11156343834b013a40e473f80dd206211544e98e31017e17d2251c5e309451bc698e90be8d0354343c3907b232638dc45b8e5686130d4481c80ef23b61e1c3c491930f620c24692464f8d02193a2e5d325061510360c385e50b950e5e3f2839687b30a6c3ae42cd8d0e0db2160c349037e3d3c1ec42238d063de20e5c96f01ee2ec20d7c743227a03540a9816989b2149a015c40d1511009e4f3802716de5014544402794ce2dbc57a401790ae2bda008c0210056009c01686c10d86005c33d82230d72017c926808d0e16019c1b490d709220b34718807b0dba0dcc36c8f3b2b3a072c23490c704c200441608d5f1b6e1c448a484432295004613086d90e3a18f40d785890ede1c1c0b480108447481411182bf0c7d19ee4378071016a435c2fa458b8d3250fa2c0c6cb278a16b22b2c5590bb21a64a1987010de112763ef87892b0a14344ef44738c3209248e091da86d70b1c0f4827506d652021e9cb3f0eae2fb21dccce310d50c960e3867b045a56ea12ecacf27622d1a04bc4c7012d080e94f8e26833b02ec00c4097812e1a240ce86c308de126c8ad8ea10032080c192419d833a080e339854b24163acc3c2849d074a40e425580970406186c9194203895649cc8b08581285a2dd20cec25d1d42025c2b5920b017a0f4c0ce83b908e615942ef808d299a433c101814d1b7e0c4403343b9a416097475080bd0d120c9619283b91eea10e40c486d08acb1b349f8842f287511ce2c581371de50f4e344883720be0234a66910107a5097604b856b017a417ca5293ff241611cc3378689299a09741e9c2010ac9025e05e8629012e177c7304097ab2210a42b086292bda1b041e98df10696025c21046b18d62337238ac1db0b391bbe7108f308dd71c9486484308477190c31f85bd04751b8e0f98d6685df0bbc1ee465383e60b8c87545a18b8615342d046378b4e43ca317c43d1e090a165348285149118b63c883608c57182431b461187c643cca0345cb878a040c83145bf9ad604e20fdc55f03f516e633992e708e516ce36193468b4b2fac74f41d78c72075a1b6c6c120590d962f295250ef60ef41b641d785a616940eb836520e116c6215956c8ae7179c10b452d8f4e432483144e39396138c5b8451f87760f3c7d944e381ee32f216ac51305a9138621c94030c8512e62338df8896b4dc42c2447d842a18ea235c8031dfd11261d291bc884733042848d08883f03dc523440d95a603dc49e43d38d3a53a4396954a87870ed451f850514a50ed6281920687630d2caa643719ac24c8c97d436783de4d62142ca5114da0a1453842e7895a12e451642d1a26e194c72c421b8d8e1b24a6d89f9147e) (ReplayFast.packedGroup 6 0x474c8e9d17f63f74b008f3907f604fc7fa8a2b05ce28c209fc7010061046e074805710aa11540b581231f524aec09981291fb6046c79c8f9b1f5e094409f8bfb2192135c34c8f20827f1be402d807700023a6474e8fb9003e55d40718fd11fbe00c422082992301048e074805710aa01fc06e8e9f0f8a0614a7240e981d204fc091814081cb544437e87d90c5e0392091c123000236d209fc0e91fb204fc1fb8143824a3ce209fc0e91fb2048c0a18fdb0a6a041c392813e828734cc78a9056827f3f5c7ed8e9118f64c64aa0412381d23f6409183bf1faa102479c95110dfa1f64086862f1fae55742d38fdf08823c12091c0e9077e3c5409187990cd208742184123aaba5292086c53d1f5d03a626584951faa035c23d81331e7200e4a8886f50f7a0eb41c780e58e4a3f5a06bc3ed02663ce2045ce991d3a1b4201ed6190111003682783e0800300f47be80c51e72031c7e8800d1fb63ebc0ae808b1f9e000414184890bed022e02d807907b1000600080b303ba095a01ec00d1fb63ebc0cd8539087e057422b87d50e8e06f40458f8f1f5e00f4058816b02de0732045c00d1fb63ebc29c843f02ba00ec0bb9499011100f600680010cee13f401e816b000202c4aff403d807a3eba030c7cd0faa117201ec00d1fb6066c29c81bd001a3f6c0ae898e801b00040ae8faf011600347ea803d1e72544401c86f30dea1be406b91850e8e03a47d480e521b6467c0de8f7d0a66031c82c8fd109b20dd40a98fd301aa0182072c2c901ca3df47d780e91f5205b47c7800101be00347ea803d1e72544437987b9024613649488fd7073a20840e98f1481d300347ea803d1e72544437987b90246000405880e902c649f40d240e5801a3f5401e8f392a221bcc3dc81231f5e0004058816f01ca3ea47eb80e902c61364948403d824600347d78001016203147be803d02de05dc7d48f8f01d2058c024810d02663c5201ec00d1faa03147be812300023ebc04590db0dfe035c01e81d91b120b247cd8dd71f5100f6064812302ba01bc01e4123a152003600692bb1fb100f67e88faf1fa60e244c2400d801a3ce40628f7d00023ebc058803d02d605bcaff8fa8807b003479c8123072a00f2091cfaf0002022c6748743230a003479c80c501123df2045c199032e3f4c030c1d91f3500f60628f7d000219ac33b80af1d323a7401e803b1f723e3c06f9422801b3ebc05a80b100c2022c7cd819725763f6429e839507ba100409f86f90dfa1d1c3ec81bd001a3f5c072842f1ef903960bb81e0801b10f4006408b80c2022c95d81428117000405880e502460bac0ec8fd31f5e04a48e98fd91fae01ec21e808b02d6139c70082c881170664674810b0e8a3f4404580c71ef9069626c92911fad04fe79c815d2ade01ac7be80c71fe9042e02d8d790215000609f8fd5039e3ce40d28f7d1f5e031c7e8800102ba02d41ca8d4707ba16542008fdd1fea560c37d86e50fb6208c2e985d51fa601b405d836e827f04fc7ec81cf1e723ebc29e800102ba0e94a8886fd0fb236843178fdf1fae0e743928d470b4e104a0d2cfaf039e3ce4019813f1fb200040ae853d00ca1bd437e91850fb2057405891590112115c7c7843d034907860ad8f8e839f04fc7ec800102ba02c40628f7d1f5e14f41298fd5039e05ac0bb816f1f1e3ea40ad831303a33f5c26c843d140e4a420e7c0c51efa094c7ea813f1fb23ebc29e815d21b6348c38441cd86263ea209fc00102ba02d474c8e9d25763f5409f8fdd039a3df406280c71e723fd47e88e1d0df6098c3ed8fd72aba16542e984c70ba9073600092bb27c5051eaa78fd6827f10142b18d3e80033f6c00085391f5d022e0ae919d2add00067ed843f0002022c7eb813f1efa03140638f391fa20a8414d800d1fbe3f3c3e9919d012a10bc3d68fd50912051a09fcfdb087e04fc38487d9001904fe7ed800101163f5c1ce80af027e3ce40648fd11f5e0a8414d8fdf1f9e182482f927722b23ee47c7959303a2246209fc43f02ba362c0ae956e811710fc0ae800d0fa61f448ce87bf0dd246140458fd1018e032409f8f7c8117057414f82a105363f4c7ef808b1efa073c7ea80e3039a094c79c41cfa522436c26c84e902d63d4c7d441cd9392232a045c15d018a3ce404595831fb9022e7ef815d0b7a038c7ea8039028e0e3c6d483af04722032000cfdb087e00047be80c5001a3ce47d7815d0007016c3e987cf233a370c0018064801b057422e40019f5e01d47ed843f02ba02cc0e687b91b86016c000800d1e7203247e881cf1fae022c20e826104d609942f68fb91c9e3f3a0e7c05b1e7201bc39241cd9b76057605a83e702ba3f641f491ab1fa906960ad8fd682bb02d40ae8fdd07d606920aec3e70c6e02d47ef815d034b38b47ea415d834a3f6c22083ed1e7203147be8faf02ba14e4a5641a588820f9c95d87251faa3f5c1f6807b1e720324062812d1f5e3f447be8f9b02ba0a8402e8197243505768ac81331f1d056e0b5816f1f520374942413faade3ce208fc1cf28b1042e3e7870c813337546e986d08127042c09f82610e5e024c9e0842b1e4a156c69d86db263e178c32c4093a782024c0ad813f0856564408f85c501321d343cf880b25720692049c093079102666838509197d024e9e0809901264e42085c15b027e3cac2e281a50216))))) (q (q (q (ReplayFast.packedGroup 6 0x3f54055800d00ad02ae0298f7d015a02740028f8f1fb210bc7ea848100860fa424f80611f5203440558fb901aa25e44cb871f08121f0c7ee8579076503560028f8f019b05b47d740ab80a63df405580ad800a014c7be842f093e3f540008f8f00c23ea406880ad013e022e0b5808b1f5d02b60028f8f1fb2120402183e9008e014479c8fb92a221bd43de871907664e9c07e408b800a3e3c7ec80611f5203440ca831e811310bc7ea406180c23f6c27b81ad011205ac89040899fb2014c7be842f1faa00147c78481008602247cd8faf0a7a5112044c0611fb613dc0d440619fb214d40308faf033606f43a587d915c620a2030c0531efa3f6429a843f000a3e3c0b5842f1faa0fa422b87d322a237947088f9a80a700147c78015802a3eba01ec0051f1e00560bb80148077113c1ce842d0bda00147c7872507ce14c403581ad03661d043a58fa91f5e3f4c3ec816d02a23f3c990845708823f7a00ac0051f1e00ec0298fd9007a3f541f4848121b614843818015015900f60298fd9000a3e3c01d8001072a01847eb843d011200f438483e707ee0fd43ec8f391fba116c02684eb0a6a3fa47ed406195c6000403080051f1e00ec41e405380a600147c7803b010a101c3928fd7087a022438487d908b6022c95d8faf0a723f6a045c4070e4a10ca029c0051f1e00ec79c883d1e72368c7ea8e991d3a0f9c1fc8ae3072a3f7442c90e30e121f6422d8533219216ac2d185dd072a135c24781d30cf1007e000801f12aa007c1ca8533000a3e3c79c803501160f7421d80531fba0fe46c64053803e0e5404587251fae4324299903d0fa246140668f7d00a64952066c0051f1e45647d7408b9e7200147c780350a6600041f383ff00ca1be437e920b0e8e1f64045845d0876110446b80c30c623f7a045c5330a8e01ae0028f8f036206b47cd8faf1f5205b4223401f8a923f54299806b1e72013c00f8fd680d7101c38d404faa224764317403f889e0332006cfd50a663ce4a8880e50dfa104c3ec862f1fae177caae4005800a00342a44033885e3f5c21e8e9d07ce100c2008f391fba00fc3e987cf233a1f1c0358299006652ea006c00d01165392006c005001a130c24a871a801b00140068431003f1344392400d81aa007c027839507fe139c864800d07450356000801f282e02ae74c8e9d17c5022e2688004803f007c7be8189011501864aa8f38807f10bc06b401f800a007c7ea854925761512010c4031a65007e00f8fd9026605ac6d18f38803f007c7cd802102863ea4002853307e255bc37c874718e63eba010cfaf00fe007c7cd80db007e05ac00285331d323a7404487050e8e06f40cd81991fb63f4c227904703b20c8c0829465073e13d40a4401f807e05ac6f0816b000a14cc3a384471f5d002612f8242800b02ac7ec810d00c23f5400f84031f5e03547ed80611faa02ac7ec801f07ce3ce400280091efa55bc01081410dfa06c43ec815b01af1d3c7eb4009800201f4a0b842f1fae01ec21e84570fa61f448ce86e900ca56040048fb9083a40ec14191b91fa2357c0858fd2800b3ce47d780ab003e0f9c0b580211efa05040b58f3901aa3f6c0558fd9003e0f9c0c28fa9032a33a43a28743233a44f4032800502a6136482b40d581563f6400f80d502d63ebc1f3898f0a6d03567d780ab00c23f5400f80d50806050206ac0ab1fb214d400f83e7024a3ce4414800383361f4c3ea8003233a1d1cab7806b2b0207047be82c51f7240ec7e8406181563f6400f83e701aa3f6c29a843f1f5e01847cd81251e72544437e87d91e09018621f85350942018408940d59f5e03547cd81b1089e14ba06ac0ab1fb214f400f83e701ae03547d480dd035a49f40e8816281ab02ac7ec853d003e0f9c06a87d308bd035606b80df01563f6429e8c731efa496406a8f39003e45443b3844f0812028c7ee83a51fa60d441ba8fd120763ee42c985791819037e00f80ab1fb214f41f3816481af065c0558fd902d633a43a1918521b63df40c281af1f5103560558fd90a7a007c1f38be12a2102ae00f83e7000212ac09981291f5e3ce47cd83ff080a3f547ee951124161bcc37d919d0f721b9406b8fdb01aa3ea40558fd11fea208c7e98da71abe3f7a06bd5110dfa1f6429c843f1e090356227928d035a35147eb40abaa221bd43de86f32282482c01c819700b6000474c8e971d363a7403b80d50fe61d9c34b80ab1b861f1c7ed8441087a3f7c7eb8d5f1bda0e747e982fd01ae1b5c0e2802f00aa4a647dc40d787220e4c42f40abaa221bcc8a087670dfa1f6401c8001053202ac06b8fd308ba14e47ed844f1d55035e0008357054a55e40b5816f1efa0a04a0b40338046582a010c0331079007e01081331e72007c7ea80d71faa544437e87d90e4a051a010cfd901d2008463640578a4e136479c95110de61ee49488fd708962074297402180021c9c1f083e30d66008405f869b00e24ab200dc5e3270a006c229853b244d007e02b80e91d323a7442a801f09ce43242ac94c70d3231b49b6400d81c2037c1ca8e991d3a003200fd20b01fe03a402b8855072a048c7d48001005e046c0388455027e007c0718fdf1fb2057400f8fb91fb2000474c8e9d0062030415782b31b923f3c7e9858b067e2b1c5998be703d228720aecf391f723f44aba86fd0fb2224209fcfd9072a) (q (ReplayFast.packedGroup 6 0xaf495b8388836b073435b8b591c162dac4ff84630bd2178c59f8b710ebe1544622401fa1320d24a3f81b50716032400f40d181a21f8a0e8c6b3039f19a424c41cd8d6603bc332866921322c4424c8bb301ee385c4b841cb961a03dc4b441c58bd618a42b641bb9abe0e1a0d9c01b0401045e85881b3022e11343508c6d236619342f2855d190906de0f1838c822f06cc0dd8617022d06ce4b384ab0ffd06c60f48ad8835f12dc66e41a9a3b6305206ec3a901de037417b41a596ea029492341a199ea119c66f419f85c220fc8bf41958d3217820c7c1df1dfd062603686a4830b1a448398849270e0b6c35241738a9a3f9c0f785c3230d05be2e182c703d6108a0b2c2931679058e19a814c82bb03dc0adc1ef05ee09a41cb878e82b310ac00a8eba82a7203c0f78f3282a3156c715400da7ca0ffc006414b9a9a45fa0a4c6c30de1047e1cc811e828f186c37140b981720ae20a1d2ff12b90506347959480471a34011413faa0a3a22007c633001d04f635f8dc0825302bc300412593821e1a091c50b04d609b40c1411b8cfa160208cc01b191d044e30b81588223325c644899f106a31ba087c2d7037e0c0c4378944821b0274160410b9a0a2f1a07fc093137232d207ec111057a000207dc14b182900362ee800d26d103a62ee808e81cb086c430818681c711bc77391bd07b60614aab404383e6153c30c82e304921d5c84090eb0f1a1e1c021835b1032464c42085ff0c0634940b982ad088a067c8ba4091812228dc07781450679038678a94151dcd037e34d8e5281bb078c1a140db8d32531206bc5d90e4e4f941ff83950aca491206ac7891fcd03461d583fc819b156ca9240b3878a214a056c3c50bb635da055c5d90499027eaaf90b7051d022e07b864e811348042c6401b8a8a006c2f184cf270a0c6c22983dc8037043c00d406783962c3a028cd3f0a89006e00d838d0a8a4da469f401b8a8a482c00d806700a210d421c8c99089616241448643011241c41a6405180ce006c146805080cf151400d86871e161b4464c806700a340ec028864281130a1c018c06722d5008e3498ce4803702242ad8c270d0e3b74360801b0516008c06380310b220f3c04f401b8112156c61386872bb21b0404580ab05ba0e04032801b0452075c11240ab8d0e3b742ad827304fe18e4307401b8a8a0684aec855b184e022c06181b1036610e41e580890c9a580c360868700360c9c32c87150d3e25cc09c408b886a10ac16485448113156c3268545234234fa035c14b0d01019693f91a080a316242eb843900a22132030cd8114d22bdc0f48b7080af009c7e2405396e2013e2868648809334b469e95b11ab9011e6af863e807f318468681b913a100f60a5950703722d7428a851706f20dec1a9826f1c2900ee34d908a806703dc4de4021869602740c78d9a803f1adc2f48071003a01246de813c801b0c6c2b2400b88024322002ca5f18a634245778c1306d62da2001c0b3056a570a000cfaf007a3df4002800100b60ba2000c0010a72000c7eb8443033601ec0db803d1efa002c7ea8005000214e40018fd70886066c7618fdf05420a9c7e88fcf239a05ac938400b800a00f47be80010a72000c7eb804f05d10016000853900063f5c22180051f1e0f9c0058fd500860e3c02784571e721f4c20387bf2a6e3f62005c03d1efa000429c819b00063f5c03d84031e72016c019400180063f5c21e800d1fb600ec01f8fdf003e3f4c0cc800d1fb23f6c0018fd700f600147c7800100163ce401a806500a61be415287471b1e14f4035400b807e3f7c00f8fd3001a3f6c00280010016011c1528d8f036204f2005c00d1fb23f6c0028f8f00ba002c7cd80211faa120403040479fb600fc7ef8453003e3f4c0cc800d1fb2000c7eb807b000a3e3c00091e30dca00f47be807d008e015c0b5816d013e3ea413081ad01860ad41238fd080af06640018fd700f61f1c3a08ce880a7016c8fd403f801a3f6c01d801f1fa60ab40cc80031fae01ec0028f8f007e3ce402d9110807f00fc7ea80211fb500fe00f8fd3055a06640068fd900063f5c03d80051f1e120401f8f3900a601740058f9b1a6e3df402b806180063f5c1c780051f1e010c1d687bb0f821ee4272841b01f613640b5816d26323ea2029c0031fae01ec0068fd9003e3f4c0cc82ad007e3ce40028f8f00a6015c7be95b321bd015e1f3886e80a700347ec801f1fa6000c7eb807b03320ab41c780051f1e1204021916d0f7e0eb201fc05b07e24454a87401f801a3f640028f8f0a7a007cb0b8f38803f00f47be800d1fb214f47ed803b000201f46af8fdf0366000c7eb844f003e030c86082991f9e36843eb86f70fea3f5431083950806354a01dcfd907ce0fa46998fd4801b00347ed401f800600046a181b3218246e200aceb70a4d003695d843100073ebc00f8fdb0336007c00a816b1f5e007c7ed8539087e0034571872508ae101c0018f38803f3ebc00680051f1e1c9400f83e7080e3ea479c8c5d09b2147401d40159f5e3f6c00a85390379007e0d6803e802b00547ea800d0e8a4674a8881191e7100560028f8f085e00547be400d80a63df4044808b00a63df40068fdb00c23ea47ec80051f1e10bc24f8fd507d214d4240805709821a8400f80cd0771015e0028f8f01a21fc438c80cd12f100360298f7d085e) (ReplayFast.packedGroup 6 0x23cc22a8e4510ed02c603a80a500f601e482f83051fd502ae055807700f202c2055c0ab019a22ca055c0ab11f103360f788888157006c055807500ee23bc4798e3d11cd02e60668116815702ac03a807700f2041c05c88dd1166222480d88f3003605fc0a440b9820e02ac03a80b9003606040e486911175072605580750d4a33ac052859d11f5060603a8a3910fa21fc3488ed2817301d446c80bb020e02ac64788b90d2202e42e88880820f1b0c05588d900ea01dc03c8107030202ec45c8881115a23243489081017207a42de9519112d060646c86c3020e01dc03c8149111222cc0bfc8d103de42020a4c075015601b405c868f11c9041e52195e681731a9403a40b19166420446840ab908e029e3ce80ab11a1024608b86a880eb02c4053807700f601d447788770122238c71b87fb0e7e041a048c0912ad223ca048c0a710ee0244058807700f601d447788d9037205fc23388e6816323440538877120a02c40a488f31e2603bc05c414980ee01d447180ab0f461cf4083c181116502c60588e450e6e464c05540b181222362053c905014e02c444e88d100ee01e44598f3d111102c61d8809d0162041c03d807502923dfa058c09d016201d403c8d851e0d02c605886992ab902c61d88685039207c484784f901621b042fd41f1820e0ec404e807700ea05247b941c98762262c98e414991ce23cc28988ee820f0ec429340b9820e22ca055d2bf1165029e053898b01563c1a058d31d267642ea055c07b00ea01e43618871013a36140588d90814f024426784d3014e2294453888d00ea006c456872711f615342e0823d10f5029e269807500f255a444e80a7118222f4312869901561abc46485bd075609e2053c07700f242040f981e900362202048c0a71c160242058d33b02910246053820f012223f477c882b0f4a02c2048c8af01222264053807500f2233c95f87a106b6210410740918dbe238404887a3016307244674091812221d403b80750e7a0604457409183e2080c47e94ab0cbe22bc058834f069201cc16b9549119e041c04880ef0172388c0614203915e080c47a8ef910561e9495f88ce8407006c05341f1913207c447e88af014e080c107c01b11e9080e03a80791df21dc442041f1910e226416688f503d601dc03c88af2102233a058c8af119e4afc3cf9073243a2264a408886814f029c47980b11209072695f88ae820f3b1495f40b191de007c26684d5067202c43fd87a5020e4afc0f8410781621fdc3f687e11156229c45484670a2631140e48107115907c605887f70fda1f8446088c5117a11942898c4503922324083c53b11f502c603b807b1c6e405446f40a7920a029c2d98685221e10ac6b880b1106237ea053c3b511e6234436180a7020e07c4285934707e621a20f8c07b00f207c47668b7483e301dc03c8e62820f178c03b8075116621dc95f87a30e7a04fc0c088e2814f240430c85b31139009601280bd00da029cad1810716d62d6404b8b73281e0e941078ee716c5009605e806d004a568c4ac40a78126186c5e694970126186c5b58b5929e24aca012c16b005201b430d95a3004a07ac0f8831d074a01b40f88b6b014e32bc80686bf13d9029e10189f70d7a029c4fa42039e2a12ac80686bb20ce2dd2012c16b005201b4ad1861b004a07c62858b6a835306a45b541e188563c9a0efd221052d05360a690cd00e104460888b3e83bb53645b541d9893e01345ce41d7894e339200fc339003d074e0f481ef13325664a998ace836b266c9c441b180be55c20d0c1ef036103f686482ce805b4a6c72d401f803e27fc35b85e3003e0684648909916222dc4108872901fa2a2a00fc6b70bc6007c53486b70bc6007c0d0909903ae2f3a00fc6b30cd2074c70581b50d6e17a40d0801f0cce324484c81d92426077c0f7802d2572205440b87e50f224cc45d18bb925f60772016c02d153d077e50886830bd228e4170854d14a2298442e80a114b10766359866903a6382c0da86b70bc617a400f85bd192242640ec81df092e0a120efd09919221acc35b85bd003e06842f48e0b0cd2074c0da81d9005a2f4c5dc824b03bb125c5d9402d842200b400041d9947232540f79247102e1e449988ba283a7324435b85e92191073e1a4947e805b0f841f1802d0455068635b85e3034106d624b8092834332445368c9121322f447058c911a0e06d40e981ef003e4cc43c787e5039e382c3598669192207648128cbf28f23c544e6861f034233d46388c1e83b3324466f41d3992234420e7ce0b036a007c35b85bd192242641d281cf0bd2178c0ec820103a62bcc56d8ac513c607bc2598fc083a71adc2f183a5036a007c2de8c912132074c0da81cf0d6e178c1009099192216f400f8e0b074a07642f481e924be323c7e084b319ad074e50581d314c507665e28cfd15d6074e17081f305e9073e3598665268d073666f8bd1197e273464984630a1a12bc98a41b599222dca00fc1b5192207340e98b49039e1adc2de85e90bc627ec59d8b6d0756007c4a9850d20c21f8c40091b124262a1a0e9cc91036a073400f81d1939a03dc65f41cf836a03bc64881cf03a2327a0e7cc91036a2d5407b801f1361073635980ef039d06d635980ef0cd212640da81cd192242640e98a48836b06d407b81cd03ae007c49141d7992242640e9c2110002))) (q (ReplayFast.packedGroup 6 0xdcc59f82e1030a4e1c3d987870f221e4c428832b23d228e2105c20b042e2c841078a7a842f325c2ad82571d92078c1058ba31a42085c1078c2c842f28e42ce821684af061c00d81108417082c64b8ba30d2216f451c86a5108e1e24a148b3e8417325c1058ba3167e156c2c681e3003631b479a420b9746156c76481e31c5616f4105425383d228e2045c50d011509461a382d71b3d093641a80f71786296c9b58cfc83f71b1435d81fb16e9088e05e8222829312f40a4424998ea1eba083c11b108e01b433e87af020e34d443686d2820f19f43d781071a69091ea8e8dcf054641e2122c9d70d8a05ca02bc20100ad090e35e9542847b12f402742358cfa23fc08d422ba0ca14fa0eecad703b9089649b89512852246a111c0930aa908864bf861912510876171821d286a186448f421d822e0604498892f1f0e24e210bc5c70ba22b1206bc5e32722178c06b87650e5506263498988823f00c4a7e8189023e48143204189841e0cec00c80310d0e0da47f1821723661564018820f06763ff464b821d03120fe479f421d86763ff400082d9043a3fba10bc3691fc63b8434f8623000234641b48fe31ffa356410b421d846a29ca10bc5971ffd07360e68b72806300c410b858904370a3421c42178bca175c18085e50bae4322059c34309ad00f608d88510f6e213c40488470fbe1e2439c809302ae02cca67817f16d62cc458f8959116212ec01e9288841f0d1c01841bf90de06fa105cd21167d081e15d93010c55080e0f98337213639cc04980b083f701b408341f18d7a35ca0e6c1d1039902c60f980b08393185c11141b189a61c9a0c4c5992c0216420c0c93b009e2b420bfc75718fd055e08d88470cfa1ebc35e80b2827b04f45a64149897e32d209ec5050165046e03686a903121a3434781170e2a337a08acaa302360454557411b875615ac1009599066e4e4c9c8800b1f7d04560368aa7154612f41d5847b0ad61a3c0a086a3155a211c2b387df04ee0d04904410782361914328918c80e701cc0d840f980e6328a07ac0730415037e03990e881ab01cc8a540a388a6028a068c01b0bd5011e0238544819b21e477340cb899a007a058c61b0949022617b86c90f1a200403c400d811233ec0068c83099232ac0668cf3003632ac5b180b3178233b40498ccd095a4bbc07a80f9016201cc23180b317821a5c0448cfb001a320c0668cf30bce2d8c170868311da1e1c3c787e524120e946bb8e6b19f2155c37340b181662f0434b808919f6003464180b1019a33cc2f38b6305c24e1c0f1858f1cce16341d28e6b0a96376a058c08919f6003405840b3811233ec0068c83019602cc67940cb811233ec0068573190502ce06680df195502265b1808915ce02cc0658cf3040e00a2065c0b31376003464188f1022a032c06883651955032e0068c830782214a059c00d1906032c6798115020e01b40598bc11956035479a41158112517c5734107819633cc35088f1003610346768cab09761aa442380cb19e61a84478840d1956003464185e50cfa33349fb8463027a302a065c08915ce4f1cad140898112032c22a847881970224036800d190626ec0148cf310a602cc1d28cab0dda3332044c08919e6032c65584551376013c06ac4b11999034607b82f727ee3e12065c08919e6003464188f1078a07ec2dc93408113055c0068c83019a34846558bc127ee06244238089247d00360838a59001a33ec2e886a9108e1e240658cf316c607bc06840cb94b2003467d85d1020e2d8c06a80cb1376013c1a18caa8197003406540d594b2003467d85d1020e1aa4423878916c6078c068c7571815003606880d5099a32ac9c9800d019a33ca06ac72701a30f9c67a811519e603545e091a9199a0344266847107c103463498a59020e32ac04980d081ab296408a8cf319ea2d8c06a881b0291034606892fa82931d7c666411587ce178c2964107820e33ec25b8ccc820f29642558107178204546798ccd0e4e33d43af881b01aa2d8a08acccd0966006c6764107a35233b42598ccc819b2d8c52c847b019a041c7058092819b2d8c0f7847b0ad633ec06695a10b9a186c573809d02921d6c67684bb0229052604e8c8305f612f46768115a626195c74a410794b2041c64183ab022a2f049c98cf506e2333208aca590b9e07bc7f3884b0f1a33e440080e91ac233d2083c5e9199a118c3ad8217211613546768bc10d3212b467a85c31e3e275a066ccab13762d8c07b83a119f600a403693f711a61a94362849d108d02c626a8c82815b077c6cc40ab883e27f2053d53105ed0246ab686730c2502260778d50808701cc021407b8c364ae468c94e90c5209148b740798b864d9203bc61d02290086077802080eb0b5c72d8edd077501ce03a80a7108e01dc44480a7108e01cc03a8ceb11f622ec34890190d4a17342e888f911ba006c0568bcc80ef062434788e680e701cc03a80a5120201dc77c4073920201d4052807300ef209c424809080e701d405583730032033447d807700f201cc32386550312211c3c4879d11f24da40f1834505e22282039c07501560dcc00c80cd11f601ec03c86050c3a23e403a80ab06e6006434e80730d0e15649b485d727ca088404485bb1be2147c6d580b104fa1902066c075015601ec03c868d0aa6062430188f9108e186400d8739113a) (q (ReplayFast.packedGroup 6 0x32d405180491b8903b60988036814700dc00180a281c700dc0018f090147103c321408780a200dc09b854280a3000c0288643081200da028c0510c6e3bc2028c0510d0a02cc34480871dc60fbc26b8ee8810f00dc34386892b71014601b80030c86152420885a700a101a61f480b28073000c31f4037806e00e402284051aba000c36786850d1234e42a4853d00d20e1c0768c3880d300e402284050a92000c31f80a3010d01160018642806f00e40018643080210142ef863f07ce1a1c342868901c607dcaae8469006e011403486fd0fb203d42a4888e81eb00e41f3954f1e1d03ae2d385ea810f000c31f86430d0e021c23480e388a23102043c087000618fc07580e301ea1a1453940f58d12292400186430d0e03d434285eb01f2383400186430b7a1a249f986a3108e1f7c31f86cf012600944f49209051e0e94103843081f31a1c53440f5800618fc32185bd0d0e18a42ef80b314d21a1434480f5148e29bc1258545012503d63448a49028229c2075ca510006038c31f4087800618fc342868909561504447808701c707dc022408789561a242a086850006190c63685df0d0e18fc2348d5880b7072c5d540498962207a022c045009234f41198e64809308e46a0404580063524736822f1d2500de01b8d55008a34f2001c00300731c9402494e4806f00e401b8e7a809356dc2184003a4161b3c0018049010e016c1998385223e16fc071875b080a03d2071c0550659016e001808700b6177c11440c7829e0902043c003009203ac3ad84050d0e021c10086850d1203d40718009018e399471d80bb0a7a042a07ac3331dd2002473840eb8bbe000a063c44d1145016e16980498006012415883e70d0e021c31c820102060b7490680c900c238ec7388d3d1afa3a2c18a831100b655bc6f18e77233a065c07c4049810e031c75a83e70d0e080408182dd241a03243ad82f90cb6198c36786850d123014194903f0662047409381910092058407a896b0771031e00185bd07ce1a1c32f865b0cc61a1434482b32672021c100810305f20ca481f80eb06621d6c0938093009203d400481170b0d002634386850d12002444791c303de113466d400380060444047955d11ae10c2001c3e70d9e19840018117014a3bc478e84d1080e0ffc09a812f1cba359478680991c0e00e4a88952f032e1be417c87472c220dcc8cf81c102da4b6471a844f10860052001c0030d0e1a14043802704020b4c12d8b2f1cd1000e68e8003018e1d6c21c8e2d0d0a021c00285b52591000e68e8eb50cbe196c0618003244d044605f80b508f903d67518efd1d020aa407a41038d0a0cec343820100c239c207ac1c7045e37446f940e38d0e08040308e808167038c64980b3036202cc07a833701c6324ca4480b281eb02cc07a8755185a322407a80b30a522cfc34180d701d2323c64a86170206267c73c839a820702cc07a80e9192a02cc06b8c8f17462cfc170837306562fb41848ac9024a085a07acc9301c702cc07a8b3f0d06038c64a81030a52185c08987aa81c728e459f8bed05c60444647854d0a521bbc79883a50f0e1e4463c818906c231bc23380e30019044e40080791471044606b80b2820702cc0818111001a1414283850318de267c64484c5013a262c0f24111967e02cc3618111170e0d2c5f6899f0a1a31bc23784c51e2a567c1d28c8f0dde28e2088c6c3016632242858f07133d040e0888ac9167e0be40814111974628e436480b3167e05cc07a41038166035c6478a392572205c3c885c304c252041008b7b0d36040c5eb90ad0405040e95c88170f2250d416f80b302ca05bc1a78209090903d606b8c8e8167325c07a80b30206046433e8529033a046c42381850f5d040e59f8c970206082c6474103803602ce0898c8f0222040c05984550be102ce0898c8f030e325c07a80a50226323c088809302060ea4a8295d701de045c2dc930b0166567a081c0f50226323c0888093192e095c08d884710921e241318103034e0ea4077825305ed040e04986c9014a19f4a8283cb04ca040c0f88ec91ad23052132d5050796040c76481e30eae03845f442638222024c0898c8f16d617c428183cb18ee2cda12bc0f50226323c0888c97014a2e8c34886a5108e1e240c380930be24fa41d44111992e03d408881130cfa14a4131811b108e095c3d74263992e03d464780a50a52061c5d186910b5a1a94423878904c618645ba94291471098e53d892d270e45fc7148ac084af325430c8ac88167078c05941118226323c0188455027e0442089c0f5192e19f4294819d0236212408987a9030b185c64a4113992e00945648c9701ea067408d8845108e029463c868f0226082c5ba411381262094407811322c2153c2f883a51ed63054285897481eb06146478c9701ea02f2105d5dd1471069e3038ac281eb061464b85290416267c647811b108e2cfc24e8c6f04ae30b442887b7109e2024036956918f21a3c46d8c8912ce4224a838ecf034e146414f80f484af325c0c28c8f0236211c3c483332426085e4c683d28417325c0c2820b159204161a5809d2982021c8fe81df0322041470f420b8236211c0368c8f09b62cfa0c2c18504162cfc64b811b108e1e2451c948117d9082e5648c97030a046c42387890ab600c42c681e307a506162ad8c971746095c76481e30416) (ReplayFast.packedGroup 6 0x1d6c0368107022a136c58f4115822a55a45524107908e046c05e40878cfa53c43d74029869a00a430b861b01ea2bf2014c34d0052046c4238165010e07cc08c867d001a090c49f4087869a00a408d8847101e01b4043916101ea2dd2043c34d0052046c42388250ad619f41d2810716ea046400682431286021c4924107a0ce0c3408341658052046c4238789101e01b433e92470afe161432a83a505e22dd4833800d048625620b1d4d315e2259c49f9507157d058626c850502ad05469ec8958829f02cc60a897728de25f20a0c6c129f6445c0c6410d841e043209bc12310ce060a097c46b2a55048e3648271261e1cec39e90730f6a0bdc091837a8257152c1e34129801a1b0c06940758236038a010c75723b6078c0104003800601d2093c0031ac5049600182ee823f000c15b411d80060c3a08cc0031e15044e00183628223000c0ea410b800654fa084c003106d040e00190548203000c36840fb96ee0b8c61140a980060efc265943d1aa2040424b81090cd219cc33b80a92bda064c398843101f6182412a940311aa1f7207dc0a9077e53a43ee40ed8e4a41aa071c0410d4202cc00d80e30292024c0c380ed014a047c07d8b752586403430c810281f702940a486a9108e1e24049810b01f6029433a900d022225b424581808223186449f410b814a03fc4e140fbaaa603ea081c6a1023e2a2a07dc8470cfa040c07d8b4c82072ebc4b081f9152503ee423878905fd03b6020855b01da00c4831859d0c1903b602081030bae03b407d80e681db010408185d701d9040e2ce804101f335dc076c55b0c19038e02080f901da175c071855b1d9203ee86385fc81f3010407186a1030e03e41d4941729f103e600c804101da175c8ef8e5081db000c02083bd0d42038c0c38f5522ae2fac0a880ed0ce619b4333882f075103b6715804081c70104350811f00620542020c0bd007300e462c8039003202cc0768bcf16e22bdc0d786910bda086479a924f108e2114428804103d21e743c987b701c503b601c80ed001300245e740ed81da00e422c801881db00e40598c5901da2dc207ac0031db903b664e8267003217b410c8847108a21443c4879d0f261edc654935300822f3c1bb8691190e08b4071c2471835034e00190308187000c887405b800640b201cc05b2ad203b4069805b08de11ec05d803901c6030c33e80b3105a03d492786a701de211c24c89cb15ee55540fc8d130522056207ac0bb15322edc5c282e321422822076c0d300b611bc07184ab1df6078408b405b817605e4061805b01c60bb405d86910d46211c3c484e326a5016e05d80e3018625a45d5805b2aa1034e05d80c301a6038c1e880e30176034c01c80c302f2138c00680bb0a8a14441648d71082a2d7c9278baa81a755a405d80e30072030c4168bcf0d6211b4069800d249e1a9c423884f0f121e5c4048cdd09de08940c780fa81c7000c0f3834900720804368867b00c21ab2023cbcf00c2348201cc10d017600e406180b3008e038c25f8bcf139629a434882e10ba2406c9338847109e1e5c4048cdd031e0c5c00640e3807202ec681404781760f4201cc03922f20b5c90e8129008d00e61a380c3017603140528bcf05c21a4493380ef0072138a062c0032955030e05d8b708147000c1b64099866a007c1a481631ede433c1c240878e26392a037d5690049010e2a781f30086391c13a91e708e5014672085ee8097186c8da4049875602ca022c9111ab64d34af14039a03e542a01bc5e5071a19348d983c10ab62a7421c400985f200a462c82f90052002460d830714d1002617c8019001216f404782f900523442004c00905f233dc34880290d4a211c3ce89cb0c2a306a004c2f900522dc2003ccfd004a2baa001c039006e001c2048045000600dc02886cf026204dc09580991e3a381cb0d8f22800700dc02886cf00121a1c100804b1c3e04c400181df025603147d38205000e196c3318d5f066203b2004c007006e000c00484110c8500260048007009200dc34386850d120114037840908063a1c786848127c22d2a037c045000e00dc2048f1c808b16f4022400980a2002401b813701e900262558051006e04c46d685490011001e01b80030d9e01bc1db800680df570401b4007806e21bc01b8051026204dc05980490d9e1a14344819100de001c0438e3b1afa3a040bb8717103d021e02486870d0a009a003c0031b5a36e4135800680df02cc342868915a600ac6e584af15b901269058087014603bc07180ed0236211c3c48051066600dc037812b026e114c344865b0cc6357c19882bf018606b4ac7865d0a9203e402495b1299d03e60018efd1daa0dd472a40ed806e01bc028812b026e000c367868525b6482c0dd40e38d0e038c052862909e1038e05180b301c6014401b80030d0e1a1409b8ed51e3a17ac43795c10b2a16a46c98e81064a3a8a071c4b7103d028e02880370d12028c05981370262372c2a481488147028c02880ed1b961a242a48bcc814700dc2088044810f014401b8087014604dc07140f58262372a051c0f9006e1b3c077819110de014401b813707ce03e4077816b010e028c07a8e551e32066c21f92c92af606f207cc051006e04dc02880870d12038c9648cb516d603dc4e140f58d12120496b8cb481c703b43448bcd1b95028e34480e325ae)))) (q (q (ReplayFast.packedGroup 6 0x164049805d0032046c42380770491017602c8093000e030c02e811b02ae211c756807d0f1201843ab405d800e31d40528223008e3ab202cc00700b202a401c4059800e00a433e811b108e21243c481dd00b2126c00681f11d5a017403e40598236001c014805900ef3ab403b807d982e186455540778236211c3c4800700bb520457b4059908e001c63a80290cfa1ebc022805918b101160038aab008a2c7202cc0071a262bdc026c36b16e101164238789000e0964a408bde807b01b40124029807a27fc026802901c6046c4238789143e1d5c0f18044805327fc26f8029124620d4524404d809a27fc26f80a900b20174036891103c63d7202ec6a9108e1e240db875680b327fc014890d106a284a026c029097e02cc05c80290976292201ec00714d100a60038a6900362982012c03701c5001e02c803d0166013405e811b108a1fa442388250f12203c036800704c200a403e86c9074e4a7c0f181f5004a153c8b083a5086e01dc0408ee7019a4ccc08b80ef082a0bcc32582e501e2017425488c2810301dc01280bd0236211c412807d0d92153c003804d00da4a7c0f1880f22c20e9421b803d01664e540fa83a70f1209844bb88bf2baa07fa03bc025017a046c423807d009a01b44079161074a00f405993952bba00a43c491db01de3b9c5244025809a01f405e806d0d924a7c08d88472bba1b1c02c879d0f12001c0408115017a046c4238789009a01dc8ed80ef00da203c02c807d0d9200a435a80250d3a345a03bc029000e02f4036811b108e203c3c4879d009a016403e86c9253e0204213803d016615ac35088cd1da22ffc0438c1d00ee1b82043c46f0d861a740848d1f00490206010808680fb01f402c94f280fb016405e811b108e01f4a288617184101f605e811b108e01340e480bd0236211c3c4804d0eae07bc02c8a708053016401e80b3009a02f408d88470f1221140068e6b00fa1d5c0408091005215c4a1b409180fa013405e811b108e1e243ab81ef14a1020602680bd0236211c3c4807d0eae07bc3ce80070042003402c88450a0e020401480bd0236211c026879d0f12001c01089b481030034283854f123d01f6026808103de001c05e806d0236211c02c807d1cd6025450d86170121025600685071219024611a80bc810302f4036811b108e01644079247184101f61a5809d0322027440780ef247e10e41d29161010d01660268059017a01b408d884703c657341d28007043603d202cc03d0ad61a8403e809100b2071432140598d42001c01e807d012215ac12a8059010210ac21481211a3e026c2178d9c8123001c05e86c124160244a7495910ac20a0412a8429267e1082048c03d0dd501f608186c1009a02f408d88470fbe01b4003807d020a0244080815f051610e42a483a50956054ca6e4091812600f405981490586013405e811b10a21edc42387df0f12001c2b58091001a055c48b8c3b196a0dec04a81b90eae053a048c6c1085604f43f7959101420074246809080fb00f4003856b0d4201f204ac0bd0236211c3ef804d03de15eca6e407d8a460d6202cce030c8500f605d8007020e025403e80b70152013405e811b108e01b402c95cd074a419c060811f0eb600f2060c6c1024d016605d86c1000e041c093875b017a001c083807d012a02ec08f809b016e030402c800c823f18fc4638214818302a402681ef0182292205dc0bb016e02a402680bd0236211c3c4880f00da491c3ab860b247d02ee05b80a9009a02f408d8847101e212403680070cfa07bc6d281150c2e45843d483a503fa02ec08c4115948a127448f4059827a0162060c6bd017a046c05b80c10099041e05b80a9009a02f408d884700da10e41d281532b9a258c52480c1908e15ac24e8150816f001c81c8007009a02f408d8847013a0d2c077923f03c60504069408783de286a02cc0b70141013608a808716d604ac08380bd00da001c2b586a1116a0594215813d2b22028400e809b126a16c404891bd016617ac230912d00b201344ea83cd0d42097c26b8fcd13e50286360817108ea555c75d80a102b2384484686670182047c1984165817a04ac043800d16d6046c423879700dd021e08386c1000e15ac35085230202021c14586430eb617aa043c007020e04ac05e815f010e1b2408d8435082a0034a5988470f2e502c5ac413d84aa093a095c007020a041a08ac10702071b040818006820f041c05e811b108e203c0d281e3104a2dd430b80070a9e01b48b083a5086e04640434107817a01b408d8847101e2dd48b083a5000e02ee21c828b0475021e08d8847061a021a037c959163e54ac5ac4007800e02ec08d88470f1215ac0378ab100c21d5c545409789f60032014c68f130d0096237915b1dce3dd410983a51f6604ac2be40078052009403789f100de2ac4003810700de19f401294f30f5e02f40368789101e2a2c8ed8afd15aa120c8b0406f820e02f403684db004a20944078b7522c213cc1d28431082a392c4f6400780de55a404b8025017a046c424806d020e2a2c2b5867d13e2045400681f1182a1ad40034115901e04541d28f151dce12ac0778f2f156104568b09420804b04540128ab1022a041c0128164822b04f408a810702cb1e245458f3113d104f6ab48107022a1afc05e806d09b64f3c2b3875b0ad609dc09e4115817a) (q (ReplayFast.packedGroup 6 0x30432185bd133a02a406e80b90a9e19fc35d8023016e02f43c140e185ae18fc06e85ed0daa083c06e834705ae18fc2f68ff7060611a48fa810081bb177ca8c40518c2e0b8c028806d03c62b3487580cd8a060e9463b800c818706e409b4007800e32ca060c0071a2902f600380fa80af001c02b407b800e01ea033c00700cd02ae00380aa8177001c0eb4005800e0012015c007005500fe003803e8173001c68c4027800e009a05bc007174102b60038d96814b001c6ab40a1800e4f4204ec00710e5026e0038902812b001c6004091800e2d5a043c0071241020e0038b4a8103001c539407f800e2b4a03ec00715fd01de0038c6080eb001c611406f800e3392036c0071a1901760038cc480ab001c5574053800e2e22027c00717ed011e0038b76808b001c4c04041800e287201ec00713a100de0038956805f001c4d9402989360032012c0071a35005e2e080b2801311bc00640078012001c0828016800f00a4012802f000e2dc43b0804680531a840048659002d009600480170d42196408d88470f1200a40038081000e306a004c0170012156c3268009004a00c400b8009005e03e2004c009002e03140124009806e001c004806d007a272c65e8231009d00f6004811b108e1e2401b802f000e306c8ed80ef01523dd41f04009800e002201cc86f0e4202b201bc037004a083c01c802f00362dac00b8025006253f42ad92e92bb2046c423879700de02840064039805e005c0128037044e00a43508b1116e60844000820f067500de0038b70804b001c012803716e100960128017006e00bc2ad801b297a211c3ef803901ce0d7476483a526b500e60128037002e00bc00d94bd108e1e5c5b58ebd085601bc0064025806e00bc014800700da171c0128b6c806f00bc01480070d4200dc01c803d00da171c3f589c5196e1d6c126403d806e01140208201005200f40f486a1005e17ac7e283330c2101163ad8039006e001c1e8403d807200dc0178029000e2bcc49b8acf0b8e013c2588ad8807300dc01c800715ed00e60548075108e1e240178017005207a417b80ef1eea02a41ef4037806e00a40f480250236211c3c4802102fd00de01c80170ab6006c029811b108e1e243cb80371d920f2c75e80832666534c20a800d126613b201bc037016600f449f823d15a900e600d803d002e156c017864d297a213c40480390796020c0b140398d422b1c31a402f808a00bc003801703b600e2022c04505d6015400b405984ba03dc94940558a4653a4314921f0c7d011600b81db002e003c360869d022500be0328017808a005a00cc3c51db601542d24017805e006400b820f00a7038c012906f0c9900be00c80170236211c3c48053012600a4350802f00b252040f481fb01ca083c08d8847012600dc02e80b280b300bc00b8019041e046c423878900a6024c05286a10cfa016401b80b3158e060435d805d0f5e1d5c0f1936915aa543410e405d8cfa01f43d740598d420392017c019002e083c08d884700a6024c33e8b752586329c545401980a6005c02c802f00ee017400c803116d6046c42887b712b2021c5984077802e0164017802900ee00c409f8053005e01fc60a8983106a2fe203fc0170052014c02c802f00ee00c400c811b10a21edc4238789014a1d5c0f1838d016601fca8680ff1876021e0dc93a480ff005c0148059005e01dc01880190236211c3c4875703c616342a5936923b621140e889ad031226d203bc0190236211c3c48037016601dc03e9481127e211c3c4950d15a901f60528221047a2a9430c8bf480ef006408d88470f12037202ed3b516e900be00b84a30d42061cafd805d071a466418d8beb0abe4b8c017405d88aa005a02cc0190236211c33e805929e61eba02cc053008a024a029c01b002d011600b8021815203b200bc0070042272c0298045014a00a400380590082080408d88470f12017403b800d002e2bdc5b8846f0a0207a417b80e102f605d42178f6c802f011402c8041023621240038c750cfa005a03bc11b1092001c63a867d0a0e005e00b87a880bb0164020811b108e011402e800d000e19f400b824280bb0084213805308de0164020811b108e008402280070d4219f402e8d1315ee07e4681405d82ce01fc29281090bd637ba02cc0a900a7011401080a50052045c029805911061c3c0278eac80b3046c4238789022e001c63a80a500b201740278937290225f202ec007108e1e24567948117e1014e022802100a501664a89585168d014e0528117000e0c84351884918ea19f44e58d1315ee32f430c850d0f51011601080a5000e272c0228cbd022e014a022c021005255a408b80071396011468180a9008201640dc825118b101660038cdd16e202946818d130d52211c3ce87890e72142c47b82610456144435885190a364a8c18b8c1b028a31640f682e316ba03cc1064045800e28ba010c02100b200a402e80770616011408d4077800e008403b800d00ba0164086807d02c255a45f840218042043402e80290236211c3c4800701032bdca408b708043017408d88470f3a1e2401480070042001c026407780b200a400386c30b9604641a4804c808b211c003867d00fa0114124404d9a262bdc60d804d18b1017602c80070eb600e2010c02116e1016602c8117000e029460d85f516e1016600380290cfa) (ReplayFast.packedGroup 6 0xe2c0018339003e004486780228057000c70b85e9005500c60028b70805f000c01780d716e100be0018e0b004e024c01780310092007c25580371d5e268c9a38b7501ce119443140378006012400f84ab16b248243f18801151601244ff80f9236100c60138b4c805f510c001402b80061994af74029a912000a011c00306fa2e1c2488e850046039c889852a804f032c00140258aea4b7a011c1ab02a900862ee8002803b1c9c001401b8262027a00ac5e90005001606b800380060084002400f8e4a0072001c00f00de00f40018005002a006c00780a900da01d401f80f3025d006e02380ad000a00240018015001e030433f8077007a01b403a803f00360e6c6638617028a010c012401b800a01bc054801500da03cc0078003007e01d401e809b00ee006c13080ad018a030433f835506a6008c0128617159a4314a1281ef0a32037a011c005015203acac886ea803702b400780c1000a0024062858300f9003e0238015015a00140608075017a01b4007802500a2006c03e400f802a02f403a80ad020a01b400280a9018201f4013861b00961d5c281878d001e200406080b90fd6409a00dc04b019a194a00cc41505aa03aa001c0052ad2000a00ad5690009003e0078014800700c4001800529d6030430d934500320094ac880a3082a03ac062806f01fa12e200cc0050046000ca758027018202a400d801900d9006e04080f926b1006600280c50a0600a200ac00901d60054075801c8007000c00d8005005e455c015801901da0012017c01b06860012015c0050036578c00d802b0bca431c1f0402b8036371c002401d8012025a00dc005015217ac395400780920b42002c01d000a0d2406a80470036007401580050666014c05680932146000c00387a920e60bc40f180270286152c022401b80360014001802b0402009c009801d069204042a481351b5d00ae0208037008e00bc0f190a3000e00aa020c02f000a000c0728200806f00bc00280030366024a017c04701020014001802f03d201f2017c02f0126001c5668074805f00bc040801b020639d400280131f1a011c00d8103000a000c060801305ee1e344008037004a4e8c92383a50b7a016c2704037800e006c060800500260bdc3c6880100f202e40ed80dd01f2012425a402f8102006c08180050026000c060808300fe00bc02f8024805f006c0608005000601fc009937f0f1a20041ad807a805702b4365879100ad00160158075000a0174049800721461afc3e487e500de4824256806c8057017402380052146001c015878d0f22200403a86bf0d96031428280e70b96006c060807d0ca648940a380250b7a023c05c402b8036030403a8f310101001602e8047003a00141d29228800b00741d280070056001406080490eb6001c04980b6800b006c2518d77000900ae0568509074a00ac05e93b28057078c01384a30b25007602e80ad2146011c062800700561ea43f0801d006e409404a401d800e0314023801d228900ae8518047000e00bc00e802a805f02b40628007006e30543d4801b20e6030417b81ef0081001e00380c10c3601f403a80070182185c01286c10d8a148c08080b9014a011c037805d05c6118c316950c800f00bc0128619000e115403e400780ba006c036801b008e01bc36484ad00ba118c003803d01ee54cc03a4031800601f2017c05d0062006c32c8047043e31b42ad8055012a00bc03580d901d60e9475e859080ab011c3648463000e0074053953300aa07a40204007800e0196243915d035100c6018821f00ca14b202bc757006e0bda027c0f90b3d011605d80a12051010e07580f0803b007402e4037808a03dc027402b818a451200ec04701ee00f2009c75b2ad2004c705802b0036030407c801d0a9100ae0558086803b00740808e0b0006006c0608201004e0dcc299802b00ae3eb401b80d105860df431c85951f7a3f1c0cc8441055a07043a487410fea01cc0638620805712ac0098e0b2ad2000c015801b0182031419980670086012402e40438c3606d42c280830f02024201bc0ef06e60e247d6803710de070c7bd40378272447c244401d803600dc00981670cca55a407790ad00060304572801d005500de332801b0eb621bc85680030402009c356401d8d820094022809d008600da009c0ef0692062c08692c50a8a00740098101035a006c85f91c71aea08fcace8d430c7d00761a4818b035a45e483884530896016c85f808d0c7600741bf843108160532081c0c103de011a07fc0d714d1005e07f801701f6282207fca0b01f22f2a07ec06d0a2601ba006c0eb001902ce1f680b281f7172405940f98b9e02ca07ac3f7016503ce25980b2801b13fc00640f18a020032075c42b0019039e361800c81c71a5483e40e180360c2a06ec0c50a0a0d2406ac1190019031606a95690189035602e850d00790316036850b007902de5b58c1515ae2b3204fc0fd016502162038d3e80a70b8c170805280bf07cc30b93a326fe0e943c6843910020d6c042924704f616f49be400380060b5c107805e80730d1c1078039037d017e31f80eb0c85008e1288317068e42ac07a802500064874008800d068e0b5c1b982612272124404f886f085a1b7435c870b053a017c20b859b01a9000e00180c50049000e1a3800301c202fc16b93010c7e114c28782d7041e))) (q (q (ReplayFast.packedGroup 6 0x24c00e84ab000e1aec30b808b128e44da007c009012634a4003891f18b60b840238a0c801b0024024809301f205741b389ce80170014009800d001e002c07089ca8027003400589cb0016340c004800b197a004c2568cdc802700240058cbd008e001c007868302522f3c0a582e101de04140048695197a119435e80931a26154c3c588930ff23822006c00902d6003400380f7002e002c0028047179e1a541088057033d003e02380170016001c0028061179e4e1c3c3879300ae038a005c00b000e0064009800f00122b547078bf880270024524400f8012005c0828bf90b862d3c661400b808e001c00580f7001e25c400b85c3001e001c0118b8b14ae35bc5e9861b020a2a7a005c007002e003c00981ef00160bdc3c3878f0fca006c0238bb8803715342318189090e12ac028803d1715004e0f78088801f001c00b854d0b8607bc00d8245042207bc34a847f247e004a003c0170062011c588800716e600dc0318b1f1a5e003c161938c800f00ec02980210076015407c801f003a12ac38a92c3004e00240498b750c2e001c53e402780120074014809301f21c545ba8d29009240e4015401f80121c545ba801d03d6013407c804301264d6200cc009003d00460048cdf03a24bba007c5c30a9a0c62005c0f90065002602380a90032002402086690076002c24c4009802214cc01c8009004e003c0b48fb4804f009c0088059001214cc0b48513009600fcb0080af00be076201fc01100b203cc289853302d200240258f1b007e04ec39180bf0249012e008805901e63c6c01f804b0926017402d8de70b5e042a004c0110a6600e424b849f0012012c0b48fb500b203cc2898f4b0166403a008d56901520042033c00d1351006e0d193868017006c0054065846e002a025c1310015011e023800a807f00fc0054029826a002e014800b008a1baa00fc00d1359002e00e801f0096002c31b863e8017012c00f800b019215bc038400b8016019403480f51e81019680080b31e85018e5f7803680bf007405a91e480bb1624088404d8076014a000c0010099000e0ca800280b7000434540598002485a02bc00104cd0156afe800280a7422c0014051a0ea000a025c6b70005011e19b8002808b1354001404389a6000a020c6af000500fe3558002807b1a6c001403b8d32000a01cc00106d100de0008b30806b036c00140258aee0092017c00d134900b60068912805700344a440278032002424b80a9001f34cc007401fa77a000a00cc4cd0005005e4b18003004e248c00b8a4900320024a3c40198006009c4918017149251e43348003002e29247298003002e29242668a51003e298428981690a0600644f489ff01e6401c19b8a1105c2012c07f40278006005c52484cd004e03bc24c86690cde19dc393908b0239009e0008017149228a400f8a6113fe00644f481b90a16048c06194130d7a36940be8009028a010a00cc0011452007c530802b124606e40138017149229444458003099a02a476080f30ad2095400c86128057000c4c580278006005c52480270ed6248a013c001000629c406b8a690c2e369400b8a4913fe1a0c00f8a6114520e6c84d868a802f27fc00b80f7003e29845289533143d005e5288923003e298423184ad000a258c5348017003e298428489ff0d0644dc3d483a520e648a40308757143d007e7058002802f000c30d861713d2262c53840118006035c681801101f22982008c00301ae340c5b58011002e0e94266909b0e4e125c5308bc91a0e11841224017800600445b580d71a06133484d872714c22f246838153290e0844009c81b0b41004600180d71a0632d40248b6b182a298400180d71a061bbc5a78d0701d2342a006c003000230ec0088cb5037200345d98b4d05c2292406b8cbd03de4a1c8414011949200040068b4d250e000c5d9801101c606c465f401180061e543c48fe701ae32f2006ca49000600348d48cb4801b00040018ca5002603cc61d8011066e035c9c885bd001a541c40288070f121fb40798cbd169a07bc91c82f0801b000c06b85110a262d3465e8367198603ac0068097203a37da009c03b0005004600191a9012500060018339000600040138e0b0126007c2558013002200dc65a846300c90046009801700020044017802b1246543450f402b8002009c52440178006004400080271c16024ca21878f0fca00145248003005e007c255802a8027000c000802728860044017801f0956245451d8a1501b201240028a4c8003000c06b80031c16510c0148011005e009c00080132422546401a803d01f6005c66f89c5196e377c67e401380060004a218029002200b401f80352192000c01680292886004400f803902663e3400980851bb900d6001802f1c16009c0d0803503a500e60208fbe806b00bc01380588003000ca218029002200bc013837301f207bc01e8045008e080495a89af068e00e416b92a91f223d041c18ff1006a018c0004047800600bc0f7944301f200f4022802921923efa022c0032886007c024802d008204cc437812d1f5a3e347bd80cf1f3101060598f36807f00a4087402d8006510c1008469005900f6a8c82011f8900ce024815a8027004c0178027006632d201bc013002200bc01385b68057482497e80491235008e17182e11715004600183490056385c04c81cf03ce) (ReplayFast.packedGroup 3 0x4a494487e310021f9c3c8801701f207bcae34009803e007438a94f3000e004c02180088027005c07c80b106ce2bf2007c01f000e1c540098017003203e45a7800e803f002c00d800d000e002c0238d1117a2005c02482e101f2295c0da8d17020a2bea004c0090125006e0048cbe803300246614013801232f2007c00917f1003600689cb008e0024006802f000e03dc286800b001e2f3ca94878f0fca121c2318cdc801f12ac00e8d10801b0034004800b008e0732006c01d0086002438a80070126003403394af0c2e013c016400d8012024c00e84ab0e2a001c024800d001e004c48f80f7004a022a009c0090092)) (q (ReplayFast.packedGroup 2 0x341a001c00300020014005804d1a21000e000800b000e011c022800317a1001e0008015006a0004005800d00a6001c332800900210036000800b009a006a004c01b0a12034c57d861b03e62b3460f4001800a007c38a8009001a000400b400d803e0074032800c8013001c0078049003e0074255800d0012) (ReplayFast.packedGroup 0 0x1009a002c00180010eb6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42256 : (runProg 6 (evenMask 217) (s42256,get4 s42256 0) p42256).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [2] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [57, 60] 1 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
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
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  intro h8 h28 h30 h40 h63 h64 h76 h80 h84 h90 h93 h99 h102 h104 h107 h110 h120 h127 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u35 := (R u99 Z1765 99)
  have u38 := (R u102 Z1924 102)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have good : Claims4 f s42256 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3756,(R Z7744 u28 28),(R u1 Z3 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5088 u84 84) u93 93),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u99 Z1847 99),(R (R Z5557 u93 93) u107 107),(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨Z2743,Z6220,Z2743,Z2743⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4167 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1105,(R Z5200 u90 90),Z1105,Z1105⟩,⟨Z2151,Z5685,Z2151,Z2151⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6386,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z4719 u63 63) u127 127),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1358,(R (R Z5313 u90 90) u93 93),Z1358,Z1358⟩,⟨(R Z2346 u110 110),Z5841,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3373,Z6592,Z3373,Z3373⟩⟩,⟨⟨(R Z677 u30 30),(R Z4977 u93 93),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1643,(R Z5423 u93 93),Z1643,Z1643⟩,⟨Z2584,Z6052,Z2584,Z2584⟩,⟨Z3548,Z7054,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3799,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z961,(R Z5117 u84 84),Z961,Z961⟩,⟨Z1897,(R (R (R Z5583 u63 63) u93 93) u127 127),Z1897,Z1897⟩,⟨(R Z2848 u56 56),(R Z6254 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4259 u90 90) u93 93),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1139 7),(R Z5222 u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2196,(R Z5757 u107 107),Z2196,Z2196⟩,⟨Z3071,Z6428,Z3071,Z3071⟩⟩,⟨⟨Z531,(R Z4919 u84 84),Z531,Z531⟩,⟨Z1385,(R Z5340 u90 90),Z1385,Z1385⟩,⟨(R Z2426 u63 63),Z5918,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3422,Z6700,Z3422,Z3422⟩⟩,⟨⟨(R u7 Z720 7),Z5013,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u99 (R u65 Z1701 65) 99),Z5452,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R Z2637 u35 35),Z6102,(R Z2637 u35 35),(R Z2637 u35 35)⟩,⟨Z3594,(R Z7255 u28 28),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3841,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z992 u28 28),(R Z5151 u84 84),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u40 (R u7 Z1987 7) 40),(R Z5621 u107 107),(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨(R (R u120 (R Z2929 u104 104) 120) u128 128),(R Z6300 u80 80),(R (R u120 (R Z2929 u104 104) 120) u128 128),(R (R u120 (R Z2929 u104 104) 120) u128 128)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4383 u93 93),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1175 71),Z5248,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2268 u12 12),Z5784,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6480,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R Z4937 u90 90),(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨(R Z1469 u30 30),(R (R Z5373 u90 90) u107 107),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),Z5978,(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,⟨Z3469,(R Z6840 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R (R Z783 u8 8) u12 12),Z5040,(R (R Z783 u8 8) u12 12),(R (R Z783 u8 8) u12 12)⟩,⟨(R u102 Z1750 102),(R (R Z5487 u63 63) u127 127),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2669,Z6134,Z2669,Z2669⟩,⟨Z3637,(R Z7527 u28 28),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z141,Z3878,Z141,Z141⟩,⟨Z1076,(R (R (R Z5177 u63 63) u84 84) u127 127),Z1076,Z1076⟩,⟨Z2083,(R (R Z5652 u63 63) u127 127),Z2083,Z2083⟩,⟨(R u121 Z2952 121),(R Z6346 u80 80),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4583,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1239 57),Z5285,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2302,(R Z5812 u107 107),Z2302,Z2302⟩,⟨Z3324,(R Z6536 u28 28),Z3324,Z3324⟩⟩,⟨⟨(R Z646 u93 93),Z4956,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R Z1578 u63 63),(R Z5395 u90 90),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u121 Z2544 121),Z6018,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3512,Z6893,Z3512,Z3512⟩⟩,⟨⟨Z859,(R Z5067 u84 84),Z859,Z859⟩,⟨(R (R u99 (R Z1815 u67 67) 99) u107 107),(R Z5516 u93 93),(R (R u99 (R Z1815 u67 67) 99) u107 107),(R (R u99 (R Z1815 u67 67) 99) u107 107)⟩,⟨Z2700,(R Z6176 u80 80),Z2700,Z2700⟩,⟨Z3710,Z7627,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3762,(R Z7764 u28 28),(R u1 Z7 1)⟩,⟨Z917,(R Z5096 u84 84),Z917,Z917⟩,⟨(R u99 Z1854 99),(R Z5562 u93 93),(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨Z2761,Z6228,Z2761,Z2761⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R (R (R Z4187 u63 63) u84 84) u127 127),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1114,(R Z5206 u90 90),Z1114,Z1114⟩,⟨Z2160,(R (R Z5692 u63 63) u127 127),Z2160,Z2160⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6396,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z4905 u84 84) u90 90),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R Z1364 u28 28),(R Z5319 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u62 Z2360 62),Z5848,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3380,Z6614,Z3380,Z3380⟩⟩,⟨⟨Z695,(R Z4982 u107 107),Z695,Z695⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z5429 u93 93),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨Z2602,(R Z6062 u28 28),Z2602,Z2602⟩,⟨Z3564,(R Z7069 u80 80),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3806,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z968 u67 67) u84 84),(R (R (R Z5126 u63 63) u84 84) u127 127),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R u102 Z1903 102),Z5591,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u120 Z2852 120),Z6262,(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4275 u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1146 7),(R Z5227 u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2213 u35 35),Z5766,(R Z2213 u35 35),(R Z2213 u35 35)⟩,⟨(R (R Z3097 u28 28) u64 64),Z6440,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u76 Z576 76),(R Z4923 u93 93),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1389,(R Z5345 u90 90),Z1389,Z1389⟩,⟨(R Z2449 u107 107),Z5954,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3428,Z6712,Z3428,Z3428⟩⟩,⟨⟨(R u71 Z742 71),Z5017,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1720,Z5466,Z1720,Z1720⟩,⟨Z2646,(R Z6110 u80 80),Z2646,Z2646⟩,⟨Z3610,(R Z7322 u28 28),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3860,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1032,(R (R (R Z5156 u63 63) u84 84) u127 127),Z1032,Z1032⟩,⟨(R u99 (R u71 Z2016 71) 99),Z5627,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u57 Z2940 57),(R (R Z6310 u28 28) u80 80),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4399 u93 93),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1203 u8 8),(R (R Z5257 u63 63) u127 127),(R Z1203 u8 8),(R Z1203 u8 8)⟩,⟨Z2282,(R Z5792 u107 107),Z2282,Z2282⟩,⟨(R u62 Z3191 62),Z6488,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z606,(R Z4942 u90 90),Z606,Z606⟩,⟨(R u126 Z1542 126),(R Z5377 u90 90),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R (R (R Z2506 u80 80) u104 104) u110 110) u128 128),Z5986,(R (R (R (R Z2506 u80 80) u104 104) u110 110) u128 128),(R (R (R (R Z2506 u80 80) u104 104) u110 110) u128 128)⟩,⟨Z3473,Z6861,Z3473,Z3473⟩⟩,⟨⟨(R u1 Z817 1),Z5045,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1754,(R (R Z5493 u63 63) u127 127),Z1754,Z1754⟩,⟨Z2676,Z6148,Z2676,Z2676⟩,⟨Z3663,Z7535,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4059 u90 90),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1082,(R (R (R Z5182 u63 63) u84 84) u127 127),Z1082,Z1082⟩,⟨(R u57 Z2097 57),Z5666,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2956 121),Z6354,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4624,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1250 57),Z5292,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2310,Z5819,Z2310,Z2310⟩,⟨Z3331,(R Z6554 u28 28),Z3331,Z3331⟩⟩,⟨⟨(R Z651 u93 93),Z4960,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5401 u90 90),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u121 Z2551 121),Z6026,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3521,Z6899,Z3521,Z3521⟩⟩,⟨⟨Z875,(R (R (R Z5072 u63 63) u84 84) u127 127),Z875,Z875⟩,⟨(R u40 Z1829 40),(R Z5524 u93 93),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u120 Z2709 120),Z6184,(R u120 Z2709 120),(R u120 Z2709 120)⟩,⟨Z3716,Z7656,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3778,Z7813,(R u1 Z13 1)⟩,⟨Z926,(R (R (R Z5101 u63 63) u84 84) u127 127),Z926,Z926⟩,⟨Z1864,(R Z5568 u93 93),Z1864,Z1864⟩,⟨(R Z2769 u118 118),(R Z6236 u80 80),(R Z2769 u118 118),(R Z2769 u118 118)⟩⟩,⟨⟨Z287,(R Z4200 u93 93),Z287,Z287⟩,⟨(R Z1125 u118 118),Z5210,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2166,Z5700,Z2166,Z2166⟩,⟨(R u57 Z3022 57),Z6404,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4909 u84 84),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1372,(R (R (R Z5326 u63 63) u90 90) u127 127),Z1372,Z1372⟩,⟨Z2401,(R (R Z5856 u63 63) u127 127),Z2401,Z2401⟩,⟨Z3386,Z6660,Z3386,Z3386⟩⟩,⟨⟨(R (R Z704 u80 80) u110 110),Z4986,(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,⟨(R u1 Z1668 1),(R Z5434 u107 107),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2611 u118 118),Z6080,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3570,(R Z7129 u28 28),Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z35,Z3823,Z35,Z35⟩,⟨Z974,(R Z5131 u84 84),Z974,Z974⟩,⟨(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118),Z5610,(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118)⟩,⟨(R u120 Z2858 120),Z6280,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4309 u63 63) u90 90) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1161 71),(R (R (R Z5234 u63 63) u93 93) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2245,Z5770,Z2245,Z2245⟩,⟨(R Z3119 u128 128),Z6452,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u76 Z586 76),(R Z4928 u107 107),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1393,(R (R (R Z5351 u63 63) u90 90) u127 127),Z1393,Z1393⟩,⟨(R (R Z2453 u107 107) u127 127),Z5962,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3445,Z6732,Z3445,Z3445⟩⟩,⟨⟨(R u71 Z749 71),(R Z5024 u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1737 u38 38),Z5471,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u99 Z2651 99),Z6118,(R u99 Z2651 99),(R u99 Z2651 99)⟩,⟨Z3615,(R (R Z7444 u28 28) u80 80),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3864,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1047,(R (R (R (R Z5164 u63 63) u84 84) u107 107) u127 127),Z1047,Z1047⟩,⟨(R u99 (R u71 Z2022 71) 99),Z5634,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u57 Z2944 57),(R Z6318 u80 80),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4419 u63 63) u93 93) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u120 Z1212 120),Z5273,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u76 Z2286 76),(R Z5798 u107 107),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R (R u126 (R (R Z3210 u110 110) u118 118) 126) u128 128),Z6500,(R (R u126 (R (R Z3210 u110 110) u118 118) 126) u128 128),(R (R u126 (R (R Z3210 u110 110) u118 118) 126) u128 128)⟩⟩,⟨⟨Z620,(R Z4946 u90 90),Z620,Z620⟩,⟨Z1554,(R (R Z5383 u90 90) u107 107),Z1554,Z1554⟩,⟨(R u57 Z2515 57),Z5994,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3491,Z6885,Z3491,Z3491⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5056 u63 63) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1758,(R (R Z5502 u63 63) u127 127),Z1758,Z1758⟩,⟨Z2686,Z6160,Z2686,Z2686⟩,⟨Z3690,(R Z7578 u28 28),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z4107,(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨Z1095,(R (R (R Z5189 u63 63) u84 84) u127 127),Z1095,Z1095⟩,⟨(R u121 Z2117 121),(R Z5672 u107 107),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2960 121),(R Z6362 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z446,(R (R Z4648 u63 63) u127 127),Z446,Z446⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5297 u63 63) u127 127),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2320,Z5826,Z2320,Z2320⟩,⟨Z3341,(R Z6562 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z656,(R (R Z4965 u63 63) u127 127),Z656,Z656⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R (R Z5407 u63 63) u90 90) u127 127),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2567,Z6034,Z2567,Z2567⟩,⟨Z3527,Z6923,Z3527,Z3527⟩⟩,⟨⟨Z881,(R (R Z5076 u84 84) u90 90),Z881,Z881⟩,⟨Z1833,(R Z5545 u93 93),Z1833,Z1833⟩,⟨Z2725,(R Z6194 u28 28),Z2725,Z2725⟩,⟨Z3726,(R Z7689 u28 28),Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3784,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z941,(R (R Z5109 u84 84) u93 93),Z941,Z941⟩,⟨Z1888,(R Z5575 u93 93),Z1888,Z1888⟩,⟨(R u62 Z2781 62),Z6244,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u102 Z291 102),Z4247,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1129,Z5216,Z1129,Z1129⟩,⟨(R Z2185 u110 110),(R Z5753 u107 107),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u121 Z3046 121),(R Z6410 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z519,(R Z4914 u84 84),Z519,Z519⟩,⟨Z1377,(R (R Z5332 u90 90) u93 93),Z1377,Z1377⟩,⟨Z2406,(R (R Z5868 u63 63) u127 127),Z2406,Z2406⟩,⟨Z3413,Z6690,Z3413,Z3413⟩⟩,⟨⟨(R u7 Z713 7),(R Z4993 u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1694 65),Z5444,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2626,Z6094,Z2626,Z2626⟩,⟨Z3579,(R Z7205 u28 28),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3833,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z982,(R (R (R Z5137 u63 63) u84 84) u127 127),Z982,Z982⟩,⟨(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118),Z5615,(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118)⟩,⟨(R u120 Z2911 120),Z6292,(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R u71 Z325 71),Z4347,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1169 71),Z5241,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2253,Z5775,Z2253,Z2253⟩,⟨Z3124,Z6462,Z3124,Z3124⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),Z4932,(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨(R u76 Z1439 76),(R Z5356 u90 90),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u40 Z2463 40),(R Z5970 u80 80),(R u40 Z2463 40),(R u40 Z2463 40)⟩,⟨Z3452,(R Z6808 u28 28),Z3452,Z3452⟩⟩,⟨⟨Z774,Z5030,Z774,Z774⟩,⟨(R u102 Z1743 102),(R (R (R Z5480 u63 63) u107 107) u127 127),(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R u99 Z2659 99),Z6126,(R u99 Z2659 99),(R u99 Z2659 99)⟩,⟨Z3620,(R Z7491 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3874,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1072,(R (R (R Z5171 u63 63) u84 84) u127 127),Z1072,Z1072⟩,⟨(R (R u40 (R (R Z2053 u8 8) u38 38) 40) u56 56),(R (R Z5642 u63 63) u127 127),(R (R u40 (R (R Z2053 u8 8) u38 38) 40) u56 56),(R (R u40 (R (R Z2053 u8 8) u38 38) 40) u56 56)⟩,⟨(R u57 Z2948 57),(R Z6338 u80 80),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4467 u63 63) u127 127),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u120 Z1224 120),(R Z5279 u107 107),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2295,(R Z5803 u107 107),Z2295,Z2295⟩,⟨Z3320,Z6524,Z3320,Z3320⟩⟩,⟨⟨Z626,(R (R (R Z4951 u63 63) u90 90) u127 127),Z626,Z626⟩,⟨Z1559,(R (R (R (R Z5389 u63 63) u90 90) u107 107) u127 127),Z1559,Z1559⟩,⟨(R u121 Z2535 121),Z6006,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3503,Z6889,Z3503,Z3503⟩⟩,⟨⟨(R u65 Z851 65),(R Z5060 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u99 Z1797 99),(R Z5511 u93 93),(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨Z2694,Z6168,Z2694,Z2694⟩,⟨Z3696,(R Z7593 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4123 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1101 u30 30),(R Z5195 u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z2131 u107 107),(R (R (R Z5679 u63 63) u107 107) u127 127),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u121 Z2964 121),Z6368,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z460,(R (R Z4691 u63 63) u127 127),Z460,Z460⟩,⟨Z1341,Z5303,Z1341,Z1341⟩,⟨Z2339,(R (R Z5834 u63 63) u127 127),Z2339,Z2339⟩,⟨Z3355,Z6572,Z3355,Z3355⟩⟩,⟨⟨Z665,(R Z4971 u93 93),Z665,Z665⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5418 u93 93),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2576,(R Z6042 u80 80),Z2576,Z2576⟩,⟨Z3534,(R Z6937 u80 80),Z3534,Z3534⟩⟩,⟨⟨Z887,(R (R Z5081 u84 84) u90 90),Z887,Z887⟩,⟨(R u40 Z1837 40),(R (R (R Z5550 u63 63) u93 93) u127 127),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨Z2735,Z6202,Z2735,Z2735⟩,⟨Z3739,(R Z7737 u28 28),Z3739,Z3739⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3758,(R Z7746 u28 28),(R u1 Z4 1)⟩,⟨(R Z913 u84 84),(R Z5090 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u99 Z1848 99),(R (R (R (R Z5558 u63 63) u93 93) u107 107) u127 127),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2744,Z6222,Z2744,Z2744⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4172 u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1108,(R Z5201 u90 90),Z1108,Z1108⟩,⟨Z2154,(R (R Z5686 u63 63) u127 127),Z2154,Z2154⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6390,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z473,(R (R Z4729 u63 63) u127 127),Z473,Z473⟩,⟨Z1359,(R Z5314 u90 90),Z1359,Z1359⟩,⟨(R u62 Z2351 62),(R (R Z5842 u63 63) u127 127),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3375,Z6596,Z3375,Z3375⟩⟩,⟨⟨(R Z678 u30 30),(R (R (R Z4978 u63 63) u93 93) u127 127),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R Z1654 u128 128),(R Z5424 u93 93),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2585,Z6054,Z2585,Z2585⟩,⟨Z3550,Z7055,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3801,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z964 u67 67) u84 84),(R Z5121 u84 84),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R u102 Z1899 102),(R (R (R Z5586 u63 63) u93 93) u127 127),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R (R Z2849 u56 56) u63 63),(R Z6256 u28 28),(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4261 u90 90),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1141 7),(R Z5223 u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2202,(R Z5759 u107 107),Z2202,Z2202⟩,⟨(R Z3092 u64 64),Z6434,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R (R Z545 u67 67) u107 107),(R (R (R Z4920 u63 63) u84 84) u127 127),(R (R Z545 u67 67) u107 107),(R (R Z545 u67 67) u107 107)⟩,⟨Z1386,(R Z5342 u90 90),Z1386,Z1386⟩,⟨Z2429,Z5930,Z2429,Z2429⟩,⟨Z3424,Z6702,Z3424,Z3424⟩⟩,⟨⟨(R u7 Z722 7),Z5014,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1703 65),(R (R Z5453 u63 63) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u99 Z2642 99),Z6104,(R u99 Z2642 99),(R u99 Z2642 99)⟩,⟨Z3595,(R Z7293 u80 80),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3854,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z996 u28 28),(R Z5152 u84 84),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u7 Z1992 7),(R (R (R Z5624 u63 63) u107 107) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),(R Z6302 u80 80),(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R Z4385 u93 93) u107 107),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1182,Z5251,Z1182,Z1182⟩,⟨Z2279,(R (R Z5785 u63 63) u127 127),Z2279,Z2279⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6482,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R (R Z4938 u90 90) u93 93),(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨(R Z1470 u30 30),(R Z5374 u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R (R Z2503 u80 80) u110 110) u128 128),Z5980,(R (R (R Z2503 u80 80) u110 110) u128 128),(R (R (R Z2503 u80 80) u110 110) u128 128)⟩,⟨Z3470,(R Z6844 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R (R Z784 u8 8) u12 12),(R (R Z5041 u63 63) u127 127),(R (R Z784 u8 8) u12 12),(R (R Z784 u8 8) u12 12)⟩,⟨(R u102 Z1751 102),Z5488,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2670,Z6136,Z2670,Z2670⟩,⟨Z3641,(R Z7528 u28 28),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),Z3879,(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨Z1077,(R Z5178 u84 84),Z1077,Z1077⟩,⟨(R u57 Z2086 57),(R Z5663 u107 107),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2953 121),(R Z6348 u80 80),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4587 u63 63) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1242 57),Z5288,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2304,(R (R (R Z5813 u63 63) u107 107) u127 127),Z2304,Z2304⟩,⟨Z3325,(R Z6538 u28 28),Z3325,Z3325⟩⟩,⟨⟨Z647,(R Z4957 u107 107),Z647,Z647⟩,⟨(R Z1579 u63 63),(R (R (R Z5396 u63 63) u90 90) u127 127),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u121 Z2547 121),Z6020,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3515,Z6895,Z3515,Z3515⟩⟩,⟨⟨Z864,(R Z5068 u84 84),Z864,Z864⟩,⟨(R (R u99 (R Z1816 u67 67) 99) u107 107),(R Z5517 u93 93),(R (R u99 (R Z1816 u67 67) 99) u107 107),(R (R u99 (R Z1816 u67 67) 99) u107 107)⟩,⟨(R u120 Z2703 120),Z6178,(R u120 Z2703 120),(R u120 Z2703 120)⟩,⟨Z3712,Z7628,Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3763,(R Z7766 u28 28),(R u1 Z9 1)⟩,⟨Z919,(R Z5097 u84 84),Z919,Z919⟩,⟨Z1858,(R (R (R Z5565 u63 63) u93 93) u127 127),Z1858,Z1858⟩,⟨Z2764,Z6230,Z2764,Z2764⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R (R (R Z4188 u63 63) u84 84) u127 127),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1116,(R (R (R Z5207 u63 63) u90 90) u127 127),Z1116,Z1116⟩,⟨Z2161,Z5693,Z2161,Z2161⟩,⟨Z3018,Z6398,Z3018,Z3018⟩⟩,⟨⟨Z484,(R Z4906 u84 84),Z484,Z484⟩,⟨(R Z1365 u28 28),(R Z5320 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u62 Z2364 62),(R (R Z5849 u63 63) u127 127),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3382,Z6620,Z3382,Z3382⟩⟩,⟨⟨(R (R Z701 u80 80) u110 110),Z4983,(R (R Z701 u80 80) u110 110),(R (R Z701 u80 80) u110 110)⟩,⟨(R (R Z1658 u80 80) u128 128),(R (R (R Z5430 u63 63) u93 93) u127 127),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R Z2607 u118 118),(R Z6064 u28 28),(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3566,(R Z7073 u80 80),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3809,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z969 u67 67),(R Z5128 u84 84),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u102 Z1905 102),Z5592,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u120 Z2854 120),Z6264,(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4279 u90 90) u107 107),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1148 7),(R Z5229 u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2242,(R (R Z5767 u63 63) u127 127),Z2242,Z2242⟩,⟨Z3106,Z6444,Z3106,Z3106⟩⟩,⟨⟨(R u76 Z580 76),Z4924,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1390,(R Z5346 u90 90),Z1390,Z1390⟩,⟨(R (R Z2450 u107 107) u127 127),Z5956,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3430,Z6713,Z3430,Z3430⟩⟩,⟨⟨(R u71 Z745 71),Z5019,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1726,Z5467,Z1726,Z1726⟩,⟨(R u99 Z2647 99),(R Z6112 u80 80),(R u99 Z2647 99),(R u99 Z2647 99)⟩,⟨Z3611,(R Z7359 u28 28),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3861,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1038,(R (R Z5158 u84 84) u107 107),Z1038,Z1038⟩,⟨(R u71 Z2018 71),(R (R Z5631 u63 63) u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2941 57),(R (R Z6312 u28 28) u80 80),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R Z4405 u93 93),(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨(R (R Z1205 u8 8) u56 56),Z5269,(R (R Z1205 u8 8) u56 56),(R (R Z1205 u8 8) u56 56)⟩,⟨(R u76 Z2283 76),(R Z5794 u107 107),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z6490,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨Z609,(R (R Z4943 u90 90) u107 107),Z609,Z609⟩,⟨(R u126 Z1546 126),(R Z5380 u90 90),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2507,Z5988,Z2507,Z2507⟩,⟨Z3475,Z6878,Z3475,Z3475⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5046 u63 63) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u102 Z1755 102),Z5494,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2680,Z6154,Z2680,Z2680⟩,⟨Z3665,Z7561,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u12 12),Z4061,(R (R Z166 u8 8) u12 12),(R (R Z166 u8 8) u12 12)⟩,⟨Z1088,(R Z5185 u84 84),Z1088,Z1088⟩,⟨(R u57 Z2099 57),Z5667,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2957 121),Z6356,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4636,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1276 121),Z5293,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2313,Z5821,Z2313,Z2313⟩,⟨Z3333,(R Z6556 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z652,Z4961,Z652,Z652⟩,⟨(R (R Z1602 u93 93) u127 127),(R (R (R Z5402 u63 63) u90 90) u127 127),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2560,Z6028,Z2560,Z2560⟩,⟨Z3522,Z6900,Z3522,Z3522⟩⟩,⟨⟨Z877,(R (R Z5073 u84 84) u90 90),Z877,Z877⟩,⟨(R u40 Z1830 40),(R Z5525 u93 93),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R Z2716 u84 84),Z6186,(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3718,Z7676,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3780,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z935,(R (R Z5105 u84 84) u93 93),Z935,Z935⟩,⟨(R Z1870 u104 104),(R Z5570 u93 93),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R Z2770 u118 118),Z6238,(R Z2770 u118 118),(R Z2770 u118 118)⟩⟩,⟨⟨(R u102 Z288 102),Z4221,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R Z1126 u118 118),Z5212,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2171,(R (R Z5701 u63 63) u127 127),Z2171,Z2171⟩,⟨(R u57 Z3032 57),Z6406,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4911 u84 84),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1373,(R (R Z5327 u90 90) u93 93),Z1373,Z1373⟩,⟨Z2402,(R (R Z5859 u63 63) u127 127),Z2402,Z2402⟩,⟨Z3388,Z6664,Z3388,Z3388⟩⟩,⟨⟨Z705,Z4987,Z705,Z705⟩,⟨(R u1 Z1669 1),Z5437,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R Z2612 u118 118),Z6086,(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3572,(R Z7133 u28 28),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3824,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z976,(R Z5132 u84 84),Z976,Z976⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),Z5611,(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,⟨Z2863,Z6284,Z2863,Z2863⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4311 u63 63) u90 90) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1163 71),Z5237,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2247,Z5772,Z2247,Z2247⟩,⟨(R Z3120 u128 128),(R Z6454 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u76 Z587 76),Z4929,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u76 Z1426 76),(R Z5353 u90 90),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2454,Z5964,Z2454,Z2454⟩,⟨Z3446,(R Z6733 u80 80),Z3446,Z3446⟩⟩,⟨⟨(R u71 Z751 71),(R Z5027 u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1738 u38 38),(R (R Z5472 u63 63) u127 127),(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨(R u99 Z2655 99),Z6120,(R u99 Z2655 99),(R u99 Z2655 99)⟩,⟨Z3616,(R (R Z7449 u28 28) u80 80),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3866,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1049,(R Z5165 u84 84),Z1049,Z1049⟩,⟨(R u71 Z2023 71),Z5636,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2945 57),(R Z6328 u80 80),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u1 Z396 1),Z4431,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u120 Z1217 120),Z5275,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u76 Z2287 76),(R Z5800 u107 107),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3317,Z6512,Z3317,Z3317⟩⟩,⟨⟨Z621,(R Z4947 u90 90),Z621,Z621⟩,⟨Z1555,(R (R Z5384 u90 90) u107 107),Z1555,Z1555⟩,⟨(R u57 Z2518 57),Z5996,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3498,(R Z6886 u80 80),Z3498,Z3498⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5057 u84 84) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1762,(R (R Z5505 u63 63) u127 127),Z1762,Z1762⟩,⟨(R Z2689 u56 56),Z6162,(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3691,(R Z7588 u28 28),Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z194,Z4113,Z194,Z194⟩,⟨(R Z1097 u30 30),(R (R (R Z5192 u63 63) u84 84) u127 127),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u121 Z2119 121),(R Z5673 u107 107),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2961 121),(R Z6363 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z447,(R (R Z4671 u63 63) u127 127),Z447,Z447⟩,⟨(R (R Z1311 u28 28) u30 30),Z5298,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2332,(R (R Z5827 u63 63) u127 127),Z2332,Z2332⟩,⟨Z3351,(R Z6564 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z657,(R Z4966 u93 93),Z657,Z657⟩,⟨Z1606,(R (R (R Z5411 u63 63) u90 90) u127 127),Z1606,Z1606⟩,⟨Z2570,Z6036,Z2570,Z2570⟩,⟨Z3528,Z6929,Z3528,Z3528⟩⟩,⟨⟨Z882,(R (R Z5078 u84 84) u90 90),Z882,Z882⟩,⟨Z1834,(R Z5546 u93 93),Z1834,Z1834⟩,⟨Z2729,(R Z6196 u28 28),Z2729,Z2729⟩,⟨Z3733,(R Z7693 u28 28),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3786,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z942,(R (R Z5111 u84 84) u93 93),Z942,Z942⟩,⟨(R Z1893 u38 38),(R (R (R Z5576 u63 63) u93 93) u127 127),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u62 Z2790 62),Z6246,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u102 Z292 102),(R (R Z4249 u63 63) u127 127),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u7 Z1132 7),Z5217,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2186,(R Z5754 u107 107),Z2186,Z2186⟩,⟨(R u121 Z3048 121),(R Z6411 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u76 Z520 76),(R Z4915 u84 84),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1379,(R (R Z5333 u90 90) u93 93),Z1379,Z1379⟩,⟨Z2408,(R (R Z5871 u63 63) u127 127),Z2408,Z2408⟩,⟨Z3415,Z6692,Z3415,Z3415⟩⟩,⟨⟨(R u7 Z714 7),Z4995,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1695 65),(R Z5445 u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2631,Z6096,Z2631,Z2631⟩,⟨Z3589,(R Z7217 u28 28),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3835,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z983,(R (R Z5148 u84 84) u107 107),Z983,Z983⟩,⟨Z1977,(R (R Z5616 u63 63) u127 127),Z1977,Z1977⟩,⟨(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),(R Z6294 u80 80),(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4367 u63 63) u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1171 71),Z5242,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2254,Z5777,Z2254,Z2254⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6464,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),Z4933,(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5358 u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2467,(R Z5972 u80 80),Z2467,Z2467⟩,⟨Z3454,Z6818,Z3454,Z3454⟩⟩,⟨⟨(R (R Z779 u8 8) u12 12),(R (R Z5035 u63 63) u127 127),(R (R Z779 u8 8) u12 12),(R (R Z779 u8 8) u12 12)⟩,⟨(R u102 Z1744 102),Z5481,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2661,Z6128,Z2661,Z2661⟩,⟨Z3632,(R Z7512 u28 28),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3875,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1073 u93 93),(R Z5172 u84 84),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R (R u40 (R (R Z2054 u8 8) u38 38) 40) u56 56),Z5643,(R (R u40 (R (R Z2054 u8 8) u38 38) 40) u56 56),(R (R u40 (R (R Z2054 u8 8) u38 38) 40) u56 56)⟩,⟨(R u121 Z2949 121),(R Z6340 u80 80),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4509 u63 63) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u120 Z1228 120),(R Z5280 u107 107),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2297,(R Z5805 u107 107),Z2297,Z2297⟩,⟨Z3321,Z6528,Z3321,Z3321⟩⟩,⟨⟨Z629,(R Z4952 u93 93),Z629,Z629⟩,⟨Z1564,(R Z5390 u90 90),Z1564,Z1564⟩,⟨(R u121 Z2538 121),Z6008,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3505,Z6890,Z3505,Z3505⟩⟩,⟨⟨(R u65 Z853 65),(R Z5063 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u99 Z1803 99),(R Z5513 u93 93),(R u99 Z1803 99),(R u99 Z1803 99)⟩,⟨Z2695,Z6170,Z2695,Z2695⟩,⟨Z3703,(R Z7594 u28 28),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4127 u84 84) u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1102 u30 30),(R Z5196 u90 90),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2136,Z5680,Z2136,Z2136⟩,⟨Z2965,Z6370,Z2965,Z2965⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4707 u63 63) u127 127),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1352,(R (R Z5306 u63 63) u127 127),Z1352,Z1352⟩,⟨(R Z2342 u110 110),(R (R Z5837 u63 63) u127 127),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3357,Z6580,Z3357,Z3357⟩⟩,⟨⟨Z670,(R Z4972 u93 93),Z670,Z670⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5419 u93 93),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2579,(R Z6044 u80 80),Z2579,Z2579⟩,⟨Z3545,(R Z6949 u28 28),Z3545,Z3545⟩⟩,⟨⟨Z897,(R (R Z5083 u84 84) u90 90),Z897,Z897⟩,⟨Z1838,(R (R Z5551 u93 93) u107 107),Z1838,Z1838⟩,⟨Z2738,Z6210,Z2738,Z2738⟩,⟨Z3741,(R Z7738 u28 28),Z3741,Z3741⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3759,(R Z7758 u28 28),(R u1 Z5 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5092 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u99 Z1852 99),(R Z5559 u93 93),(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨Z2745,Z6224,Z2745,Z2745⟩⟩,⟨⟨Z247,(R Z4176 u84 84),Z247,Z247⟩,⟨Z1110,(R Z5202 u90 90),Z1110,Z1110⟩,⟨Z2157,Z5688,Z2157,Z2157⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6392,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u76 Z477 76),(R (R Z4731 u63 63) u127 127),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1360,(R Z5317 u90 90),Z1360,Z1360⟩,⟨(R u62 Z2354 62),Z5845,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3376,Z6600,Z3376,Z3376⟩⟩,⟨⟨Z683,Z4979,Z683,Z683⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5425 u93 93),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨Z2586,Z6056,Z2586,Z2586⟩,⟨Z3551,Z7059,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3803,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z966 u67 67) u84 84),(R Z5122 u84 84),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u102 Z1900 102),Z5588,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R (R Z2850 u56 56) u63 63),Z6258,(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4263 u90 90),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u7 Z1143 7),(R Z5225 u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2208,(R (R (R Z5760 u63 63) u107 107) u127 127),Z2208,Z2208⟩,⟨(R (R Z3093 u28 28) u64 64),Z6436,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u76 Z574 76),(R Z4921 u90 90),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1387,(R (R Z5343 u90 90) u107 107),Z1387,Z1387⟩,⟨Z2431,Z5942,Z2431,Z2431⟩,⟨Z3425,Z6704,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z723 7),Z5015,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1712,(R Z5464 u107 107),Z1712,Z1712⟩,⟨Z2643,Z6106,Z2643,Z2643⟩,⟨Z3596,(R Z7294 u80 80),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3858,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1023,(R Z5153 u84 84),Z1023,Z1023⟩,⟨(R u7 Z1993 7),Z5625,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2938 57),(R Z6304 u80 80),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4387 u93 93) u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1187,Z5253,Z1187,Z1187⟩,⟨Z2280,(R (R Z5788 u63 63) u127 127),Z2280,Z2280⟩,⟨(R u62 Z3181 62),Z6484,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z599,(R Z4939 u90 90),Z599,Z599⟩,⟨(R Z1472 u30 30),(R Z5375 u90 90),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R (R (R Z2504 u80 80) u104 104) u110 110) u128 128),Z5982,(R (R (R (R Z2504 u80 80) u104 104) u110 110) u128 128),(R (R (R (R Z2504 u80 80) u104 104) u110 110) u128 128)⟩,⟨Z3471,(R Z6846 u28 28),Z3471,Z3471⟩⟩,⟨⟨Z811,Z5042,Z811,Z811⟩,⟨Z1752,Z5489,Z1752,Z1752⟩,⟨Z2674,Z6138,Z2674,Z2674⟩,⟨Z3656,(R Z7529 u28 28),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z3881,(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨Z1079,(R Z5179 u84 84),Z1079,Z1079⟩,⟨(R u57 Z2089 57),Z5664,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2954 121),Z6350,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4599 u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1245 57),Z5290,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2306,(R (R (R Z5816 u63 63) u107 107) u127 127),Z2306,Z2306⟩,⟨Z3326,(R Z6546 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R Z649 u93 93),Z4958,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1585,(R Z5397 u90 90),Z1585,Z1585⟩,⟨(R u121 Z2548 121),Z6022,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3517,Z6897,Z3517,Z3517⟩⟩,⟨⟨Z866,(R Z5069 u84 84),Z866,Z866⟩,⟨(R (R u99 (R Z1817 u67 67) 99) u107 107),(R (R (R Z5520 u63 63) u93 93) u127 127),(R (R u99 (R Z1817 u67 67) 99) u107 107),(R (R u99 (R Z1817 u67 67) 99) u107 107)⟩,⟨(R u120 Z2704 120),Z6180,(R u120 Z2704 120),(R u120 Z2704 120)⟩,⟨Z3713,(R Z7643 u28 28),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3775,Z7791,(R u1 Z11 1)⟩,⟨Z922,(R Z5098 u84 84),Z922,Z922⟩,⟨Z1859,(R Z5566 u93 93),Z1859,Z1859⟩,⟨(R Z2766 u118 118),Z6232,(R Z2766 u118 118),(R Z2766 u118 118)⟩⟩,⟨⟨(R (R Z273 u8 8) u38 38),(R Z4191 u90 90),(R (R Z273 u8 8) u38 38),(R (R Z273 u8 8) u38 38)⟩,⟨Z1119,(R Z5208 u93 93),Z1119,Z1119⟩,⟨Z2162,Z5696,Z2162,Z2162⟩,⟨(R u57 Z3020 57),Z6400,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4907 u84 84) u93 93),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1369,(R Z5321 u90 90),Z1369,Z1369⟩,⟨(R u62 Z2367 62),(R (R Z5852 u63 63) u127 127),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3384,Z6622,Z3384,Z3384⟩⟩,⟨⟨(R (R Z702 u80 80) u110 110),Z4984,(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,⟨Z1659,Z5431,Z1659,Z1659⟩,⟨(R Z2608 u118 118),Z6068,(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3568,(R Z7085 u28 28),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3818,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z971,(R (R Z5129 u84 84) u107 107),Z971,Z971⟩,⟨Z1923,(R (R Z5597 u63 63) u127 127),Z1923,Z1923⟩,⟨(R u120 Z2855 120),Z6272,(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R (R u7 Z317 7) u8 8),(R Z4291 u90 90),(R (R u7 Z317 7) u8 8),(R (R u7 Z317 7) u8 8)⟩,⟨(R u7 Z1149 7),(R Z5231 u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2243,Z5768,Z2243,Z2243⟩,⟨Z3117,Z6446,Z3117,Z3117⟩⟩,⟨⟨(R u76 Z581 76),Z4925,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1391,(R Z5347 u90 90),Z1391,Z1391⟩,⟨(R Z2451 u127 127),Z5958,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3441,Z6715,Z3441,Z3441⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5020 u63 63) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1734 u38 38),Z5468,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2648,Z6114,Z2648,Z2648⟩,⟨Z3613,(R (R Z7401 u28 28) u80 80),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3862,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1044,(R (R Z5159 u84 84) u107 107),Z1044,Z1044⟩,⟨(R u71 Z2019 71),Z5632,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2942 57),(R Z6314 u80 80),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z387,(R Z4408 u93 93),Z387,Z387⟩,⟨(R (R Z1206 u8 8) u56 56),Z5270,(R (R Z1206 u8 8) u56 56),(R (R Z1206 u8 8) u56 56)⟩,⟨(R u76 Z2284 76),(R (R (R Z5795 u63 63) u107 107) u127 127),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R u126 Z3199 126),Z6492,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z615,(R Z4944 u90 90),Z615,Z615⟩,⟨(R (R Z1547 u90 90) u93 93),(R (R (R Z5381 u63 63) u90 90) u127 127),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨(R u57 Z2509 57),(R Z5990 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3488,Z6879,Z3488,Z3488⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z5050 u63 63) u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u102 Z1756 102),Z5495,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2681,Z6156,Z2681,Z2681⟩,⟨Z3670,Z7562,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4083,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1089,(R (R (R Z5186 u63 63) u84 84) u127 127),Z1089,Z1089⟩,⟨Z2105,Z5670,Z2105,Z2105⟩,⟨(R u121 Z2958 121),Z6358,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z436,(R (R Z4645 u63 63) u127 127),Z436,Z436⟩,⟨(R u121 Z1277 121),Z5294,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2316,(R (R Z5822 u63 63) u127 127),Z2316,Z2316⟩,⟨Z3337,(R Z6558 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z653,Z4962,Z653,Z653⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5403 u90 90),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2564,Z6030,Z2564,Z2564⟩,⟨Z3524,Z6918,Z3524,Z3524⟩⟩,⟨⟨Z878,(R (R (R Z5074 u84 84) u90 90) u93 93),Z878,Z878⟩,⟨(R u40 Z1831 40),(R (R (R Z5531 u63 63) u93 93) u127 127),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨Z2719,Z6188,Z2719,Z2719⟩,⟨Z3719,Z7686,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3782,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z938,(R (R (R Z5106 u84 84) u93 93) u107 107),Z938,Z938⟩,⟨Z1871,(R (R (R Z5571 u63 63) u93 93) u127 127),Z1871,Z1871⟩,⟨Z2771,Z6240,Z2771,Z2771⟩⟩,⟨⟨(R u102 Z289 102),Z4224,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R Z1127 u118 118),(R Z5213 u107 107),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2177,(R (R Z5704 u63 63) u127 127),Z2177,Z2177⟩,⟨(R u57 Z3033 57),Z6408,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z517 u12 12),(R (R Z4912 u84 84) u107 107),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1375,(R (R Z5330 u90 90) u93 93),Z1375,Z1375⟩,⟨Z2403,(R (R Z5862 u63 63) u127 127),Z2403,Z2403⟩,⟨Z3390,Z6668,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4990 u63 63) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u99 (R u65 Z1689 65) 99),Z5438,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨Z2613,Z6090,Z2613,Z2613⟩,⟨Z3574,(R Z7135 u28 28),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3825,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z977,(R Z5133 u84 84),Z977,Z977⟩,⟨(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118),Z5612,(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118)⟩,⟨Z2864,Z6286,Z2864,Z2864⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4312 u63 63) u90 90) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1165 71),(R Z5238 u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2248,(R (R Z5773 u63 63) u127 127),Z2248,Z2248⟩,⟨Z3121,(R Z6456 u28 28),Z3121,Z3121⟩⟩,⟨⟨(R u76 Z588 76),Z4930,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1427,(R (R Z5354 u90 90) u107 107),Z1427,Z1427⟩,⟨(R u40 Z2459 40),Z5966,(R u40 Z2459 40),(R u40 Z2459 40)⟩,⟨Z3447,(R Z6764 u80 80),Z3447,Z3447⟩⟩,⟨⟨(R Z754 u80 80),(R (R (R Z5028 u63 63) u107 107) u127 127),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u102 Z1739 102),(R Z5474 u107 107),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R u99 Z2656 99),Z6122,(R u99 Z2656 99),(R u99 Z2656 99)⟩,⟨Z3618,(R Z7457 u80 80),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3868,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1056,(R Z5166 u84 84),Z1056,Z1056⟩,⟨(R u40 Z2035 40),(R (R Z5637 u63 63) u127 127),(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R u57 Z2946 57),(R Z6334 u80 80),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4452,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1222,(R (R Z5276 u63 63) u127 127),Z1222,Z1222⟩,⟨(R u76 Z2288 76),(R (R (R Z5801 u63 63) u107 107) u127 127),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3318,Z6518,Z3318,Z3318⟩⟩,⟨⟨Z623,(R Z4948 u90 90),Z623,Z623⟩,⟨Z1556,(R (R Z5385 u90 90) u107 107),Z1556,Z1556⟩,⟨(R u57 Z2524 57),Z5998,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3500,Z6887,Z3500,Z3500⟩⟩,⟨⟨(R u65 Z847 65),(R Z5058 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u99 Z1792 99),(R (R Z5508 u63 63) u127 127),(R u99 Z1792 99),(R u99 Z1792 99)⟩,⟨(R Z2691 u56 56),Z6164,(R Z2691 u56 56),(R Z2691 u56 56)⟩,⟨Z3692,(R Z7589 u28 28),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4115,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1098 u30 30),(R Z5193 u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u121 Z2126 121),(R Z5674 u107 107),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2962 121),(R Z6364 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z450,Z4687,Z450,Z450⟩,⟨(R Z1312 u28 28),Z5301,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2334,(R (R Z5831 u63 63) u127 127),Z2334,Z2334⟩,⟨Z3352,(R Z6566 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z659,(R Z4967 u93 93),Z659,Z659⟩,⟨Z1614,(R (R (R Z5414 u63 63) u90 90) u127 127),Z1614,Z1614⟩,⟨Z2572,Z6038,Z2572,Z2572⟩,⟨Z3530,(R Z6932 u80 80),Z3530,Z3530⟩⟩,⟨⟨Z884,(R (R (R Z5079 u84 84) u90 90) u107 107),Z884,Z884⟩,⟨(R u40 Z1835 40),(R Z5547 u93 93),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨Z2731,Z6198,Z2731,Z2731⟩,⟨Z3735,(R Z7695 u28 28),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3789,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z943,(R (R Z5113 u84 84) u93 93),Z943,Z943⟩,⟨(R Z1894 u38 38),(R Z5577 u93 93),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2825,Z6248,Z2825,Z2825⟩⟩,⟨⟨(R u102 Z293 102),(R (R Z4251 u63 63) u127 127),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u7 Z1135 7),Z5218,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2187 u110 110),(R Z5755 u107 107),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u121 Z3059 121),(R Z6412 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u76 Z522 76),(R Z4916 u84 84),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1381,(R (R Z5334 u90 90) u93 93),Z1381,Z1381⟩,⟨Z2412,Z5883,Z2412,Z2412⟩,⟨Z3417,Z6694,Z3417,Z3417⟩⟩,⟨⟨(R u7 Z716 7),Z4997,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u99 (R u65 Z1698 65) 99),Z5447,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R Z2634 u35 35),Z6098,(R Z2634 u35 35),(R Z2634 u35 35)⟩,⟨Z3591,(R Z7253 u28 28),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3839,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z986,(R Z5149 u84 84),Z986,Z986⟩,⟨(R u40 (R u7 Z1981 7) 40),(R Z5618 u107 107),(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨(R (R u120 (R Z2926 u118 118) 120) u128 128),(R Z6296 u80 80),(R (R u120 (R Z2926 u118 118) 120) u128 128),(R (R u120 (R Z2926 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4375 u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1172 71),Z5243,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2256,(R (R Z5778 u63 63) u127 127),Z2256,Z2256⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6472,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),Z4935,(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨Z1458,(R Z5361 u90 90),Z1458,Z1458⟩,⟨(R u40 Z2472 40),Z5974,(R u40 Z2472 40),(R u40 Z2472 40)⟩,⟨Z3456,(R Z6829 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R (R Z780 u8 8) u12 12),Z5036,(R (R Z780 u8 8) u12 12),(R (R Z780 u8 8) u12 12)⟩,⟨Z1746,Z5482,Z1746,Z1746⟩,⟨Z2666,(R Z6130 u28 28),Z2666,Z2666⟩,⟨Z3633,(R Z7522 u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3876,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1074 u93 93),(R Z5173 u84 84),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R (R u40 (R Z2055 u8 8) 40) u56 56),(R (R Z5646 u63 63) u127 127),(R (R u40 (R Z2055 u8 8) 40) u56 56),(R (R u40 (R Z2055 u8 8) 40) u56 56)⟩,⟨(R u121 Z2950 121),(R Z6342 u80 80),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4511 u63 63) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1229 u84 84),(R Z5283 u107 107),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2299,(R (R (R Z5806 u63 63) u107 107) u127 127),Z2299,Z2299⟩,⟨Z3322,Z6532,Z3322,Z3322⟩⟩,⟨⟨Z632,Z4953,Z632,Z632⟩,⟨Z1574,(R Z5391 u90 90),Z1574,Z1574⟩,⟨(R u121 Z2541 121),Z6014,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3506,(R Z6891 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5064 u84 84) u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R u99 (R Z1813 u67 67) 99) u107 107),(R Z5514 u93 93),(R (R u99 (R Z1813 u67 67) 99) u107 107),(R (R u99 (R Z1813 u67 67) 99) u107 107)⟩,⟨(R u120 Z2697 120),Z6172,(R u120 Z2697 120),(R u120 Z2697 120)⟩,⟨Z3707,(R Z7595 u28 28),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4131 u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1103,(R Z5198 u90 90),Z1103,Z1103⟩,⟨Z2141,Z5681,Z2141,Z2141⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6378,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R Z464 u12 12),Z4715,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1353,(R (R Z5309 u63 63) u127 127),Z1353,Z1353⟩,⟨(R Z2344 u110 110),Z5838,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3359,Z6586,Z3359,Z3359⟩⟩,⟨⟨(R Z675 u30 30),(R Z4973 u93 93),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1634,(R Z5421 u93 93),Z1634,Z1634⟩,⟨Z2581,Z6046,Z2581,Z2581⟩,⟨Z3546,(R Z6961 u28 28),Z3546,Z3546⟩⟩,⟨⟨Z909,(R (R Z5086 u84 84) u90 90),Z909,Z909⟩,⟨(R Z1842 u35 35),(R (R Z5553 u93 93) u107 107),(R Z1842 u35 35),(R Z1842 u35 35)⟩,⟨Z2740,Z6212,Z2740,Z2740⟩,⟨Z3742,(R Z7739 u28 28),Z3742,Z3742⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3760,(R Z7763 u28 28),(R u1 Z6 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5095 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u99 Z1853 99),(R Z5560 u93 93),(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨Z2758,Z6226,Z2758,Z2758⟩⟩,⟨⟨(R Z268 u8 8),(R Z4183 u84 84),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1113,(R Z5203 u90 90),Z1113,Z1113⟩,⟨Z2159,Z5691,Z2159,Z2159⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6394,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4904 u84 84),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R Z1363 u28 28),(R (R Z5318 u90 90) u107 107),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u62 Z2358 62),(R (R Z5846 u63 63) u127 127),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3378,Z6608,Z3378,Z3378⟩⟩,⟨⟨Z686,Z4981,Z686,Z686⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z5427 u93 93),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨Z2589,Z6060,Z2589,Z2589⟩,⟨Z3563,(R Z7068 u80 80),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3805,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z967 u67 67) u84 84),(R Z5123 u84 84),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u102 Z1902 102),(R Z5589 u107 107),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R Z2851 u63 63),Z6260,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4267 u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1145 7),(R (R Z5226 u93 93) u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2210 u35 35),Z5761,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6438,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u76 Z575 76),Z4922,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1388,(R Z5344 u90 90),Z1388,Z1388⟩,⟨(R (R Z2448 u107 107) u127 127),Z5950,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3427,Z6708,Z3427,Z3427⟩⟩,⟨⟨(R u7 Z725 7),Z5016,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1715,Z5465,Z1715,Z1715⟩,⟨(R u99 Z2645 99),Z6108,(R u99 Z2645 99),(R u99 Z2645 99)⟩,⟨Z3609,(R Z7298 u80 80),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3859,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1027,(R Z5155 u84 84),Z1027,Z1027⟩,⟨(R u7 Z1997 7),Z5626,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2939 57),(R Z6308 u80 80),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4396 u93 93),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1193,Z5256,Z1193,Z1193⟩,⟨(R u76 Z2281 76),(R Z5790 u107 107),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u62 Z3182 62),Z6486,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z603,(R Z4940 u90 90),Z603,Z603⟩,⟨(R u126 Z1541 126),(R Z5376 u90 90),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R (R Z2505 u80 80) u104 104) u128 128),Z5984,(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R (R Z2505 u80 80) u104 104) u128 128)⟩,⟨Z3472,Z6859,Z3472,Z3472⟩⟩,⟨⟨(R u1 Z814 1),Z5043,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1753,Z5492,Z1753,Z1753⟩,⟨Z2675,Z6146,Z2675,Z2675⟩,⟨Z3661,(R Z7530 u28 28),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4055,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1080,(R Z5181 u84 84),Z1080,Z1080⟩,⟨(R u57 Z2095 57),Z5665,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2955 121),Z6352,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4619 u63 63) u107 107) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1248 57),(R (R Z5291 u63 63) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2308,Z5817,Z2308,Z2308⟩,⟨Z3327,(R Z6548 u28 28),Z3327,Z3327⟩⟩,⟨⟨(R Z650 u93 93),Z4959,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R Z1600 u93 93),(R Z5398 u90 90),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u121 Z2550 121),Z6024,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3519,Z6898,Z3519,Z3519⟩⟩,⟨⟨Z873,(R Z5071 u84 84),Z873,Z873⟩,⟨Z1818,(R Z5522 u93 93),Z1818,Z1818⟩,⟨Z2706,Z6182,Z2706,Z2706⟩,⟨Z3715,(R Z7648 u28 28),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3776,Z7812,(R u1 Z12 1)⟩,⟨Z924,(R Z5100 u84 84),Z924,Z924⟩,⟨Z1860,(R Z5567 u93 93),Z1860,Z1860⟩,⟨(R Z2767 u118 118),(R Z6234 u80 80),(R Z2767 u118 118),(R Z2767 u118 118)⟩⟩,⟨⟨(R u102 Z286 102),Z4195,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R Z1124 u118 118),Z5209,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2164,(R (R Z5697 u63 63) u127 127),Z2164,Z2164⟩,⟨(R u57 Z3021 57),Z6402,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z493,(R Z4908 u84 84),Z493,Z493⟩,⟨Z1370,(R Z5325 u90 90),Z1370,Z1370⟩,⟨(R Z2370 u38 38),Z5855,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3385,Z6658,Z3385,Z3385⟩⟩,⟨⟨(R Z703 u110 110),Z4985,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u1 Z1666 1),Z5433,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2610,Z6070,Z2610,Z2610⟩,⟨Z3569,(R Z7097 u28 28),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3821,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z973,(R Z5130 u84 84),Z973,Z973⟩,⟨(R u102 Z1957 102),(R Z5608 u107 107),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u120 Z2857 120),Z6278,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4307 u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1158 71),(R Z5233 u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2244,Z5769,Z2244,Z2244⟩,⟨(R Z3118 u128 128),Z6448,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R u76 Z582 76),Z4927,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1392,(R Z5348 u90 90),Z1392,Z1392⟩,⟨(R (R Z2452 u107 107) u127 127),Z5960,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3443,(R Z6716 u80 80),Z3443,Z3443⟩⟩,⟨⟨(R u71 Z748 71),(R Z5022 u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1735 u38 38),Z5469,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u99 Z2649 99),Z6116,(R u99 Z2649 99),(R u99 Z2649 99)⟩,⟨Z3614,(R (R Z7413 u28 28) u80 80),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3863,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1046,(R (R Z5163 u84 84) u107 107),Z1046,Z1046⟩,⟨(R u99 (R u71 Z2021 71) 99),Z5633,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u57 Z2943 57),(R Z6316 u80 80),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4415 u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1207 u8 8) u56 56),Z5271,(R (R Z1207 u8 8) u56 56),(R (R Z1207 u8 8) u56 56)⟩,⟨Z2285,(R Z5796 u107 107),Z2285,Z2285⟩,⟨(R u126 Z3206 126),(R Z6496 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z618,(R Z4945 u90 90),Z618,Z618⟩,⟨Z1553,(R (R Z5382 u90 90) u107 107),Z1553,Z1553⟩,⟨(R u57 Z2512 57),(R Z5992 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3489,Z6884,Z3489,Z3489⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5053 u63 63) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u102 Z1757 102),(R (R Z5498 u63 63) u127 127),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2682,Z6158,Z2682,Z2682⟩,⟨Z3689,(R Z7568 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4099,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1092,(R Z5188 u84 84),Z1092,Z1092⟩,⟨(R u121 Z2115 121),(R (R Z5671 u63 63) u127 127),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2959 121),Z6360,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z440,(R (R Z4647 u63 63) u127 127),Z440,Z440⟩,⟨(R (R Z1282 u90 90) u93 93),Z5296,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2318,Z5824,Z2318,Z2318⟩,⟨Z3339,(R Z6560 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z654,Z4964,Z654,Z654⟩,⟨(R Z1604 u127 127),(R Z5406 u90 90),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2566,Z6032,Z2566,Z2566⟩,⟨Z3525,Z6919,Z3525,Z3525⟩⟩,⟨⟨Z879,(R (R Z5075 u84 84) u90 90),Z879,Z879⟩,⟨Z1832,(R Z5544 u93 93),Z1832,Z1832⟩,⟨Z2723,Z6192,Z2723,Z2723⟩,⟨Z3722,(R Z7688 u28 28),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3783,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z940,(R (R Z5108 u84 84) u93 93),Z940,Z940⟩,⟨Z1885,(R Z5573 u93 93),Z1885,Z1885⟩,⟨(R u62 Z2777 62),Z6242,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z290,Z4231,Z290,Z290⟩,⟨(R Z1128 u118 118),Z5215,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R Z2183 u110 110),(R (R Z5707 u63 63) u127 127),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u57 Z3034 57),(R Z6409 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z518 u12 12),(R Z4913 u84 84),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1376,(R (R (R Z5331 u90 90) u93 93) u107 107),Z1376,Z1376⟩,⟨Z2405,(R (R Z5865 u63 63) u127 127),Z2405,Z2405⟩,⟨Z3412,Z6672,Z3412,Z3412⟩⟩,⟨⟨(R u7 Z710 7),Z4992,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1692 65),(R (R Z5442 u63 63) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2620,Z6092,Z2620,Z2620⟩,⟨Z3575,(R Z7178 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3830,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z980,(R Z5136 u84 84),Z980,Z980⟩,⟨(R (R (R u102 Z1975 102) u110 110) u118 118),Z5613,(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R u102 Z1975 102) u110 110) u118 118)⟩,⟨(R Z2877 u127 127),Z6288,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u71 Z324 71),Z4319,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1167 71),Z5240,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2250,Z5774,Z2250,Z2250⟩,⟨(R Z3123 u128 128),Z6460,(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨(R u76 Z592 76),Z4931,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u76 Z1430 76),(R Z5355 u90 90),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2461,Z5968,Z2461,Z2461⟩,⟨Z3451,(R Z6796 u28 28),Z3451,Z3451⟩⟩,⟨⟨Z761,Z5029,Z761,Z761⟩,⟨Z1741,(R Z5475 u107 107),Z1741,Z1741⟩,⟨(R u99 Z2658 99),Z6124,(R u99 Z2658 99),(R u99 Z2658 99)⟩,⟨Z3619,(R Z7458 u80 80),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3873,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1070 u93 93),(R Z5170 u84 84),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u40 (R (R Z2052 u8 8) u38 38) 40),Z5639,(R u40 (R (R Z2052 u8 8) u38 38) 40),(R u40 (R (R Z2052 u8 8) u38 38) 40)⟩,⟨(R u57 Z2947 57),(R Z6336 u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z401 1),Z4453,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u120 Z1223 120),(R Z5278 u107 107),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R Z2289 u107 107),(R Z5802 u107 107),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3319,Z6520,Z3319,Z3319⟩⟩,⟨⟨Z625,(R Z4950 u90 90),Z625,Z625⟩,⟨Z1558,(R (R Z5388 u90 90) u107 107),Z1558,Z1558⟩,⟨(R u57 Z2525 57),Z6000,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3501,Z6888,Z3501,Z3501⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5059 u84 84) u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u99 Z1794 99),(R Z5509 u93 93),(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨(R u120 Z2693 120),Z6166,(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3694,(R Z7591 u28 28),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4119 u63 63) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1100 u30 30),(R (R Z5194 u90 90) u93 93),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u121 Z2128 121),(R Z5678 u107 107),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2963 121),Z6366,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z459,(R (R Z4689 u63 63) u127 127),Z459,Z459⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5302 u63 63) u127 127),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2336,Z5833,Z2336,Z2336⟩,⟨Z3353,(R Z6568 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z663,(R Z4969 u93 93),Z663,Z663⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z5417 u63 63) u90 90) u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2573,Z6040,Z2573,Z2573⟩,⟨Z3531,(R Z6933 u80 80),Z3531,Z3531⟩⟩,⟨⟨Z885,(R (R Z5080 u84 84) u90 90),Z885,Z885⟩,⟨(R u40 Z1836 40),(R Z5549 u93 93),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨Z2732,Z6200,Z2732,Z2732⟩,⟨Z3737,Z7701,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3792,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z958,(R (R (R (R Z5114 u63 63) u84 84) u93 93) u127 127),Z958,Z958⟩,⟨(R Z1895 u38 38),(R (R (R Z5580 u63 63) u93 93) u127 127),(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨Z2837,Z6252,Z2837,Z2837⟩⟩,⟨⟨Z294,(R Z4255 u90 90),Z294,Z294⟩,⟨(R u7 Z1137 7),(R (R Z5221 u63 63) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2188 u110 110),(R Z5756 u107 107),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R (R Z3069 u107 107) u127 127),Z6416,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R u76 Z525 76),(R Z4917 u84 84),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1384,(R (R (R (R Z5339 u63 63) u90 90) u93 93) u127 127),Z1384,Z1384⟩,⟨(R Z2425 u63 63),Z5890,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3420,Z6695,Z3420,Z3420⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5001 u63 63) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u99 (R u65 Z1700 65) 99),Z5450,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨Z2635,Z6100,Z2635,Z2635⟩,⟨Z3593,(R Z7254 u28 28),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3840,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z989,(R Z5150 u84 84),Z989,Z989⟩,⟨(R u40 (R u7 Z1986 7) 40),(R Z5619 u107 107),(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),(R Z6298 u80 80),(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4381 u93 93),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1174 71),(R (R Z5246 u63 63) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2259,(R (R Z5782 u63 63) u127 127),Z2259,Z2259⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6478,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u76 Z596 76),(R (R Z4936 u63 63) u127 127),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1461,(R (R (R Z5362 u63 63) u90 90) u127 127),Z1461,Z1461⟩,⟨(R Z2477 u64 64),Z5976,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3458,(R Z6839 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R Z782 u8 8),Z5037,(R Z782 u8 8),(R Z782 u8 8)⟩,⟨(R u102 Z1749 102),Z5486,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨Z2668,(R Z6132 u28 28),Z2668,Z2668⟩,⟨Z3635,(R Z7523 u28 28),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3877,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1075 u93 93),(R Z5176 u84 84),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R (R u40 (R (R Z2056 u8 8) u38 38) 40) u56 56),(R (R Z5649 u63 63) u127 127),(R (R u40 (R (R Z2056 u8 8) u38 38) 40) u56 56),(R (R u40 (R (R Z2056 u8 8) u38 38) 40) u56 56)⟩,⟨(R u121 Z2951 121),(R Z6344 u80 80),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4555 u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1235,(R (R (R Z5284 u63 63) u107 107) u127 127),Z1235,Z1235⟩,⟨Z2300,(R (R (R Z5810 u63 63) u107 107) u127 127),Z2300,Z2300⟩,⟨Z3323,(R Z6534 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z638,Z4954,Z638,Z638⟩,⟨(R Z1577 u63 63),(R Z5392 u90 90),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u121 Z2542 121),Z6016,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3509,Z6892,Z3509,Z3509⟩⟩,⟨⟨(R u65 Z856 65),(R Z5066 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u99 (R Z1814 u67 67) 99),(R Z5515 u93 93),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨(R u120 Z2698 120),(R Z6174 u80 80),(R u120 Z2698 120),(R u120 Z2698 120)⟩,⟨Z3708,(R Z7596 u28 28),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4163 u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1104,(R (R Z5199 u90 90) u107 107),Z1104,Z1104⟩,⟨Z2145,Z5683,Z2145,Z2145⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6380,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z4717 u63 63) u127 127),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1355,(R (R Z5312 u63 63) u127 127),Z1355,Z1355⟩,⟨(R Z2345 u110 110),Z5839,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3372,Z6588,Z3372,Z3372⟩⟩,⟨⟨(R Z676 u30 30),(R Z4975 u93 93),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1637,(R (R Z5422 u93 93) u107 107),Z1637,Z1637⟩,⟨Z2582,Z6050,Z2582,Z2582⟩,⟨Z3547,Z7024,Z3547,Z3547⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u99 Z1846 99),(R (R Z5555 u93 93) u107 107),(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨Z2741,Z6218,Z2741,Z2741⟩,⟨Z3754,(R Z7740 u28 28),Z3754,Z3754⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42256 ok42256)
