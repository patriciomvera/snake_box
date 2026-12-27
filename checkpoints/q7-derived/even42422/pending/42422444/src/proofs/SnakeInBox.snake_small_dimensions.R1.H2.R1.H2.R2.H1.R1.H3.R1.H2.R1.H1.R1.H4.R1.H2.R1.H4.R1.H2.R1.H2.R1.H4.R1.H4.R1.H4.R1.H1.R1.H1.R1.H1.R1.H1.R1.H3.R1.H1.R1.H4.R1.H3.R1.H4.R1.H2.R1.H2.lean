import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1_H2_R1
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
private def s32217 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1116978478555529244) (lf 90117) (lf 90117)) (node (lf 125905692565637) (lf 116553870278696) (lf 125905692565637) (lf 125905692565637)) (node (lf 1695823) (lf 6051198663690790535176) (lf 1695823) (lf 1695823)) (node (lf 25233924184) (lf 7674728322658879438870) (lf 25233924184) (lf 25233924184))) (node (node (lf 79791760605869319544422404) (lf 125353654517832) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 7449485359) (lf 9150620983040286703660) (lf 7449485359) (lf 7449485359)) (node (lf 48934106603593) (lf 909828288926007304) (lf 48934106603593) (lf 48934106603593)) (node (lf 3408153) (lf 8781623046772594769956) (lf 3408153) (lf 3408153))) (node (node (lf 1204243) (lf 981879282806915096) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651826838) (lf 119852807929928) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827037) (lf 828753600296828940) (lf 1827037) (lf 1827037)) (node (lf 3227975) (lf 7969930285327948841008) (lf 3227975) (lf 3227975))) (node (node (lf 15944730714125) (lf 819740898920677404) (lf 15944730714125) (lf 15944730714125)) (node (lf 15235342531) (lf 1103496267310956556) (lf 15235342531) (lf 15235342531)) (node (lf 69826438291535) (lf 909828289731313684) (lf 69826438291535) (lf 69826438291535)) (lf 3539321))) (node (node (node (lf 1204359) (lf 119856096297000) (lf 1204359) (lf 1204359)) (node (lf 88859811120685952352403462) (lf 136347495612456) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14966972619) (lf 6272568599774962565128) (lf 14966972619) (lf 14966972619)) (node (lf 1720444884026638398) (lf 7453277323980437848090) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 1155085) (lf 1144030862041055243) (lf 1155085) (lf 1155085)) (node (lf 16040583343) (lf 8043735279319965663286) (lf 16040583343) (lf 16040583343)) (node (lf 52233044189211) (lf 7453376393276635529224) (lf 52233044189211) (lf 52233044189211)) (node (lf 3211559) (lf 7305766428382346068006) (lf 3211559) (lf 3211559))) (node (node (lf 46731190542357) (lf 1035933474257109016) (lf 46731190542357) (lf 46731190542357)) (node (lf 12684992669) (lf 1026937269984608340) (lf 12684992669) (lf 12684992669)) (node (lf 1892579) (lf 7453340366678639755276) (lf 1892579) (lf 1892579)) (node (lf 3342673) (lf 999907981276201030) (lf 3342673) (lf 3342673))) (node (node (lf 8117414155484147122316) (lf 1035913683047874588) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1026937276495052932) (lf 1103489671851704356) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 17114718415) (lf 8781541973183208931348) (lf 17114718415) (lf 17114718415)) (lf 9059893259))) (node (node (node (lf 2483134469) (lf 981879282806915083) (lf 2483134469) (lf 2483134469)) (node (lf 783720904639398026) (lf 9371765739143089799212) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14698586323) (lf 7969687068957837836296) (lf 14698586323) (lf 14698586323)) (node (lf 3350935) (lf 7453232293481722200100) (lf 3350935) (lf 3350935))) (node (node (lf 1187979) (lf 1035953265466703883) (lf 1187979) (lf 1187979)) (node (lf 12953460881) (lf 954868679756546112) (lf 12953460881) (lf 12953460881)) (node (lf 999920078253801626) (lf 6272559594774731063308) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3457325) (lf 7969786166841337839658) (lf 3457325) (lf 3457325))) (node (node (lf 84022336846697872777953286) (lf 119852807929880) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 140200551833775) (lf 1144034160575987798) (lf 140200551833775) (lf 140200551833775)) (node (lf 65428391780391) (lf 7453160227091591118868) (lf 65428391780391) (lf 65428391780391)) (node (lf 3539291) (lf 7674755366246876266558) (lf 3539291) (lf 3539291))) (node (node (lf 14966579351) (lf 9371927859933582409756) (lf 14966579351) (lf 14966579351)) (node (lf 1035941177349128326) (lf 134703329247300) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2023651) (lf 7305649325995941199894) (lf 2023651) (lf 2023651)) (lf 116557292929048))) (node (node (node (lf 188423) (lf 1035927978913873974) (lf 188423) (lf 188423)) (node (lf 103915460059301) (lf 8043735273822407524396) (lf 103915460059301) (lf 103915460059301)) (node (lf 121510599237781) (lf 7453232278088559411208) (lf 121510599237781) (lf 121510599237781)) (node (lf 3326221) (lf 936849888569327652) (lf 3326221) (lf 3326221))) (node (node (lf 1140957193) (lf 1144000075715018776) (lf 1140957193) (lf 1140957193)) (node (lf 105015777091735) (lf 1144019866924793920) (lf 105015777091735) (lf 105015777091735)) (node (lf 1826911) (lf 7305586270103599759372) (lf 1826911) (lf 1826911)) (node (lf 3391803) (lf 972878686393663536) (lf 3391803) (lf 3391803))) (node (node (lf 1261056275853262856) (lf 85766739132444) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 106115557171377) (lf 9372063008604333998182) (lf 106115557171377) (lf 106115557171377)) (node (lf 2040039) (lf 7231871355800711905300) (lf 2040039) (lf 2040039)) (node (lf 3309935) (lf 8191327255104513048646) (lf 3309935) (lf 3309935))) (node (node (lf 15235063971) (lf 864791188308672552) (lf 15235063971) (lf 15235063971)) (node (lf 1663051) (lf 1103512763877933126) (lf 1663051) (lf 1663051)) (node (lf 8523800663) (lf 7305703369191469744150) (lf 8523800663) (lf 8523800663)) (lf 819740903416971292)))) (node (node (node (node (lf 155659) (lf 94567060045864) (lf 155659) (lf 155659)) (node (lf 125355399856260) (lf 126450682888232) (lf 125355399856260) (lf 125355399856260)) (node (lf 7449747535) (lf 828743704423596040) (lf 7449747535) (lf 7449747535)) (node (lf 1121531563521802424) (lf 7969885235038023893014) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 79174032212100) (lf 136347495497739) (lf 79174032212100) (lf 79174032212100)) (node (lf 4228243495) (lf 7822284278442500816950) (lf 4228243495) (lf 4228243495)) (node (lf 48934106505241) (lf 1071957875511640072) (lf 48934106505241) (lf 48934106505241)) (node (lf 3195163) (lf 828759099599880230) (lf 3195163) (lf 3195163))) (node (node (lf 10134659219) (lf 1144008871808172056) (lf 10134659219) (lf 10134659219)) (node (lf 136352328261814) (lf 139646433149000) (lf 136352328261814) (lf 136352328261814)) (node (lf 14832836817) (lf 7969759128750899150860) (lf 14832836817) (lf 14832836817)) (node (lf 3375433) (lf 909831590682116158) (lf 3375433) (lf 3375433))) (node (node (lf 10478164980977407000588) (lf 8486322014807327686684) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 5704818755) (lf 1103473178237517846) (lf 5704818755) (lf 5704818755)) (node (lf 13503584176538181550126) (lf 7305766418486741418004) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3391869))) (node (node (node (lf 1335435) (lf 126450682626059) (lf 1335435) (lf 1335435)) (node (lf 1035927981531652230) (lf 1117012562409111592) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 16040845519) (lf 7231799291609604079624) (lf 16040845519) (lf 16040845519)) (node (lf 140203773386943) (lf 7453340374375221149722) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 6346382602072256233604) (lf 125351037157387) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 35737416622125) (lf 9371900852629469298742) (lf 35737416622125) (lf 35737416622125)) (node (lf 12765570287955625000986) (lf 8781541966586139164680) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3326247) (lf 7674728331454972461094) (lf 3326247) (lf 3326247))) (node (node (lf 117108525670547) (lf 5771952152) (lf 117108525670547) (lf 117108525670547)) (node (lf 4362592287) (lf 8412697198885266473044) (lf 4362592287) (lf 4362592287)) (node (lf 1603340847750594628) (lf 7674755338759085572108) (lf 1603340847750594628) (lf 1603340847750594628)) (node (lf 3473749) (lf 1071967774337515594) (lf 3473749) (lf 3473749))) (node (node (lf 6375596059) (lf 8412670146501176623132) (lf 6375596059) (lf 6375596059)) (node (lf 56629748359235) (lf 1103490771497566246) (lf 56629748359235) (lf 56629748359235)) (node (lf 1958065) (lf 7969930269934786052116) (lf 1958065) (lf 1958065)) (lf 126452897726475))) (node (node (node (lf 9463472261) (lf 1035922479140667403) (lf 9463472261) (lf 9463472261)) (node (lf 59926672416811) (lf 8043645201829859950636) (lf 59926672416811) (lf 59926672416811)) (node (lf 14698569875) (lf 828752500516749320) (lf 14698569875) (lf 14698569875)) (node (lf 3383707) (lf 7453250307880231714852) (lf 3383707) (lf 3383707))) (node (node (lf 1695889) (lf 1144040757645852683) (lf 1695889) (lf 1695889)) (node (lf 100067571941522) (lf 1035933474257174592) (lf 100067571941522) (lf 100067571941522)) (node (lf 6241869909) (lf 7231790286609372577804) (lf 6241869909) (lf 6241869909)) (node (lf 3309873) (lf 7453367404769078444074) (lf 3309873) (lf 3309873))) (node (node (lf 819742003734659206) (lf 139646433148952) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1144019871287656606) (lf 1117019159478976598) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 15504007367) (lf 7453178241490100633620) (lf 15504007367) (lf 15504007367)) (node (lf 3514795) (lf 7969930293024530235454) (lf 3514795) (lf 3514795))) (node (node (lf 1286289) (lf 9371981903129110954012) (lf 1286289) (lf 1286289)) (node (lf 44535120453701) (lf 134704671424600) (lf 44535120453701) (lf 44535120453701)) (node (lf 1859763) (lf 6494001593950499291158) (lf 1859763) (lf 1859763)) (lf 9328836632))) (node (node (node (lf 1237127) (lf 105562176553024) (lf 1237127) (lf 1237127)) (node (lf 97318390243469) (lf 9371900847131911159852) (lf 97318390243469) (lf 97318390243469)) (node (lf 9003002018649834406036) (lf 6494019600652427411464) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3260687) (lf 7453340379872779288612) (lf 3260687) (lf 3260687))) (node (node (lf 5435957257) (lf 4832165912) (lf 5435957257) (lf 5435957257)) (node (lf 135802102669463) (lf 8486529200181396406336) (lf 135802102669463) (lf 135802102669463)) (node (lf 12913148743045081579550) (lf 828747003226963980) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3522875) (lf 7969849220534656024624) (lf 3522875) (lf 3522875))) (node (node (lf 6107144219) (lf 1026906483658653724) (lf 6107144219) (lf 6107144219)) (node (lf 869299194305118384) (lf 1103478674856214536) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16040878251) (lf 7969741118750436147220) (lf 16040878251) (lf 16040878251)) (node (lf 3391859) (lf 8191327260602071187536) (lf 3391859) (lf 3391859))) (node (node (lf 12013887651) (lf 981884780365135912) (lf 12013887651) (lf 12013887651)) (node (lf 981897982089117834) (lf 5460866824533992112136) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7986667575) (lf 855785094336987158) (lf 7986667575) (lf 7986667575)) (lf 85771235688476)))) (node (node (node (node (lf 548883) (lf 100059182333963) (lf 548883) (lf 548883)) (node (lf 30239321546787) (lf 981901273039798312) (lf 30239321546787) (lf 30239321546787)) (node (lf 6375989319) (lf 7453151213295266594824) (lf 6375989319) (lf 6375989319)) (node (lf 2007229) (lf 7453223280784909303834) (lf 2007229) (lf 2007229))) (node (node (lf 106507) (lf 981901273039798283) (lf 106507) (lf 106507)) (node (lf 11879702695) (lf 9150449851752004452406) (lf 11879702695) (lf 11879702695)) (node (lf 66526426865689) (lf 7674701293364533772296) (lf 66526426865689) (lf 66526426865689)) (node (lf 3375389) (lf 855785095410728998) (lf 3375389) (lf 3375389))) (node (node (lf 10403111059) (lf 100061329932312) (lf 10403111059) (lf 10403111059)) (node (lf 16644571321) (lf 1144034160575987784) (lf 16644571321) (lf 16644571321)) (node (lf 122060556402896) (lf 7969786150348663422988) (lf 122060556402896) (lf 122060556402896)) (node (lf 3342667) (lf 891820490707484740) (lf 3342667) (lf 3342667))) (node (node (lf 12684861595) (lf 864776896133988380) (lf 12684861595) (lf 12684861595)) (node (lf 55531042054213) (lf 1103490770423824406) (lf 55531042054213) (lf 55531042054213)) (node (lf 1958095) (lf 7453367392674450538516) (lf 1958095) (lf 1958095)) (lf 3506557))) (node (node (node (lf 1597603) (lf 139647305891880) (lf 1597603) (lf 1597603)) (node (lf 26940786663433) (lf 1144039658134208552) (lf 26940786663433) (lf 26940786663433)) (node (lf 1712335) (lf 7969669054559328321544) (lf 1712335) (lf 1712335)) (node (lf 140203706269886) (lf 7674737332057157451802) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 774704907278172292) (lf 136347495612427) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 91880723694654925561987088) (lf 1116992771199778870) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 122610379350219) (lf 7969930263337716285448) (lf 122610379350219) (lf 122610379350219)) (node (lf 3457321) (lf 8191246172719034187814) (lf 3457321) (lf 3457321))) (node (node (lf 116558702747794) (lf 136347495497752) (lf 116558702747794) (lf 116558702747794)) (node (lf 4228309039) (lf 9150611997831264501844) (lf 4228309039) (lf 4228309039)) (node (lf 1603340847750348836) (lf 8191327223218675843084) (lf 1603340847750348836) (lf 1603340847750348836)) (node (lf 3424599) (lf 999917876880851032) (lf 3424599) (lf 3424599))) (node (node (lf 1302683) (lf 981870486714236956) (lf 1302683) (lf 1302683)) (node (lf 56630151012419) (lf 1103512761730449446) (lf 56630151012419) (lf 56630151012419)) (node (lf 974947) (lf 6125012669280108625942) (lf 974947) (lf 974947)) (lf 9060024344))) (node (node (node (lf 10000375941) (lf 100064618414134) (lf 10000375941) (lf 10000375941)) (node (lf 26941055082509) (lf 954857684640268332) (lf 26941055082509) (lf 26941055082509)) (node (lf 12544200349672429731908) (lf 7453223270889304653832) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 3260681) (lf 7305703376888051138596) (lf 3260681) (lf 3260681))) (node (node (lf 1302663) (lf 819740897712504856) (lf 1302663) (lf 1302663)) (node (lf 20669825044) (lf 8412670166292385923136) (lf 20669825044) (lf 20669825044)) (node (lf 6241820701) (lf 7969660049559096819724) (lf 6241820701) (lf 6241820701)) (node (lf 3473717) (lf 7969903260431649685546) (lf 3473717) (lf 3473717))) (node (node (lf 819742003734659206) (lf 1035953265466703896) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1581121) (lf 9150612001129799385178) (lf 1581121) (lf 1581121)) (node (lf 16040911015) (lf 828752501322055700) (lf 16040911015) (lf 16040911015)) (node (lf 3457381) (lf 8191246189211708604484) (lf 3457381) (lf 3457381))) (node (node (lf 1335331) (lf 94562832187432) (lf 1335331) (lf 1335331)) (node (lf 44535120453641) (lf 1103512763341062206) (lf 44535120453641) (lf 44535120453641)) (node (lf 2007269) (lf 7453232285785140805654) (lf 2007269) (lf 2007269)) (lf 126452897726488))) (node (node (node (lf 22541129293829) (lf 981890277923356683) (lf 22541129293829) (lf 22541129293829)) (node (lf 792728653582860428) (lf 1116987273641639980) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 52232775721031) (lf 828759097586614280) (lf 52232775721031) (lf 52232775721031)) (node (lf 3195157) (lf 7674728330355460833316) (lf 3195157) (lf 3195157))) (node (node (lf 11879456909) (lf 125351036780568) (lf 11879456909) (lf 11879456909)) (node (lf 105015642742935) (lf 9371981922920320254016) (lf 105015642742935) (lf 105015642742935)) (node (lf 17114587355) (lf 6272631652368769122316) (lf 17114587355) (lf 17114587355)) (node (lf 3375425) (lf 7453376415266868084784) (lf 3375425) (lf 3375425))) (node (node (lf 87421711769747) (lf 6715389547731715719196) (lf 87421711769747) (lf 87421711769747)) (node (lf 5033746499) (lf 1103492968507588616) (lf 5033746499) (lf 5033746499)) (node (lf 15973761194) (lf 7010555462912068419604) (lf 15973761194) (lf 15973761194)) (lf 3539315)) (node (node (lf 3020234789) (lf 105557948629032) (lf 3020234789) (lf 3020234789)) (node (lf 5033730061) (lf 6493884492663606050824) (lf 5033730061) (lf 5033730061)) (node (lf 17114783975) (lf 936849887629803542) (lf 17114783975) (lf 17114783975)) (lf 85770967367708)))) (node (node (node (node (lf 1138821) (lf 116553870016523) (lf 1138821) (lf 1138821)) (node (lf 88858040197222780681601030) (lf 1144030862041055272) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14027448519) (lf 8781316786604770230280) (lf 14027448519) (lf 14027448519)) (node (lf 69826438225983) (lf 7969741122048971030554) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1155211) (lf 1035944471588290644) (lf 1155211) (lf 1155211)) (node (lf 12819226795) (lf 1035927976699035702) (lf 12819226795) (lf 12819226795)) (node (lf 12691900403601495359512) (lf 7453367386077380771848) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3195173) (lf 936849888703545382) (lf 3195173) (lf 3195173))) (node (node (lf 14161240211) (lf 954868679756480536) (lf 14161240211) (lf 14161240211)) (node (lf 172627486654490) (lf 1117019159478976584) (lf 172627486654490) (lf 172627486654490)) (node (lf 15504023779) (lf 909828289194442764) (lf 15504023779) (lf 15504023779)) (node (lf 3490125) (lf 1071964475802632260) (lf 3490125) (lf 3490125))) (node (node (lf 12684861589) (lf 954848888547246108) (lf 12684861589) (lf 12684861589)) (node (lf 125358554259650) (lf 1103512760656707606) (lf 125358554259650) (lf 125358554259650)) (node (lf 17114718383) (lf 7453376399873705295892) (lf 17114718383) (lf 17114718383)) (lf 3408255))) (node (node (node (lf 1409359877) (lf 954857688331354156) (lf 1409359877) (lf 1409359877)) (node (lf 1400875) (lf 819749695013699628) (lf 1400875) (lf 1400875)) (node (lf 6107603027) (lf 7231817306008113594376) (lf 6107603027) (lf 6107603027)) (node (lf 3227907) (lf 8191264180520473935898) (lf 3227907) (lf 3227907))) (node (node (lf 253963) (lf 1035947767908483083) (lf 253963) (lf 253963)) (node (lf 11879702701) (lf 9371972910223507357750) (lf 11879702701) (lf 11879702701)) (node (lf 122610245001371) (lf 5534689831825006821388) (lf 122610245001371) (lf 122610245001371)) (node (lf 3309867) (lf 7969930279830390702118) (lf 3309867) (lf 3309867))) (node (node (lf 1237015) (lf 1026937269984591896) (lf 1237015) (lf 1237015)) (node (lf 96114251527134608588390430) (lf 9372062998708729348180) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1099004218327990436) (lf 828744804740546580) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3359067) (lf 7453376422963449479230) (lf 3359067) (lf 3359067))) (node (node (lf 10671579287) (lf 1144000075715493916) (lf 10671579287) (lf 10671579287)) (node (lf 98531217785703672605851654) (lf 1103489672657010736) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2023669) (lf 6125057705276382412822) (lf 2023669) (lf 2023669)) (lf 94567328481304))) (node (node (node (lf 13221666949) (lf 100064618528822) (lf 13221666949) (lf 13221666949)) (node (lf 11068532859376786243596) (lf 1035922479140896812) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 12544200349672429617172) (lf 828753600028393480) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 3195149) (lf 855785095276511268) (lf 3195149) (lf 3195149))) (node (node (lf 1695903) (lf 981870486713761816) (lf 1695903) (lf 1695903)) (node (lf 1396180759832092694) (lf 981890277923536960) (lf 1396180759832092694) (lf 1396180759832092694)) (node (lf 14832853149) (lf 6124994649384040972300) (lf 14832853149) (lf 14832853149)) (node (lf 3408183) (lf 882806693846089776) (lf 3408183) (lf 3408183))) (node (node (lf 48929945329673) (lf 1144050653250650136) (lf 48929945329673) (lf 48929945329673)) (node (lf 12953575613) (lf 9372063002007264231514) (lf 12953575613) (lf 12953575613)) (node (lf 135805726941383) (lf 7969732111551181389844) (lf 135805726941383) (lf 135805726941383)) (node (lf 3162479) (lf 8191327254005001420868) (lf 3162479) (lf 3162479))) (node (node (lf 6644097059) (lf 1026915279751708712) (lf 6644097059) (lf 6644097059)) (node (lf 48933166948361) (lf 1103512763743715396) (lf 48933166948361) (lf 48933166948361)) (node (lf 8121147495) (lf 7305676347593705472022) (lf 8121147495) (lf 8121147495)) (lf 139647305891864))) (node (node (node (lf 40134926082057) (lf 116557292929096) (lf 40134926082057) (lf 40134926082057)) (node (lf 1433647) (lf 9150566939844758159404) (lf 1433647) (lf 1433647)) (node (lf 65426780905495) (lf 7969786148149640167432) (lf 65426780905495) (lf 65426780905495)) (node (lf 3227927) (lf 7674755351953225105444) (lf 3227927) (lf 3227927))) (node (node (lf 14026940553) (lf 864785690750451736) (lf 14026940553) (lf 14026940553)) (node (lf 7010591510958326464662) (lf 1026937269984591944) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 140202699612367) (lf 7305649320498383061004) (lf 140202699612367) (lf 140202699612367)) (node (lf 3547567) (lf 7674755358550294872112) (lf 3547567) (lf 3547567))) (node (node (lf 981871590655615114) (lf 8412490002516081475612) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 14161584323) (lf 1103463281961631756) (lf 14161584323) (lf 14161584323)) (node (lf 893029) (lf 7969786154746709934100) (lf 893029) (lf 893029)) (lf 3424633)) (node (node (lf 6778363941) (lf 1026926274868150312) (lf 6778363941) (lf 6778363941)) (node (lf 12249124504285802479684) (lf 7453115184498247565320) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 2039929) (lf 7969849206241004863510) (lf 2039929) (lf 2039929)) (lf 981870490002604060))))) (node (node (node (node (node (lf 155653) (lf 1116978477548142603) (lf 155653) (lf 155653)) (node (lf 94569074278532) (lf 5771952168) (lf 94569074278532) (lf 94569074278532)) (node (lf 5436465227) (lf 6124985639985762959368) (lf 5436465227) (lf 5436465227)) (node (lf 16712130777) (lf 7969876227838769135638) (lf 16712130777) (lf 16712130777))) (node (node (lf 79791760605869320014209030) (lf 126452897726536) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 3154468903) (lf 9371981911925203976236) (lf 3154468903) (lf 3154468903)) (node (lf 66526426882133) (lf 936849886690279432) (lf 66526426882133) (lf 66526426882133)) (node (lf 3490073) (lf 828755801064947750) (lf 3490073) (lf 3490073))) (node (node (lf 1543675923) (lf 1026915279751708696) (lf 1543675923) (lf 1543675923)) (node (lf 9076653868811560468630) (lf 125351037157448) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14967054545) (lf 7453232280287582666764) (lf 14967054545) (lf 14967054545)) (node (lf 3260743) (lf 8191327243009885143088) (lf 3260743) (lf 3260743))) (node (node (lf 1279038238836817932) (lf 7822239228152575868956) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 14161633475) (lf 134702523645972) (lf 14161633475) (lf 14161633475)) (node (lf 69826438291503) (lf 936849887495585812) (lf 69826438291503) (lf 69826438291503)) (lf 3187075))) (node (node (node (lf 1335431) (lf 125351036780555) (lf 1335431) (lf 1335431)) (node (lf 819750800901554310) (lf 139646433148968) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 16040714443) (lf 6493929528659879837704) (lf 16040714443) (lf 16040714443)) (node (lf 140204310388959) (lf 909828290133966874) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 3020136461) (lf 1144030862913814612) (lf 3020136461) (lf 3020136461)) (node (lf 8781505959783715651750) (lf 8412670160794827784246) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 52232909905947) (lf 7674737322161552801800) (lf 52232909905947) (lf 52232909905947)) (node (lf 3227943) (lf 7453340380972290916390) (lf 3227943) (lf 3227943))) (node (node (lf 5704458261) (lf 1116998268757737496) (lf 5704458261) (lf 5704458261)) (node (lf 105565801250972) (lf 1035944469373567060) (lf 105565801250972) (lf 105565801250972)) (node (lf 1859779) (lf 7305793435686459179020) (lf 1859779) (lf 1859779)) (node (lf 3375445) (lf 1071965575314260038) (lf 3375445) (lf 3375445))) (node (node (lf 1302559) (lf 1116978477548503068) (lf 1302559) (lf 1302559)) (node (lf 125358554259588) (lf 1103496268921569316) (lf 125358554259588) (lf 125358554259588)) (node (lf 140203773452495) (lf 7674755343157132083220) (lf 140203773452495) (lf 140203773452495)) (lf 9060024331))) (node (node (node (lf 4630618117) (lf 981879286095626284) (lf 4630618117) (lf 4630618117)) (node (lf 1417261) (lf 864785691287486508) (lf 1417261) (lf 1417261)) (node (lf 14295916739) (lf 6125057697579801018376) (lf 14295916739) (lf 14295916739)) (node (lf 3449251) (lf 7969741127546529169444) (lf 3449251) (lf 3449251))) (node (node (lf 1187975) (lf 1117018059967332363) (lf 1187975) (lf 1187975)) (node (lf 864788446912544912) (lf 105558888218688) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 990912328639266970) (lf 6493920523659648335884) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3178801) (lf 909828291207708714) (lf 3178801) (lf 3178801))) (node (node (lf 84023517438318590189256710) (lf 125351037157400) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 140200551833759) (lf 1035953265466703958) (lf 140200551833759) (lf 140200551833759)) (node (lf 61029808136231) (lf 7969669061156398088212) (lf 61029808136231) (lf 61029808136231)) (node (lf 3277151) (lf 7969903271426765963326) (lf 3277151) (lf 3277151))) (node (node (lf 14966841503) (lf 9150611967044938924060) (lf 14966841503) (lf 14966841503)) (node (lf 126457193447558) (lf 134703463465030) (lf 126457193447558) (lf 126457193447558)) (node (lf 2023635) (lf 7453223278585886048278) (lf 2023635) (lf 2023635)) (lf 116553869885451))) (node (node (node (lf 319495) (lf 1035927976698888203) (lf 319495) (lf 319495)) (node (lf 95119232770189) (lf 8412670155297269645356) (lf 95119232770189) (lf 95119232770189)) (node (lf 119311307415701) (lf 7674593206973476683784) (lf 119311307415701) (lf 119311307415701)) (node (lf 3162383) (lf 972878685588357156) (lf 3162383) (lf 3162383))) (node (node (lf 3288473613) (lf 94560953106456) (lf 3288473613) (lf 3288473613)) (node (lf 135802505339063) (lf 8412697187890150195264) (lf 135802505339063) (lf 135802505339063)) (node (lf 52232909938767) (lf 7453160222693544607756) (lf 52232909938767) (lf 52232909938767)) (node (lf 3440955) (lf 1071957878195994672) (lf 3440955) (lf 3440955))) (node (node (lf 1261056275853246472) (lf 954848888546983964) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 12953559225) (lf 1103458883646619656) (lf 12953559225) (lf 12953559225)) (node (lf 2040037) (lf 7305658332095684329492) (lf 2040037) (lf 2040037)) (node (lf 3342703) (lf 8781623065464292442182) (lf 3342703) (lf 3342703))) (node (node (lf 11476983971) (lf 100060390408232) (lf 11476983971) (lf 11476983971)) (node (lf 12175256455500754599946) (lf 1103496271471706186) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 8523800631) (lf 7453277321781414592534) (lf 8523800631) (lf 8523800631)) (lf 864776894657298443)))) (node (node (node (node (lf 286731) (lf 94560953106443) (lf 286731) (lf 286731)) (node (lf 1026915284114751620) (lf 136347495497768) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5302214727) (lf 7010429355525432049672) (lf 5302214727) (lf 5302214727)) (node (lf 893021) (lf 7674755344256643710998) (lf 893021) (lf 893021))) (node (node (lf 9664798854) (lf 136348770959432) (lf 9664798854) (lf 9664798854)) (node (lf 7449468967) (lf 864791189785149494) (lf 7449468967) (lf 7449468967)) (node (lf 66526426882073) (lf 7231979435594699227144) (lf 66526426882073) (lf 66526426882073)) (node (lf 3244315) (lf 7305703377987562766374) (lf 3244315) (lf 3244315))) (node (node (lf 10403094675) (lf 864791188308672536) (lf 10403094675) (lf 10403094675)) (node (lf 136352328261814) (lf 1026940568519524424) (lf 136352328261814) (lf 136352328261814)) (node (lf 1810649) (lf 828759097855049740) (lf 1810649) (lf 1810649)) (node (lf 3424585) (lf 936853188446388286) (lf 3424585) (lf 3424585))) (node (node (lf 1279072873654419468) (lf 9150404801462079504412) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 6778560579) (lf 1103478675795738646) (lf 6778560579) (lf 6778560579)) (node (lf 13503584176538181550126) (lf 7453340371076686266388) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3416479))) (node (node (node (lf 1597579) (lf 126453166161960) (lf 1597579) (lf 1597579)) (node (lf 8486322024707295297670) (lf 1144034160575987752) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1712209) (lf 7305586267904576503816) (lf 1712209) (lf 1712209)) (node (lf 140204243271902) (lf 7305793443383040573466) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 702640716170477700) (lf 126452897726550) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 35737416622121) (lf 981884780365398070) (lf 35737416622121) (lf 35737416622121)) (node (lf 12765570287955624935450) (lf 7674755336560062316552) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3375401) (lf 7969876236634862157862) (lf 3375401) (lf 3375401))) (node (node (lf 117108525670533) (lf 119852807815192) (lf 117108525670533) (lf 117108525670533)) (node (lf 8523358271) (lf 8486484175180238897236) (lf 8523358271) (lf 8523358271)) (node (lf 1603340847750594596) (lf 7969903243938975268876) (lf 1603340847750594596) (lf 1603340847750594596)) (node (lf 3490133) (lf 972891881070067792) (lf 3490133) (lf 3490133))) (node (node (lf 4228112407) (lf 8486457122796149047324) (lf 4228112407) (lf 4228112407)) (node (lf 47834058006599) (lf 1103492970520854566) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040730801) (lf 8191291198819703324692) (lf 16040730801) (lf 16040730801)) (lf 85770966892568))) (node (node (node (lf 10000343173) (lf 1116987273641295883) (lf 10000343173) (lf 10000343173)) (node (lf 24741897609229) (lf 8412580083304722071596) (lf 24741897609229) (lf 24741897609229)) (node (lf 981901281160872082) (lf 7010501413119470108680) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3178761) (lf 7969759141945038684196) (lf 3178761) (lf 3178761))) (node (node (lf 1302667) (lf 1144050654123114616) (lf 1302667) (lf 1302667)) (node (lf 2523172) (lf 1116998268757803072) (lf 2523172) (lf 2523172)) (node (lf 761947) (lf 7305577262904345001996) (lf 761947) (lf 761947)) (node (lf 3375413) (lf 7453376411968333201450) (lf 3375413) (lf 3375413))) (node (node (lf 86871553228934) (lf 1026940568519524376) (lf 86871553228934) (lf 86871553228934)) (node (lf 1144019871287591070) (lf 1144040757645852758) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 15504007335) (lf 6125057704176870785044) (lf 15504007335) (lf 15504007335)) (node (lf 3375461) (lf 8191327250706466537534) (lf 3375461) (lf 3375461))) (node (node (lf 1581213) (lf 9372062967922403770396) (lf 1581213) (lf 1581213)) (node (lf 48933166964805) (lf 134705074077790) (lf 48933166964805) (lf 48933166964805)) (node (lf 1728691) (lf 828753600967917590) (lf 1728691) (lf 1728691)) (lf 119852807421963))) (node (node (node (lf 1368199) (lf 954868679756480523) (lf 1368199) (lf 1368199)) (node (lf 103915728511117) (lf 981879282807259180) (lf 103915728511117) (lf 103915728511117)) (node (lf 9002984002601856041108) (lf 7305676339897124077576) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3293455) (lf 7674701308757696561188) (lf 3293455) (lf 3293455))) (node (node (lf 5436219409) (lf 116553870016536) (lf 5436219409) (lf 5436219409)) (node (lf 105015642841255) (lf 9150611986836148224064) (lf 105015642841255) (lf 105015642841255)) (node (lf 12913288357382577569822) (lf 7305604284502109274124) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3244351) (lf 7305793455477668479024) (lf 3244351) (lf 3244351))) (node (node (lf 2080595987) (lf 1035913683047612444) (lf 2080595987) (lf 2080595987)) (node (lf 1597507) (lf 134702523547656) (lf 1597507) (lf 1597507)) (node (lf 16040681643) (lf 6494019607249497178132) (lf 16040681643) (lf 16040681643)) (node (lf 3424627) (lf 8781623070961850581072) (lf 3424627) (lf 3424627))) (node (node (lf 15235113123) (lf 1026920777309929512) (lf 15235113123) (lf 15235113123)) (node (lf 5436432453) (lf 6051162634893771505672) (lf 5436432453) (lf 5436432453)) (node (lf 17114800375) (lf 882806692101259286) (lf 17114800375) (lf 17114800375)) (lf 954848891969896476)))) (node (node (node (node (lf 548899) (lf 100064886702120) (lf 548899) (lf 548899)) (node (lf 30239724216359) (lf 1026937269984591912) (lf 30239724216359) (lf 30239724216359)) (node (lf 7449731143) (lf 7674512142180183867400) (lf 7449731143) (lf 7449731143)) (node (lf 1810621) (lf 828753601236353050) (lf 1810621) (lf 1810621))) (node (node (lf 221195) (lf 981901276328181844) (lf 221195) (lf 221195)) (node (lf 12819243183) (lf 954863182198407222) (lf 12819243183) (lf 12819243183)) (node (lf 66526426767385) (lf 7969849198544423469064) (lf 66526426767385) (lf 66526426767385)) (node (lf 3440925) (lf 882806693175001126) (lf 3440925) (lf 3440925))) (node (node (lf 12013723795) (lf 1026920777309929496) (lf 12013723795) (lf 12013723795)) (node (lf 4228210715) (lf 1035953265466703944) (lf 4228210715) (lf 4228210715)) (node (lf 1859683) (lf 855785093665898508) (lf 1859683) (lf 1859683)) (node (lf 3391821) (lf 909834889216999492) (lf 3391821) (lf 3391821))) (node (node (lf 14832345243) (lf 8412580074508629049372) (lf 14832345243) (lf 14832345243)) (node (lf 6778691653) (lf 1103492969447112726) (lf 6778691653) (lf 6778691653)) (node (lf 1958063) (lf 7674728321559367811092) (lf 1958063) (lf 1958063)) (lf 3539325))) (node (node (node (lf 7158066364012550996100) (lf 819749699509993516) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26940786647049) (lf 1117019159478976552) (lf 26940786647049) (lf 26940786647049)) (node (lf 1712273) (lf 8191029983444245594120) (lf 1712273) (lf 1712273)) (node (lf 3162371) (lf 7969885237237047148570) (lf 3162371) (lf 3162371))) (node (node (lf 253969) (lf 139646433148939) (lf 253969) (lf 253969)) (node (lf 11215841098488869093392) (lf 1144014369366655030) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 122610379350171) (lf 8191291192222633558024) (lf 122610379350171) (lf 122610379350171)) (node (lf 3162411) (lf 7674755353052736733222) (lf 3162411) (lf 3162411))) (node (node (lf 116558232961156) (lf 139646433034264) (lf 116558232961156) (lf 116558232961156)) (node (lf 4228309023) (lf 9371972926716181774420) (lf 4228309023) (lf 4228309023)) (node (lf 15369789637) (lf 5682272796012252938260) (lf 15369789637) (lf 15369789637)) (node (lf 3490135) (lf 7305793463174249873470) (lf 3490135) (lf 3490135))) (node (node (lf 1302679) (lf 1026906483659030556) (lf 1302679) (lf 1302679)) (node (lf 56630687883331) (lf 134702523826218) (lf 56630687883331) (lf 56630687883331)) (node (lf 974931) (lf 828747003898052630) (lf 974931) (lf 974931)) (lf 9328459800))) (node (node (node (lf 11074117765) (lf 100064886849590) (lf 11074117765) (lf 11074117765)) (node (lf 59926672416781) (lf 94563771940908) (lf 59926672416781) (lf 59926672416781)) (node (lf 12544200349672429731860) (lf 7674584199774221926408) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 3293449) (lf 7453277329477995986980) (lf 3293449) (lf 3293449))) (node (node (lf 1433735) (lf 85766739034136) (lf 1433735) (lf 1433735)) (node (lf 1499191) (lf 8486457142587358347328) (lf 1499191) (lf 1499191)) (node (lf 761885) (lf 8191020978444014092300) (lf 761885) (lf 761885)) (node (lf 3506485) (lf 8191264189316566958122) (lf 3506485) (lf 3506485))) (node (node (lf 13745439023113) (lf 1117018059967332376) (lf 13745439023113) (lf 13745439023113)) (node (lf 175926223028272) (lf 9371972930014716657754) (lf 175926223028272) (lf 175926223028272)) (node (lf 16577781959) (lf 7231862348601457147924) (lf 16577781959) (lf 16577781959)) (node (lf 3506533) (lf 8781541999571487998020) (lf 3506533) (lf 3506533))) (node (node (lf 2617548835) (lf 954857684640038952) (lf 2617548835) (lf 2617548835)) (node (lf 48933166964745) (lf 1103490773510832196) (lf 48933166964745) (lf 48933166964745)) (node (lf 2007253) (lf 7674593214670058078230) (lf 2007253) (lf 2007253)) (lf 126450682494987))) (node (node (node (lf 40133852209157) (lf 981890281211904064) (lf 40133852209157) (lf 40133852209157)) (node (lf 846773498580123788) (lf 1144008871808516140) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 52232775720983) (lf 7231916385199915925512) (lf 52232775720983) (lf 52232775720983)) (node (lf 3227925) (lf 7969876235535350530084) (lf 3227925) (lf 3227925))) (node (node (lf 14026940557) (lf 126450682626072) (lf 14026940557) (lf 14026940557)) (node (lf 135802505322663) (lf 9372062987713613070400) (lf 135802505322663) (lf 135802505322663)) (node (lf 14967070879) (lf 6493992581253686394892) (lf 14967070879) (lf 14967070879)) (node (lf 3408193) (lf 7674737344151785357360) (lf 3408193) (lf 3408193))) (node (node (lf 120407060603027) (lf 774704902646890524) (lf 120407060603027) (lf 120407060603027)) (node (lf 97322144410151951708749891) (lf 1103496267042521096) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 15973564586) (lf 7305703368091958116372) (lf 15973564586) (lf 15973564586)) (lf 3252619)) (node (node (lf 55528357437477) (lf 954868679756480552) (lf 55528357437477) (lf 55528357437477)) (node (lf 5436383245) (lf 828739306377019400) (lf 5436383245) (lf 5436383245)) (node (lf 17114783927) (lf 972878684648833046) (lf 17114783927) (lf 17114783927)) (lf 85767678558219)))) (node (node (node (node (lf 1204357) (lf 9060401192) (lf 1204357) (lf 1204357)) (node (lf 88859811084653856798556166) (lf 119852807929896) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14966989007) (lf 5682272789415183171592) (lf 14966989007) (lf 14966989007)) (node (lf 1720444884563640414) (lf 8191102050933888303130) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1269899) (lf 1035944469373550603) (lf 1269899) (lf 1269899)) (node (lf 16040452267) (lf 1116992771199664182) (lf 16040452267) (lf 16040452267)) (node (lf 16711885013) (lf 7674728314962298044424) (lf 16711885013) (lf 16711885013)) (node (lf 3227941) (lf 972878685722574886) (lf 3227941) (lf 3227941))) (node (node (lf 7748434236364146507923) (lf 105558888153112) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 21072527386) (lf 1144040757645852744) (lf 21072527386) (lf 21072527386)) (node (lf 1876195) (lf 936849886958714892) (lf 1876195) (lf 1876195)) (node (lf 3539277) (lf 909835988728627270) (lf 3539277) (lf 3539277))) (node (node (lf 14832345237) (lf 85767678918684) (lf 14832345237) (lf 14832345237)) (node (lf 116561454579844) (lf 134702523695130) (lf 116561454579844) (lf 116561454579844)) (node (lf 17114718439) (lf 7674737328758622568468) (lf 17114718439) (lf 17114718439)) (lf 3441023))) (node (node (node (lf 2483101701) (lf 94567060389932) (lf 2483101701) (lf 2483101701)) (node (lf 10994466657705893576714) (lf 7822239236948668891180) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 5704933443) (lf 7305604282303086018568) (lf 5704933443) (lf 5704933443)) (node (lf 3252619) (lf 8781559990880253329434) (lf 3252619) (lf 3252619))) (node (node (lf 385055) (lf 1117012563684425818) (lf 385055) (lf 385055)) (node (lf 12953460911) (lf 9150620988537844842550) (lf 12953460911) (lf 12953460911)) (node (lf 120410684874907) (lf 5682263784414951669772) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326251) (lf 8191327237512327004198) (lf 3326251) (lf 3326251))) (node (node (lf 30238650343447) (lf 1035944469373550616) (lf 30238650343447) (lf 30238650343447)) (node (lf 140200686117047) (lf 1026940568519524438) (lf 140200686117047) (lf 140200686117047)) (node (lf 1892455) (lf 7010438369321756573716) (lf 1892455) (lf 1892455)) (node (lf 3391835) (lf 7674737351848366751806) (lf 3391835) (lf 3391835))) (node (node (lf 12819095707) (lf 8412697168098940895260) (lf 12819095707) (lf 12819095707)) (node (lf 98531217821735768226848774) (lf 1103492971191943216) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 2007267) (lf 6272631657866327261206) (lf 2007267) (lf 2007267)) (lf 100064886702104))) (node (node (node (lf 13221798021) (lf 100064886964278) (lf 13221798021) (lf 13221798021)) (node (lf 97318390292645) (lf 1116987273641525292) (lf 97318390292645) (lf 97318390292645)) (node (lf 119311307530437) (lf 7010510420318724866056) (lf 119311307530437) (lf 119311307530437)) (node (lf 3244301) (lf 882806693040783396) (lf 3244301) (lf 3244301))) (node (node (lf 1695919) (lf 1026906483658555416) (lf 1695919) (lf 1695919)) (node (lf 1396180759362191382) (lf 1026926274868330560) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 1810645) (lf 6272568601973985820684) (lf 1810645) (lf 1810645)) (node (lf 3424567) (lf 891813893100847152) (lf 3424567) (lf 3424567))) (node (node (lf 1261021641035644936) (lf 774704900767809564) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 106115691389105) (lf 9150621013826612281444) (lf 106115691389105) (lf 106115691389105)) (node (lf 9076870067985174806694) (lf 6494001592850987663380) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3244399) (lf 8781623064364780814404) (lf 3244399) (lf 3244399))) (node (node (lf 11208532131) (lf 1035922479140667432) (lf 11208532131) (lf 11208532131)) (node (lf 48933703852041) (lf 1103496271203270726) (lf 48933703852041) (lf 48933703852041)) (node (lf 8121147479) (lf 7453250300183650320406) (lf 8121147479) (lf 8121147479)) (lf 85771235426332))) (node (node (node (lf 79790579942186610048679940) (lf 9060401224) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 3288719403) (lf 8486529189186280128556) (lf 3288719403) (lf 3288719403)) (node (lf 103367511432038939215151126) (lf 855785093397463048) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3277079) (lf 8781559996377811468324) (lf 3277079) (lf 3277079))) (node (node (lf 1450129) (lf 94562832187416) (lf 1450129) (lf 1450129)) (node (lf 9076653869361651925158) (lf 1035944469373550664) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1144036915530023070) (lf 7453223273088327909388) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3457347) (lf 7969903263730184568880) (lf 3457347) (lf 3457347))) (node (node (lf 981870491076804746) (lf 9150359765465805717532) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 15235326147) (lf 1103472078054785036) (lf 15235326147) (lf 15235326147)) (node (lf 7315693613) (lf 855785094202769428) (lf 7315693613) (lf 7315693613)) (lf 3449251)) (node (node (lf 6778298373) (lf 1035933474257109032) (lf 6778298373) (lf 6778298373)) (node (lf 12249052440094292082700) (lf 7674476113383164837896) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 206716307161176) (lf 8191210135125922136086) (lf 206716307161176) (lf 206716307161176)) (lf 1026906483658555403))))) (node (node (node (node (node (lf 286725) (lf 1116978478823964700) (lf 286725) (lf 286725)) (node (lf 125355869642914) (lf 119852807815208) (lf 125355869642914) (lf 125355869642914)) (node (lf 5436465223) (lf 6272559592575707807752) (lf 5436465223) (lf 5436465223)) (node (lf 16712130745) (lf 7453376400973216923670) (lf 16712130745) (lf 16712130745))) (node (node (lf 79174032212100) (lf 126450682888203) (lf 79174032212100) (lf 79174032212100)) (node (lf 4228243499) (lf 9372062976718496792620) (lf 4228243499) (lf 4228243499)) (node (lf 48934106603545) (lf 972878683709308936) (lf 48934106603545) (lf 48934106603545)) (node (lf 3522841) (lf 7453250308979743342630) (lf 3522841) (lf 3522841))) (node (node (lf 1812111379) (lf 1035922479140667416) (lf 1812111379) (lf 1812111379)) (node (lf 136902151184567) (lf 126450683002952) (lf 136902151184567) (lf 136902151184567)) (node (lf 1827033) (lf 828755799320117260) (lf 1827033) (lf 1827033)) (node (lf 3293511) (lf 882809992917844030) (lf 3293511) (lf 3293511))) (node (node (lf 1279072873654468628) (lf 819740899860201500) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 15235375299) (lf 1103489670777962516) (lf 15235375299) (lf 15235375299)) (node (lf 1648378493358686254) (lf 972878684514615316) (lf 1648378493358686254) (lf 1648378493358686254)) (lf 3219847))) (node (node (node (lf 1597575) (lf 125353654517800) (lf 1597575) (lf 1597575)) (node (lf 1035923583015338118) (lf 1026940568519524392) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14966972615) (lf 828744803935240200) (lf 14966972615) (lf 14966972615)) (node (lf 140204310388927) (lf 936849887898239002) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 80999653353768227677749252) (lf 119855827861590) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1450033) (lf 8486457137089800208438) (lf 1450033) (lf 1450033)) (node (lf 52232909840411) (lf 7969885227341442498568) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260711) (lf 7969849215037097885734) (lf 3260711) (lf 3260711))) (node (node (lf 5704491029) (lf 1144019866924613656) (lf 5704491029) (lf 5704491029)) (node (lf 1564735) (lf 1117009263874195540) (lf 1564735) (lf 1564735)) (node (lf 1859747) (lf 7674737324360576057356) (lf 1859747) (lf 1859747)) (node (lf 3391829) (lf 936859785516154954) (lf 3391829) (lf 3391829))) (node (node (lf 2080595991) (lf 954848888681562140) (lf 2080595991) (lf 2080595991)) (node (lf 1630279) (lf 134702523793446) (lf 1630279) (lf 1630279)) (node (lf 140203773452463) (lf 7969903248337021779988) (lf 140203773452463) (lf 140203773452463)) (lf 100064618266635))) (node (node (node (lf 2483200005) (lf 1026915279751708683) (lf 2483200005) (lf 2483200005)) (node (lf 26941055131685) (lf 7822284272944942678060) (lf 26941055131685) (lf 26941055131685)) (node (lf 14295916691) (lf 6272631650169745866760) (lf 14295916691) (lf 14295916691)) (node (lf 3514795) (lf 828755800930730020) (lf 3514795) (lf 3514795))) (node (node (lf 1302673) (lf 1117018061242564708) (lf 1302673) (lf 1302673)) (node (lf 12282388643) (lf 981890277923422272) (lf 12282388643) (lf 12282388643)) (node (lf 999919527894007962) (lf 828743704692031500) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3211569) (lf 7453340383171314171946) (lf 3211569) (lf 3211569))) (node (node (lf 84023517546408279781031942) (lf 126450683002904) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 864796144030826654) (lf 1117018059967332438) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 13208400238163494748198) (lf 6125012668180596998164) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3318163) (lf 8191264200311683235902) (lf 3318163) (lf 3318163))) (node (node (lf 1302685) (lf 9371972895929856196636) (lf 1302685) (lf 1302685)) (node (lf 126457663250566) (lf 134703731900490) (lf 126457663250566) (lf 126457663250566)) (node (lf 2023603) (lf 7674584207470803320854) (lf 2023603) (lf 2023603)) (lf 116557561364504))) (node (node (node (lf 581639) (lf 1116992772475125814) (lf 581639) (lf 581639)) (node (lf 103915460059277) (lf 8486457131592242069548) (lf 103915460059277) (lf 103915460059277)) (node (lf 121510330671253) (lf 7969741112153366380552) (lf 121510330671253) (lf 121510330671253)) (node (lf 3211535) (lf 1071957877390688292) (lf 3211535) (lf 3211535))) (node (node (lf 5435957261) (lf 100059182333976) (lf 5435957261) (lf 5435957261)) (node (lf 101717107859607) (lf 8486484164185122619456) (lf 101717107859607) (lf 101717107859607)) (node (lf 69825364451415) (lf 7674521151578461880332) (lf 69825364451415) (lf 69825364451415)) (node (lf 3473723) (lf 7305766433879904206896) (lf 3473723) (lf 3473723))) (node (node (lf 1269787) (lf 85767678656540) (lf 1269787) (lf 1269787)) (node (lf 12953559217) (lf 1103463281693196296) (lf 12953559217) (lf 12953559217)) (node (lf 16644882660) (lf 7453232284685629177876) (lf 16644882660) (lf 16644882660)) (node (lf 3482023) (lf 7969930299621600002122) (lf 3482023) (lf 3482023))) (node (node (lf 12013854883) (lf 954863182198259752) (lf 12013854883) (lf 12013854883)) (node (lf 14698537163) (lf 1103500669920936016) (lf 14698537163) (lf 14698537163)) (node (lf 7986798679) (lf 7674638250666331865110) (lf 7986798679) (lf 7986798679)) (lf 85770967253020)))) (node (node (node (node (lf 548875) (lf 94567328481320) (lf 548875) (lf 548875)) (node (lf 125355869642884) (lf 139646433034280) (lf 125355869642884) (lf 125355869642884)) (node (lf 6375989323) (lf 7231790284410349322248) (lf 6375989323) (lf 6375989323)) (node (lf 25502253148) (lf 7969903249436533407766) (lf 25502253148) (lf 25502253148))) (node (node (lf 9664798852) (lf 116557292945492) (lf 9664798852) (lf 9664798852)) (node (lf 7449600047) (lf 8412580088802280210486) (lf 7449600047) (lf 7449600047)) (node (lf 66526426865737) (lf 7305766411889671651336) (lf 66526426865737) (lf 66526426865737)) (node (lf 3277083) (lf 7453277330577507614758) (lf 3277083) (lf 3277083))) (node (node (lf 12013707411) (lf 100060390408216) (lf 12013707411) (lf 12013707411)) (node (lf 16644513974) (lf 1035947767908483144) (lf 16644513974) (lf 16644513974)) (node (lf 1810641) (lf 7453277316283856453644) (lf 1810641) (lf 1810641)) (node (lf 3457353) (lf 972881985465417790) (lf 3457353) (lf 3457353))) (node (node (lf 10537361557) (lf 9371765730346996776988) (lf 10537361557) (lf 10537361557)) (node (lf 5704851525) (lf 134702523662358) (lf 5704851525) (lf 5704851525)) (node (lf 1958119) (lf 7969849205141493235732) (lf 1958119) (lf 1958119)) (lf 3441021))) (node (node (node (lf 1335443) (lf 136348502523944) (lf 1335443) (lf 1335443)) (node (lf 26940786663461) (lf 1035953265466703912) (lf 26940786663461) (lf 26940786663461)) (node (lf 5436465225) (lf 7453160220494521352200) (lf 5436465225) (lf 5436465225)) (node (lf 140204243271870) (lf 7453367395972985421850) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 774698310208405636) (lf 126450683002891) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 35737416605737) (lf 1026920777310191670) (lf 35737416605737) (lf 35737416605737)) (node (lf 12765561280206010400794) (lf 7969903241739952013320) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3408169) (lf 7674737338654227218470) (lf 3408169) (lf 3408169))) (node (node (lf 85771907383428) (lf 125351037042712) (lf 85771907383428) (lf 85771907383428)) (node (lf 69823350956087) (lf 9150566961834990714964) (lf 69823350956087) (lf 69823350956087)) (node (lf 1603336999258325028) (lf 8191264172823892541452) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3539285) (lf 999913478834339920) (lf 3539285) (lf 3539285))) (node (node (lf 6375596055) (lf 9150539909450900865052) (lf 6375596055) (lf 6375596055)) (node (lf 56630151028807) (lf 1103496269055787046) (lf 56630151028807) (lf 56630151028807)) (node (lf 1712305) (lf 8191327227616722354196) (lf 1712305) (lf 1712305)) (lf 85763786211339))) (node (node (node (lf 11074084997) (lf 1116987274916986924) (lf 11074084997) (lf 11074084997)) (node (lf 59926403964965) (lf 8486367059599694495788) (lf 59926403964965) (lf 59926403964965)) (node (lf 1744981) (lf 7231862342004387381256) (lf 1744981) (lf 1744981)) (node (lf 3211529) (lf 828759099465662500) (lf 3211529) (lf 3211529))) (node (node (lf 1433739) (lf 85764591550488) (lf 1433739) (lf 1433739)) (node (lf 2523156) (lf 1144019866924679232) (lf 2523156) (lf 2523156)) (node (lf 6241869853) (lf 7453151215494289850380) (lf 6241869853) (lf 6241869853)) (node (lf 3391797) (lf 7969885246033140170794) (lf 3391797) (lf 3391797))) (node (node (lf 100065692762246) (lf 1035947767908483096) (lf 100065692762246) (lf 100065692762246)) (node (lf 9371810785588483047582) (lf 1144050653250650198) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 16577847527) (lf 6272631656766815633428) (lf 16577847527) (lf 16577847527)) (node (lf 3391845) (lf 7674737355146901635140) (lf 3391845) (lf 3391845))) (node (node (lf 1581201) (lf 819749693805658152) (lf 1581201) (lf 1581201)) (node (lf 40136939708425) (lf 134706147819630) (lf 40136939708425) (lf 40136939708425)) (node (lf 1108019663920054450) (lf 7231871356900223533078) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 119856096296984))) (node (node (node (lf 1630343) (lf 954868683447631936) (lf 1630343) (lf 1630343)) (node (lf 103915460010125) (lf 1026915279752052780) (lf 103915460010125) (lf 103915460010125)) (node (lf 9003002017000365523092) (lf 7453250292487068925960) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3326223) (lf 7969849213937586257956) (lf 3326223) (lf 3326223))) (node (node (lf 9731940489) (lf 5771690008) (lf 9731940489) (lf 9731940489)) (node (lf 105015642841239) (lf 9371972915721065496640) (lf 105015642841239) (lf 105015642841239)) (node (lf 12913288357382309134366) (lf 7453178237092054122508) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3309887) (lf 7453367408067613327408) (lf 3309887) (lf 3309887))) (node (node (lf 6107160603) (lf 1116978477548240924) (lf 6107160603) (lf 6107160603)) (node (lf 4765294659) (lf 1103489669972656136) (lf 4765294659) (lf 4765294659)) (node (lf 15235375275) (lf 7453250299084138692628) (lf 15235375275) (lf 15235375275)) (lf 3473779)) (node (node (lf 1351717) (lf 1035927976698888232) (lf 1351717) (lf 1351717)) (node (lf 5436432397) (lf 6124949611188743929864) (lf 5436432397) (lf 5436432397)) (node (lf 16712130791) (lf 891813891356016662) (lf 16712130791) (lf 16712130791)) (lf 954848888546885643)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9060286504) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 56628540153895) (lf 1035944469373550632) (lf 56628540153895) (lf 56628540153895)) (node (lf 7449862223) (lf 7969660047360073564168) (lf 7449862223) (lf 7449862223)) (node (lf 16376365244) (lf 7305658335394219212826) (lf 16376365244) (lf 16376365244))) (node (node (lf 352267) (lf 1026937269984591883) (lf 352267) (lf 352267)) (node (lf 16040468655) (lf 100061330079798) (lf 16040468655) (lf 16040468655)) (node (lf 12691760790363645214744) (lf 8191210127429340741640) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3490077) (lf 891813892429758502) (lf 3490077) (lf 3490077))) (node (node (lf 14161207443) (lf 1144014369366392856) (lf 14161207443) (lf 14161207443)) (node (lf 21072691242) (lf 1117018059967332424) (lf 21072691242) (lf 21072691242)) (node (lf 6913040483) (lf 882806691430170636) (lf 6913040483) (lf 6913040483)) (node (lf 3440973) (lf 936856486981271620) (lf 3440973) (lf 3440973))) (node (node (lf 103914386186389) (lf 9150449837458353291292) (lf 103914386186389) (lf 103914386186389)) (node (lf 125908377182403) (lf 1103496267982045206) (lf 125908377182403) (lf 125908377182403)) (node (lf 17114718439) (lf 7969876226739257507860) (lf 17114718439) (lf 17114718439)) (lf 3359103))) (node (node (node (lf 1089541) (lf 94567060275244) (lf 1089541) (lf 1089541)) (node (lf 1333088032240467976) (lf 1144040757645852712) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 1728595) (lf 6125012661583527231496) (lf 1728595) (lf 1728595)) (node (lf 3187075) (lf 7674755346455666966554) (lf 3187075) (lf 3187075))) (node (node (lf 385041) (lf 139647305891926) (lf 385041) (lf 385041)) (node (lf 11215908654132681342992) (lf 8412697182392592056374) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 122610245066955) (lf 8191327221019652587528) (lf 122610245066955) (lf 122610245066955)) (node (lf 3195179) (lf 7969903258232626429990) (lf 3195179) (lf 3195179))) (node (node (lf 954848892909928580) (lf 116554004594712) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 8523341879) (lf 9150621005030519259220) (lf 8523341879) (lf 8523341879)) (node (lf 15369789605) (lf 6124994653782087483412) (lf 15369789605) (lf 15369789605)) (node (lf 3178841) (lf 7453367415764194721854) (lf 3178841) (lf 3178841))) (node (node (lf 1564831) (lf 1035913683047989276) (lf 1564831) (lf 1564831)) (node (lf 56630687948871) (lf 1103489672254357546) (lf 56630687948871) (lf 56630687948871)) (node (lf 811091) (lf 7305604289999667413014) (lf 811091) (lf 811091)) (lf 94567060045848))) (node (node (node (lf 13221601413) (lf 954863185621057590) (lf 13221601413) (lf 13221601413)) (node (lf 11068532859376786292772) (lf 981879282807144492) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 12544182333624451366932) (lf 7969732104954111623176) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3326217) (lf 7674638258362913259556) (lf 3326217) (lf 3326217))) (node (node (lf 1695879) (lf 954848888546885656) (lf 1695879) (lf 1695879)) (node (lf 34638307581975) (lf 9150539929242110165056) (lf 34638307581975) (lf 34638307581975)) (node (lf 1810651) (lf 8781316788803793485836) (lf 1810651) (lf 1810651)) (node (lf 3522869) (lf 8781559999676346351658) (lf 3522869) (lf 3522869))) (node (node (lf 48929945346069) (lf 1144039658134208536) (lf 48929945346069) (lf 48929945346069)) (node (lf 21475369022) (lf 9150621008329054142554) (lf 21475369022) (lf 21475369022)) (node (lf 15503777959) (lf 7305649324896429572116) (lf 15503777959) (lf 15503777959)) (node (lf 3539301) (lf 7969930296323065118788) (lf 3539301) (lf 3539301))) (node (node (lf 2885984291) (lf 94563771711528) (lf 2885984291) (lf 2885984291)) (node (lf 48933703852101) (lf 1103496271069052996) (lf 48933703852101) (lf 48933703852101)) (node (lf 2023543) (lf 7969741119849947774998) (lf 2023543) (lf 2023543)) (lf 126453166161944))) (node (node (node (lf 22541666230281) (lf 1035933474257109003) (lf 22541666230281) (lf 22541666230281)) (node (lf 846771849111306380) (lf 8412697176895033917484) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 48934106488855) (lf 7305703361494888349704) (lf 48934106488855) (lf 48934106488855)) (node (lf 3162391) (lf 7674737337554715590692) (lf 3162391) (lf 3162391))) (node (node (lf 1187977) (lf 136347495235608) (lf 1187977) (lf 1187977)) (node (lf 135802505322647) (lf 116554004594760) (lf 135802505322647) (lf 135802505322647)) (node (lf 17114587343) (lf 828752500785184780) (lf 17114587343) (lf 17114587343)) (node (lf 3440961) (lf 7969885249331675054128) (lf 3440961) (lf 3440961))) (node (node (lf 711654513434574986) (lf 7822194192156302082076) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 13356277955) (lf 1103500665089097736) (lf 13356277955) (lf 13356277955)) (node (lf 15168258218) (lf 7453277320681902964756) (lf 15168258218) (lf 15168258218)) (lf 3375481)) (node (node (lf 2751766533) (lf 105558888153128) (lf 2751766533) (lf 2751766533)) (node (lf 6241787917) (lf 7231754255613330292744) (lf 6241787917) (lf 6241787917)) (node (lf 16577781943) (lf 7305766419586253045782) (lf 16577781943) (lf 16577781943)) (lf 85771235803164)))) (node (node (node (node (lf 1335429) (lf 5771689995) (lf 1335429) (lf 1335429)) (node (lf 88859811120682653817520134) (lf 125351037157416) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 16040730831) (lf 6051207670890045292552) (lf 16040730831) (lf 16040730831)) (node (lf 1720444884563640382) (lf 828755800259641370) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1400971) (lf 1117009263874179083) (lf 1400971) (lf 1400971)) (node (lf 12819226791) (lf 1144014369366540342) (lf 12819226791) (lf 12819226791)) (node (lf 16644776148) (lf 7969876220142187741192) (lf 16644776148) (lf 16644776148)) (node (lf 3309861) (lf 999900283486847014) (lf 3309861) (lf 3309861))) (node (node (lf 1220629) (lf 981890277923356696) (lf 1220629) (lf 1220629)) (node (lf 12953559213) (lf 1144050653250650184) (lf 12953559213) (lf 12953559213)) (node (lf 15369789635) (lf 972878683977744396) (lf 15369789635) (lf 15369789635)) (node (lf 3178833) (lf 936857586492899398) (lf 3178833) (lf 3178833))) (node (node (lf 12684861581) (lf 981870486714122268) (lf 12684861581) (lf 12684861581)) (node (lf 125357547602052) (lf 1103492969715548186) (lf 125357547602052) (lf 125357547602052)) (node (lf 16040911055) (lf 7969885233938512265236) (lf 16040911055) (lf 16040911055)) (lf 3506559))) (node (node (node (lf 4630585349) (lf 94563771711499) (lf 4630585349) (lf 4630585349)) (node (lf 11745468587) (lf 819749695953223724) (lf 11745468587) (lf 11745468587)) (node (lf 6107619411) (lf 7453178234893030866952) (lf 6107619411) (lf 6107619411)) (node (lf 3293443) (lf 828753601907441700) (lf 3293443) (lf 3293443))) (node (node (lf 647199) (lf 1144034160575987723) (lf 647199) (lf 647199)) (node (lf 12953460909) (lf 9371981917422762115126) (lf 12953460909) (lf 12953460909)) (node (lf 999920078253867210) (lf 6051198665889813790732) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3375405) (lf 828759099868315690) (lf 3375405) (lf 3375405))) (node (node (lf 47830836387863) (lf 1117009263874179096) (lf 47830836387863) (lf 47830836387863)) (node (lf 140200686117039) (lf 1035947767908483158) (lf 140200686117039) (lf 140200686117039)) (node (lf 61029808365607) (lf 7231799298206673846292) (lf 61029808365607) (lf 61029808365607)) (node (lf 3440987) (lf 7969885257028256448574) (lf 3440987) (lf 3440987))) (node (node (lf 14966579355) (lf 8486484144393913319452) (lf 14966579355) (lf 14966579355)) (node (lf 98531217821735768159698950) (lf 1103500667773452336) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2007251) (lf 6493992586751244533782) (lf 2007251) (lf 2007251)) (lf 9060286488))) (node (node (node (lf 1105927) (lf 981884783653765174) (lf 1105927) (lf 1105927)) (node (lf 103915728511147) (lf 1144008871808401452) (lf 103915728511147) (lf 103915728511147)) (node (lf 117112149942421) (lf 7231871349203642138632) (lf 117112149942421) (lf 117112149942421)) (node (lf 3260685) (lf 891813892295540772) (lf 3260685) (lf 3260685))) (node (node (lf 7600842271574581133446) (lf 1035913683047514136) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 101717107957927) (lf 1035933474257289280) (lf 101717107957927) (lf 101717107957927)) (node (lf 1810589) (lf 6493929530858903093260) (lf 1810589) (lf 1810589)) (node (lf 3522871) (lf 909828291610361904) (lf 3522871) (lf 3522871))) (node (node (lf 1261056275853262868) (lf 819740897712603164) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 12953575609) (lf 9371981942711529554020) (lf 12953575609) (lf 12953575609)) (node (lf 1892581) (lf 828753600833699860) (lf 1892581) (lf 1892581)) (node (lf 3260783) (lf 7969930297422576746566) (lf 3260783) (lf 3260783))) (node (node (lf 11476967587) (lf 1116987273641295912) (lf 11476967587) (lf 11476967587)) (node (lf 12101460473106039095364) (lf 1103500669249847366) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 8121147447) (lf 7969759134248457289750) (lf 8121147447) (lf 8121147447)) (lf 774704900767711243))) (node (node (node (lf 79791760533807327459983364) (lf 9328836680) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3288719399) (lf 9150611975841031946284) (lf 3288719399) (lf 3288719399)) (node (lf 103367511405016791359471638) (lf 882806691161735176) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3293463) (lf 7969930278730879074340) (lf 3293463) (lf 3293463))) (node (node (lf 1712273) (lf 954857684640038936) (lf 1712273) (lf 1712273)) (node (lf 9076653869361651925142) (lf 1117009263874179144) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14967087321) (lf 7969732107153134878732) (lf 14967087321) (lf 14967087321)) (node (lf 3162439) (lf 8191264192615101841456) (lf 3162439) (lf 3162439))) (node (node (lf 981871590588432522) (lf 9371720694350722990108) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 13624729795) (lf 134702523580428) (lf 13624729795) (lf 13624729795)) (node (lf 892973) (lf 882806691967041556) (lf 892973) (lf 892973)) (lf 3473785)) (node (node (lf 88255274378863047984037892) (lf 1116998268757737512) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12249124504285802479628) (lf 7969624018563054534664) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 25233924214) (lf 7305793441184017317910) (lf 25233924214) (lf 25233924214)) (lf 1026906486276390940))))) (node (node (node (node (node (lf 548869) (lf 1144000075715018763) (lf 548869) (lf 548869)) (node (lf 1026915284114751620) (lf 125351037042728) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6376005711) (lf 6493920521460625080328) (lf 6376005711) (lf 6376005711)) (node (lf 16711884985) (lf 7674737329858134196246) (lf 16711884985) (lf 16711884985))) (node (node (lf 79174032212100) (lf 136348502523976) (lf 79174032212100) (lf 79174032212100)) (node (lf 7449468971) (lf 864791188845625398) (lf 7449468971) (lf 7449468971)) (node (lf 66526426882121) (lf 999900281473581064) (lf 66526426882121) (lf 66526426882121)) (node (lf 3162395) (lf 7969759143044550311974) (lf 3162395) (lf 3162395))) (node (node (lf 1812127763) (lf 1116987273641295896) (lf 1812127763) (lf 1812127763)) (node (lf 12886417590) (lf 136347495612488) (lf 12886417590) (lf 12886417590)) (node (lf 1827025) (lf 7453250294686092181516) (lf 1827025) (lf 1827025)) (node (lf 3342663) (lf 891817192172601406) (lf 3342663) (lf 3342663))) (node (node (lf 1279072873654468620) (lf 8412535038512355262492) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 1613893) (lf 1103492969312894996) (lf 1613893) (lf 1613893)) (node (lf 1648386740299874350) (lf 999900282278887444) (lf 1648386740299874350) (lf 1648386740299874350)) (lf 3375485))) (node (node (node (lf 1204363) (lf 126452897726504) (lf 1204363) (lf 1204363)) (node (lf 1035927981061849222) (lf 1035947767908483112) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16040714439) (lf 7010438362724686807048) (lf 16040714439) (lf 16040714439)) (node (lf 140204310257855) (lf 972878684917268506) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 95118293049477) (lf 119856096297046) (lf 95118293049477) (lf 95118293049477)) (node (lf 26941189365801) (lf 9150539923744552026166) (lf 26941189365801) (lf 26941189365801)) (node (lf 12765570287955625001034) (lf 8191246156226359771144) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3309863) (lf 7305793449980110340134) (lf 3309863) (lf 3309863))) (node (node (lf 83418980732527781374738436) (lf 116553870278680) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4362592311) (lf 1144030862041071700) (lf 4362592311) (lf 4362592311)) (node (lf 1876069) (lf 7969885229540465754124) (lf 1876069) (lf 1876069)) (node (lf 3424597) (lf 999910180299456586) (lf 3424597) (lf 3424597))) (node (node (lf 4228112411) (lf 8043735265026314502172) (lf 4228112411) (lf 4228112411)) (node (lf 43435608825923) (lf 1103489671985922086) (lf 43435608825923) (lf 43435608825923)) (node (lf 1958097) (lf 8191264177221939052564) (lf 1958097) (lf 1958097)) (lf 9060401163))) (node (node (node (lf 4630683653) (lf 1026915282369413164) (lf 4630683653) (lf 4630683653)) (node (lf 26941055131661) (lf 864785692227010604) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698569923) (lf 6493992579054663139336) (lf 14698569923) (lf 14698569923)) (node (lf 3547567) (lf 7305676355290286866468) (lf 3547567) (lf 3547567))) (node (node (lf 1433745) (lf 1117019159478976523) (lf 1433745) (lf 1433745)) (node (lf 12282388627) (lf 1026926274868215872) (lf 12282388627) (lf 12282388627)) (node (lf 1810525) (lf 7010429357724455305228) (lf 1810525) (lf 1810525)) (node (lf 3244337) (lf 7969849217236121141290) (lf 3244337) (lf 3244337))) (node (node (lf 100615985488019) (lf 136347495612440) (lf 100615985488019) (lf 100615985488019)) (node (lf 1144019871287656622) (lf 1144039658134208598) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 16040911075) (lf 7305604288900155785236) (lf 16040911075) (lf 16040911075)) (node (lf 3342687) (lf 8781560010671462629438) (lf 3342687) (lf 3342687))) (node (node (lf 1581215) (lf 9150620974244193681436) (lf 1581215) (lf 1581215)) (node (lf 1035941177349128326) (lf 134704134553680) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1859795) (lf 7969732112650693017622) (lf 1859795) (lf 1859795)) (lf 9060401176))) (node (node (node (lf 1122439) (lf 1144014369970962486) (lf 1122439) (lf 1122439)) (node (lf 103915728511141) (lf 9150539918246993887276) (lf 103915728511141) (lf 103915728511141)) (node (lf 9003002018649834406084) (lf 8191102041038283653128) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3244303) (lf 7231979450987862016036) (lf 3244303) (lf 3244303))) (node (node (lf 3288473609) (lf 105557411561496) (lf 3288473609) (lf 3288473609)) (node (lf 135802102669479) (lf 9371927879724791709760) (lf 135802102669479) (lf 135802102669479)) (node (lf 69825364451407) (lf 7969669056758351577100) (lf 69825364451407) (lf 69825364451407)) (node (lf 3506491) (lf 7453340386469849055280) (lf 3506491) (lf 3506491))) (node (node (lf 2080612379) (lf 981870486713860124) (lf 2080612379) (lf 2080612379)) (node (lf 12953526449) (lf 1103472077786349576) (lf 12953526449) (lf 12953526449)) (node (lf 16040878283) (lf 7674593213570546450452) (lf 16040878283) (lf 16040878283)) (node (lf 3359091) (lf 8191327257303536304202) (lf 3359091) (lf 3359091))) (node (node (lf 15235080355) (lf 100061329932328) (lf 15235080355) (lf 15235080355)) (node (lf 14698504387) (lf 1103512764549021776) (lf 14698504387) (lf 14698504387)) (node (lf 7986798647) (lf 7969786155846221561878) (lf 7986798647) (lf 7986798647)) (lf 85766739034123)))) (node (node (node (node (lf 286739) (lf 100064618266664) (lf 286739) (lf 286739)) (node (lf 1368103) (lf 116554004594728) (lf 1368103) (lf 1368103)) (node (lf 7449731147) (lf 7305577260705321746440) (lf 7449731147) (lf 7449731147)) (node (lf 2007261) (lf 7969930271034297679894) (lf 2007261) (lf 2007261))) (node (node (lf 1138699) (lf 116557561380948) (lf 1138699) (lf 1138699)) (node (lf 11879702699) (lf 8486367065097252634678) (lf 11879702699) (lf 11879702699)) (node (lf 48933972287513) (lf 7453340364479616499720) (lf 48933972287513) (lf 48933972287513)) (node (lf 3293467) (lf 7969786164642314584102) (lf 3293467) (lf 3293467))) (node (node (lf 14161191059) (lf 954863182198259736) (lf 14161191059) (lf 14161191059)) (node (lf 136352328261814) (lf 1117012562409111624) (lf 136352328261814) (lf 136352328261814)) (node (lf 1777873) (lf 7674638245168773726220) (lf 1777873) (lf 1777873)) (node (lf 3195211) (lf 1071961177267748926) (lf 3195211) (lf 3195211))) (node (node (lf 10537361549) (lf 7822284264148849655836) (lf 10537361549) (lf 10537361549)) (node (lf 6778593349) (lf 1103489670912180246) (lf 6778593349) (lf 6778593349)) (node (lf 2089199) (lf 7305793440084505690132) (lf 2089199) (lf 2089199)) (lf 3473789))) (node (node (node (lf 1597587) (lf 136347495235595) (lf 1597587) (lf 1597587)) (node (lf 22542605918217) (lf 1117018059967332392) (lf 22542605918217) (lf 22542605918217)) (node (lf 1513254010252492816) (lf 7674521149379438624776) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 140204243140798) (lf 7453376403172240179226) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 774704907479523466) (lf 136348502523990) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 35737416605713) (lf 1035927976699150390) (lf 35737416605713) (lf 35737416605713)) (node (lf 12765570287405265141786) (lf 8191264170624869285896) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3424553) (lf 7969885243834116915238) (lf 3424553) (lf 3424553))) (node (node (lf 954848892909928580) (lf 126450682888216) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 69823350956063) (lf 8486529211176512684116) (lf 69823350956063) (lf 69823350956063)) (node (lf 13134568224772871192612) (lf 8781559983183671934988) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3359063) (lf 1071971072872398928) (lf 3359063) (lf 3359063))) (node (node (lf 6375858207) (lf 9371900838335818137628) (lf 6375858207) (lf 6375858207)) (node (lf 56630687899719) (lf 1103500667102363686) (lf 56630687899719) (lf 56630687899719)) (node (lf 15973613744) (lf 6051225692985136201750) (lf 15973613744) (lf 15973613744)) (lf 85771235328024))) (node (node (node (lf 13221568645) (lf 1144008871808172043) (lf 13221568645) (lf 13221568645)) (node (lf 59926403964941) (lf 9150449846254446313516) (lf 59926403964941) (lf 59926403964941)) (node (lf 48933972254741) (lf 7305649318299359805448) (lf 48933972254741) (lf 48933972254741)) (node (lf 3227913) (lf 7231916400593078714404) (lf 3227913) (lf 3227913))) (node (node (lf 1695883) (lf 774704900767711256) (lf 1695883) (lf 1695883)) (node (lf 20669825044) (lf 954868679890862144) (lf 20669825044) (lf 20669825044)) (node (lf 761941) (lf 7674512144379207122956) (lf 761941) (lf 761941)) (node (lf 3424565) (lf 7674755355251759988778) (lf 3424565) (lf 3424565))) (node (node (lf 100066162565254) (lf 1144034160575987736) (lf 100066162565254) (lf 100066162565254)) (node (lf 1144019320927797406) (lf 8486529214475047567450) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 16040911047) (lf 6493992585651732906004) (lf 16040911047) (lf 16040911047)) (node (lf 3424613) (lf 7969885260326791331908) (lf 3424613) (lf 3424613))) (node (node (lf 105563720745104) (lf 864785690750451752) (lf 105563720745104) (lf 105563720745104)) (node (lf 48933703852103) (lf 1103492972131467326) (lf 48933703852103) (lf 48933703852103)) (node (lf 2040053) (lf 7305658333195195957270) (lf 2040053) (lf 2040053)) (lf 125351036649483))) (node (node (node (lf 1122313) (lf 105558888153099) (lf 1122313) (lf 1122313)) (node (lf 846773498580123812) (lf 1035922479141011500) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 9003002018649834291348) (lf 7969759126551875895304) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3178773) (lf 7305793448880598712356) (lf 3178773) (lf 3178773))) (node (node (lf 1187981) (lf 119852807553048) (lf 1187981) (lf 1187981)) (node (lf 100617327796375) (lf 9150620994035402981440) (lf 100617327796375) (lf 100617327796375)) (node (lf 105785658223678075989245982) (lf 6125057699778824273932) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3350935) (lf 7969876242132420296752) (lf 3350935) (lf 3350935))) (node (node (lf 85232590831888008332066826) (lf 1144000075715117084) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 5033730115) (lf 1103490769484300296) (lf 5033730115) (lf 5033730115)) (node (lf 15973761226) (lf 7969759133148945661972) (lf 15973761226) (lf 15973761226)) (lf 3506547)) (node (node (lf 2751766563) (lf 1144014369366392872) (lf 2751766563) (lf 2751766563)) (node (lf 7315480645) (lf 6272523563778688778248) (lf 7315480645) (lf 7315480645)) (node (lf 16712130743) (lf 909828289865531414) (lf 16712130743) (lf 16712130743)) (lf 954848892238331932)))) (node (node (node (node (lf 1106053) (lf 116557292929064) (lf 1106053) (lf 1106053)) (node (lf 56628540203047) (lf 1117009263874179112) (lf 56628540203047) (lf 56628540203047)) (node (lf 14027448523) (lf 8191020976244990836744) (lf 14027448523) (lf 14027448523)) (node (lf 2089087) (lf 7453232287984164061210) (lf 2089087) (lf 2089087))) (node (node (lf 614411) (lf 1026937272601968724) (lf 614411) (lf 614411)) (node (lf 11745452199) (lf 1026920777310076982) (lf 11745452199) (lf 11745452199)) (node (lf 103972048106303450790821912) (lf 7305793433487435923464) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3522845) (lf 909828290939273254) (lf 3522845) (lf 3522845))) (node (node (lf 12013756563) (lf 105557948629016) (lf 12013756563) (lf 12013756563)) (node (lf 21072691226) (lf 1144039658134208584) (lf 21072691226) (lf 21072691226)) (node (lf 6913024067) (lf 891813890684928012) (lf 6913024067) (lf 6913024067)) (node (lf 3457357) (lf 972885284000301124) (lf 3457357) (lf 3457357))) (node (node (lf 10537312397) (lf 9371810766343270563868) (lf 10537312397) (lf 10537312397)) (node (lf 125908377182341) (lf 1103500666028621846) (lf 125908377182341) (lf 125908377182341)) (node (lf 17114718415) (lf 8191237155624174780436) (lf 17114718415) (lf 17114718415)) (lf 3383707))) (node (node (node (lf 872488965) (lf 954857684640038923) (lf 872488965) (lf 872488965)) (node (lf 1333091880732491784) (lf 1144050653250650152) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 5839167571) (lf 7010456377123196321800) (lf 5839167571) (lf 5839167571)) (node (lf 3195139) (lf 7969903251635556663322) (lf 3195139) (lf 3195139))) (node (node (lf 647185) (lf 1026940568519524363) (lf 647185) (lf 647185)) (node (lf 11215908654132681310224) (lf 9150611981338590085174) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 122610245066907) (lf 8781623031379431981064) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244331) (lf 8781559997477323096102) (lf 3244331) (lf 3244331))) (node (node (lf 116558702747780) (lf 981901273039798296) (lf 116558702747780) (lf 116558702747780)) (node (lf 8523341855) (lf 9371981933915436531796) (lf 8523341855) (lf 8523341855)) (node (lf 15369543845) (lf 6272568606372032331796) (lf 15369543845) (lf 15369543845)) (node (lf 3277145) (lf 7969876249829001691198) (lf 3277145) (lf 3277145))) (node (node (lf 1826975) (lf 1116978477548617756) (lf 1826975) (lf 1826975)) (node (lf 98530627489893313900199942) (lf 1103512761998884906) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 203417570787410) (lf 7453178242589612261398) (lf 203417570787410) (lf 203417570787410)) (lf 94560952975371))) (node (node (node (lf 11074183301) (lf 954863185889493046) (lf 11074183301) (lf 11074183301)) (node (lf 11068532857727317475340) (lf 1026915279751938092) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 12544200348022960848916) (lf 8191093033839028895752) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 3178765) (lf 7969786163542802956324) (lf 3178765) (lf 3178765))) (node (node (lf 1433759) (lf 85767678558232) (lf 1433759) (lf 1433759)) (node (lf 1396180759832092710) (lf 9371900858127027437632) (lf 1396180759832092710) (lf 1396180759832092710)) (node (lf 14832853205) (lf 6051207673089068548108) (lf 14832853205) (lf 14832853205)) (node (lf 3359031) (lf 855785096081817648) (lf 3359031) (lf 3359031))) (node (node (lf 48929945346057) (lf 1117019159478976536) (lf 48929945346057) (lf 48929945346057)) (node (lf 21475369008) (lf 9371981937213971415130) (lf 21475369008) (lf 21475369008)) (node (lf 131407143526599) (lf 7453223277486374420500) (lf 131407143526599) (lf 131407143526599)) (node (lf 3359079) (lf 8191291225207982391364) (lf 3359079) (lf 3359079))) (node (node (lf 2886000675) (lf 981879282806915112) (lf 2886000675) (lf 2886000675)) (node (lf 44535120437257) (lf 1103500669115629636) (lf 44535120437257) (lf 44535120437257)) (node (lf 8523817079) (lf 6494019608349008805910) (lf 8523817079) (lf 8523817079)) (lf 136348502523928))) (node (node (node (lf 40133852274697) (lf 1116998268757737483) (lf 40133852274697) (lf 40133852274697)) (node (lf 846773498580074636) (lf 8486484153190006341676) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 52232641372183) (lf 7453277314084833198088) (lf 52232641372183) (lf 52232641372183)) (node (lf 3211543) (lf 7969885242734605287460) (lf 3211543) (lf 3211543))) (node (node (lf 11879456905) (lf 139646432772120) (lf 11879456905) (lf 11879456905)) (node (lf 135801968320663) (lf 981901273039798344) (lf 135801968320663) (lf 135801968320663)) (node (lf 17114587295) (lf 7010501415318493364236) (lf 17114587295) (lf 17114587295)) (node (lf 3522881) (lf 8191246178216592326704) (lf 3522881) (lf 3522881))) (node (node (lf 8043492070650799079562) (lf 774704903586414620) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 13624713411) (lf 1103503963624030216) (lf 13624713411) (lf 13624713411)) (node (lf 130857051963562) (lf 7674638249566820237332) (lf 130857051963562) (lf 130857051963562)) (lf 3408249)) (node (node (lf 6778331173) (lf 981890277923356712) (lf 6778331173) (lf 6778331173)) (node (lf 7315529741) (lf 7305541231908302716936) (lf 7315529741) (lf 7315529741)) (node (lf 1144050661371723958) (lf 7453340372176197894166) (lf 1144050661371723958) (lf 1144050661371723958)) (lf 981870486713761803)))) (node (node (node (node (lf 1597573) (lf 119852807553035) (lf 1597573) (lf 1597573)) (node (lf 88859811120685952419553286) (lf 126450683002920) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 13893198023) (lf 6124994647185017716744) (lf 13893198023) (lf 13893198023)) (node (lf 1720444884563509310) (lf 7453250302382673575962) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1663115) (lf 1117009265149542484) (lf 1663115) (lf 1663115)) (node (lf 16040452263) (lf 954863182332723254) (lf 16040452263) (lf 16040452263)) (node (lf 1794139) (lf 8191237149027105013768) (lf 1794139) (lf 1794139)) (node (lf 3162407) (lf 1071957877524906022) (lf 3162407) (lf 3162407))) (node (node (lf 1946361877) (lf 1026926274868150296) (lf 1946361877) (lf 1946361877)) (node (lf 12953559197) (lf 981901273039814740) (lf 12953559197) (lf 12953559197)) (node (lf 15369789603) (lf 7231979437793722482700) (lf 15369789603) (lf 15369789603)) (node (lf 3244369) (lf 972886383511928902) (lf 3244369) (lf 3244369))) (node (node (lf 14832345229) (lf 1026906483658915868) (lf 14832345229) (lf 14832345229)) (node (lf 1026937276495052932) (lf 134702523777060) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040911023) (lf 8191246162823429537812) (lf 16040911023) (lf 16040911023)) (lf 3539327))) (node (node (node (lf 1409392645) (lf 94567328825388) (lf 1409392645) (lf 1409392645)) (node (lf 11611234467) (lf 8412535047308448284716) (lf 11611234467) (lf 11611234467)) (node (lf 6107586627) (lf 7674539163777948139528) (lf 6107586627) (lf 6107586627)) (node (lf 3318163) (lf 7305658340891777351716) (lf 3318163) (lf 3318163))) (node (node (lf 81605370723245044590002182) (lf 1144034161448697946) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879686289) (lf 9372062982216054931510) (lf 11879686289) (lf 11879686289)) (node (lf 999920078253867162) (lf 6124985642184786214924) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3440941) (lf 7453277332776530870314) (lf 3440941) (lf 3440941))) (node (node (lf 47832447000599) (lf 1144030862041055256) (lf 47832447000599) (lf 47832447000599)) (node (lf 140200686117023) (lf 1117012562409111638) (lf 140200686117023) (lf 140200686117023)) (node (lf 56631493189671) (lf 7305586274501646270484) (lf 56631493189671) (lf 56631493189671)) (node (lf 3490139) (lf 8191246185913173721150) (lf 3490139) (lf 3490139))) (node (node (lf 12819095703) (lf 9150566931048665137180) (lf 12819095703) (lf 12819095703)) (node (lf 113263053914246) (lf 134702926594110) (lf 113263053914246) (lf 113263053914246)) (node (lf 2007219) (lf 828752501456273430) (lf 2007219) (lf 2007219)) (lf 4832034827))) (node (node (node (lf 73735) (lf 1026920779927552054) (lf 73735) (lf 73735)) (node (lf 97318390292621) (lf 954857684774584364) (lf 97318390292621) (lf 97318390292621)) (node (lf 121510599237829) (lf 7305658325498614562824) (lf 121510599237829) (lf 121510599237829)) (node (lf 3293453) (lf 909828290805055524) (lf 3293453) (lf 3293453))) (node (node (lf 1187857) (lf 1116978477548142616) (lf 1187857) (lf 1187857)) (node (lf 105015777091751) (lf 1116998268757917760) (lf 105015777091751) (lf 105015777091751)) (node (lf 14832803997) (lf 7231799293808627335180) (lf 14832803997) (lf 14832803997)) (node (lf 3359035) (lf 936849889374634032) (lf 3359035) (lf 3359035))) (node (node (lf 10330573011789929414664) (lf 864776894657396764) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12953575601) (lf 9372063007504822370404) (lf 12953575601) (lf 12953575601)) (node (lf 16711999717) (lf 7010510426915794632724) (lf 16711999717) (lf 16711999717)) (node (lf 3285391) (lf 8191291226307494019142) (lf 3285391) (lf 3285391))) (node (node (lf 12013838499) (lf 1144008871808172072) (lf 12013838499) (lf 12013838499)) (node (lf 12101460469257547055112) (lf 1103503967784779846) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 8523800679) (lf 828759098526138390) (lf 8523800679) (lf 8523800679)) (lf 774704907143184412))) (node (node (node (lf 79791760605864921497911300) (lf 125353386082376) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 4228259887) (lf 9371972904725949218860) (lf 4228259887) (lf 4228259887)) (node (lf 1777753) (lf 891813890416492552) (lf 1777753) (lf 1777753)) (node (lf 3326231) (lf 8191327236412815376420) (lf 3326231) (lf 3326231))) (node (node (lf 14027202705) (lf 94563771711512) (lf 14027202705) (lf 14027202705)) (node (lf 9076626847213796245654) (lf 1144030862041055304) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14967087313) (lf 8781388846397831544844) (lf 14967087313) (lf 14967087313)) (node (lf 3211591) (lf 8781560002974881234992) (lf 3211591) (lf 3211591))) (node (node (lf 1286173) (lf 7084369465202851627036) (lf 1286173) (lf 1286173)) (node (lf 14161600707) (lf 1103489670241091596) (lf 14161600707) (lf 14161600707)) (node (lf 1957999) (lf 891813891221798932) (lf 1957999) (lf 1957999)) (lf 3506553)) (node (node (lf 125905692565667) (lf 1144019866924613672) (lf 125905692565667) (lf 125905692565667)) (node (lf 12249124504285399777292) (lf 5534689829625983565832) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 206716307161176) (lf 7453367393773962166294) (lf 206716307161176) (lf 206716307161176)) (lf 1035913683047514123))))))
set_option maxRecDepth 524288 in
private def p32217 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16c1ce510986ce073a824c0bf2092050a883c06b05220372880c1a701264402882c0530161440e16a86a6a203041c87fc2d5210943f605f866b0e8a1d842c450fba1121ada87cc40300be0dc41e883b88ccf199c05f50f781e609da333c667211201fa87ac555078919b633680be8c77017c31d50f38cc602fa106c20d043543c6303830a8ed31e2c3b485b6a1df0dd4231839aa1db015c09650eb80be08bc01d807aa0af4224363503180a202aa353c05f20ae1d143538219001e0014818505780be194c33e9056a08f411c10f50e984860b0a873d04b0d1543963a286b8a1c70424870414d80d20532870c0690382052a86fc35d062143760848148a1b7042486cc0690366052a383c6ef0e0d435e85190d59ffa0b2a831d063017d434e0ee8202a1a3199405f50cf81e20b0a866c1db2079432e02f80e1014a01f4864d0890cb5431e0838140a18b0a4c1a550c3855a0d5a860c32b06a53e563cc86e18f161b82025c06700963e5285fc2cd0daa1be43c090a2a17b181c18850bb80da10641dfc375077d42e635c87450cbd42de0788269058541b604c80f104d241b285ac7790de942ce1959082a163019c07a808aa15f1ddc85150ad8522088a855c5fd215318343bb878b0f11429e36886b18eca1ac2852c06902120532322c6450e55428e2eb85fca1431e6439dc78b0e7540362ee900ca13f0cac7d7c3551f5e1bca3bcc77b0ef1427633580be8e4b1e2c3924faf8f161b8418b46b38d663ebc158506b83ae41ac812509b81de40723cac7970f2a4002338c6710f0a1932320c0ed0c81052603481bf029142661ae80f5039d425e3c186b2a12b01347cd509380ce03e4045509183ae150c110508f8ee61a8a846c1bf21170b840a750898ee6193a0a7c069029d41de031823120ed421e28785aea10b018405f90490289420e1658feb062d1b7e3cb86dea10303641a7507f859641f67fe85fca0a302640564659a0a2196283dc6b520a34144159507980963e6a83bc03900f541d63c28658a04340841594f858b6e18347c28766a0e7198c0b680be8c93192430f50718c924002837c52b205316dc814874aa0db014c054505b812a018c0eb905b20d708ec834c6a120cf1e1435a5047a08e1a8a832c06320b5418e33187830cad410607182510565190604c8049015118fe38380bf0c8219b231ac69f0d4e18d431f864b0e0a4102380c667017d18ee05f86630cce18d431d864b0e024106820807ea0c31dcc380505f8d3e416a82ec6a70e8a1c1282dc1d7043541661b884770779415e03d8003028141560268f92a0a70294158865920a31e14362504f813e413620b80dca08b411405f504b8ee619e2824c679208f1dcc33350458cd23e9c0a05043817e19ac15a86c98c7e1b22820c0070771407604c8197203919d63c18674a07f01ec80fc0bf203e192a81ec29d00d60b7c111468d8ebe1a3281dc099015540b6816869ea07306940a050378f061a7a344c7850d111bf63c186fca06b0d7c1a54179813605e2819c0c50585021607680848cf719ec3af86a4a063050403d902f8cea40b63c1864aa0571e1433850298f2e1d9a813c63f0d4d05261708148841b1a9c05f863f0cd50816102801d041940960eb8218a0470ac4810c0bf0d86407e3c18662a03b0144054501b88c604ca80cc5d70c3a3dec2fd501780da0dd41e15015803e404e0188202a023013c0434f7d8c3a19263ca86490f0f1e1c306417d813605f21a4c5d71ef90d1e1a480d7068d403e06c834a8dbb165431646478c8e1b72806c3170dbe19243ba85fc9fd73fac36f41e583ca079c2e6500b88a6402639585ff0c8b19143bf50078ba61852802c5d90bf5400e0b48184a003175c30f4fd39fa61b7a7ffc2cd1ffb1ddc366c78b0d99190e32187790bf53fee3bc86430dea0d4a7fcc7750bfd3fde2f785cf060a18227fac1df00653fce0ee8053040d3fc62f1861e9fdf1bc436bc7970dad1b3e36783550c861bd27f6c7951fd71e5c3654fe9859a078630681e10d9d3f9e09f82d89fcb085416b476b8ed616da7f1c6930e4f1dec39347398e721e5c3484fe18bd618b27efc6d302c61a0e32286829fbb01e42448c309fb70ebc7ecc07918fd3f5e39f87490dcd3f563cb87389fa71e5c3ba4fd181f60b0a7e7c6430db60b627e6c4a90b6e1cf43bd876a8e471c8c397c7970e5d3f2e34982c18ef61b3a15dc2c1057603727e4c31f0c293f1e14c82409f8b178c19682d69f8712047e0c43708a13efe00d802f07353ef602c83a29f77077413082409f7304340964f9186fa3e427dbc10902593ed6096802d04113ece1598fb18d3e3ebe3c186c29f5b0c7430a4fab80da0efa7d4c7031f4f1d7c33d4fa58782154e2a485530b993e8e306874f03c31dec3c641df83be07842e64fa180da107c1df4f9f81ea06cc0e74f9d885203727cdc0f51f253e662e785eb0c113e5e0338f9581ee02227c9c06701113e4604f841f07d13e3e28686149f13027c1bb8f889f1b10647c5c06d06ea0f02043c06701f2021a7c4c41707d13e1e30683530f121e2c3794f858f2e1e1a7c1c1e304813e062fe852b0eee1d363c5874c9eff183436087650f1d3df62fe861d1ef71dd47bcc7970f293dde2ed848b0bfd3dd608c81769ee717742ff4f71888611140194f6f864e0c527b6c1e3052e08aa1eec3af07b9) (ReplayFast.packedGroup 6 0x18fa31ac0650c691e0e04b91188ef70a24880477380ca42423b8c40d20b11dae04890ca8ecb015c7da408980da02223b1c06d22511d86141905a80ff017c03f407b80be01ea040c05f010101f602f807c8107017c041421980c6086211dc095047505be049816e877301941dc40a5812202921dbc065076d0ef603283bc877701941dd421d80c60872110c0630441086e031821a843f018c10f414580c205120a1c06102850506030814087c7025c1f1475f8ef61daa398c77b0e611c2e3bd870a8db71dec36d46af8ef61aba3a7c77b0e9d1d663c587708e271e2c38946398ee618e234dc7730d3519ce3b986728e931e0c87946338f0618ca37cc7830eb11bde37c86f68dd31be437446d58df21b5234bc6f90d2d1a1637c86848e7f1d2439f47338e921cca395c7490e551c663a487188d2b1d2434a43738eca0dca38bc7650e2d1c363b2870c8ea31d943a8463d8f2e18f23abc7970ead1bbe37787628e8f1bbc3a347218dde1c823a2c7450ec11a763a2869c8e871d7c3a147378ebe1cda31bc7850c6d1a663c286988c1b1e4c30647898f2218323b8c7890c191dbe3c7860c8edb1e3430645b78ee216da3b3c76f0b6d1bee3b685b68c7b1d9c2db43738df60dca00ac63d002918e631c80148c6f18dc00a46338c66005283bc063222d40e60838061207141ce20c90f4a0d701ac856505f836a42627e3c09d1f8d3ee602b8fb89f7702747dd43e9813e0fa2058c0990161088e0358222845701ac115422780d6089a112c06b044908a60358228848302741204f83813a3e0a234c5d308d1054603481508117019c04540a9813202a2057c099015d052e034814a8a73174429c446f8ba611ba235c5d308d5119e2e9846688db174c23646098b9e18227bac09b1ee905de04d817682eb026c0ba417b813605ea1e1c06d07850f1603683c49f430df47d040f981f24152818c04f1f353db60358f6c8d671acc11d50258486080a80ecc1103022fe27d9c5230065219e36886c18eca1b02376c0e720ed1bae18e826e817f02fc35cc1b3029d1ad611d86b50d721e143a286c50cbe0ac4052835122350f1e123824519f502160248069010902fe05f83c71d463b9c7148ec50d3f44bc690869f0d474254734469f84fa024c0eb824704761ad43c286c501c61a1e11682b2878f0f1c8a48e20878f09fc89786eb078e376c68382d50c9f193c335d0951c91193e071806303a608b41288fb304310f1e1e383131b6d0f1e16a81d7012a018c13f831319da091c11d86b70ee61a8c812822d07833e6c0268e108673069c03182d5218d02fe19c866b1d463b9c7148ec5191e37dc031827d0126075c0d280bf02ae054c7a18d8b01de0f0205fc0bf01ce075c049823104fa193c1e340ab813203bc055464f8c9e065c6c5467986ea199629b839c815b026412180ac8c9f041c07381d7012608c413e8063007241dc32587830c661a7c8398015043610041b583b11e7201b41df43c7a29602641218245220a39a21dfc063077e0f1c325853b0f06417a1dfc07b007a0efc79a40bf834a075c049827d00c603bc05f815702a63d0c6c583c1a03a14141218f4504761ad43c286652262143c7a040bf820e069407381d7012608c413e80630d0e416c11d853b0d6e1ad435c87730f0a1d1432786790cca1a3c83b807b0106050c05f816f1b1600d41d5840102fe04b479c8021005e0f02343c0ef01ce024c04c8243048a426c7348d8b00a641dc054864b02fe1e0c343816e8cd71bac19c866b0512018c3768c3d1c42387c6db80e7046202540eb81ab204a1a9c35181530ee6352435b909b048608ea376c313034e0a2404c8ebf1bb631b411880e70d4e03bc0a98d6d032e40c219cd14d228a0ce2375ce850626385a335c2d5228236da19cd14d20d6453489f914306724522331c36b076214ec2008ef109cf01b41e3433986260ce2271c1b709f50ce614481a71bb631b4683823101ce1a9c0ab8ed10672141476180371da6138c31785eb0615138e07384e7034e0a2411886a702ae3b44031809310ce143c7679131080e198c88090470f0611dc29d864b1d9601fc1eb83c306ea3b2219cc351067214147694339820e0a2403181a70126139c19c86eb0dda1dcc3a286790cd6051427180be89cf0a2427384e5220145367518ee71c523b146478d2104fa024c0eb823101ce091c8a5d07b047544fe8a2913f20d7385c61e8e2119da387c031828904620244123906aa27f45148a1913f22930c4c75f513f8512069c8a4823101ce0c4c89f86a702ae054c76885051ada27a426284c1089211040cd8130a2930c4c63651478b1e18c28a2d1451c2e0b546db5145a282450e1898e84a2830b5489fc3131bb544f676e823119011c463778710a2771e0c34351398122038c1288041014944de04d81bd224d3e060fb8f80a24301ac890513583660372899c1db041144c60758407017d19a633480bea25f01240338084a25b01347cb512b80923e5a894c0ff08320372893c0ff224b106c06e408d809e0232891c0dd004e052a890c5510449447e04a9084a23b1bf4325463f80be025c31f90f8a23705fc0e750f580d643d288cc37107c5411e82380bea22f0a0c81251158dfe1c3e3c2870ea227027414780dca22303ec06e510f80be02fc33187830c9601fc002820ca21b0afc06e510b8a6e)) (q (ReplayFast.packedGroup 6 0xb84671514f86f6075c00a80bf036a1ad4055914b1a311ad6073827b012a091c01b86b49f6b05fc0524b878c520d3a1d5c053207502ae00a837b017e02ac5c380e7178a0eac7da8e5e970f03bc0da835d039e13740cb819d21162e1c0a98b93972618528a0c4271f1502ae8a7915500a6454c0eb806304f602543c980ab1b0205fc8a05155a29e397c8a9c0e704f6091483d514f81de06d40eb827b06ba073c26e819d229e192c81b821905a618548a8c5cf0615453e07781cf033a065c26e86ed170f2e1c30a5141820a1bb401c864b0c9a40dc319902b0432419428b81270bce0b2c21d826d8c7a1b2a00ac37b017e005413680e317f234640eb827b06ba42541e3823b0d6e43d684790f484db075c13d809522822fe4123826ca1db18a41a54ee79dce1ada00ac015017e43b4075912f19561e4c6088c81036a143c6568155211630b287ac2190d670b4c183426d84761acc35b8351211e08641698307190100561bd80bf002a038c1368bf9212a43d28a6c36d077143d607181d704f60f1c11d86b7211e08641698d1906ba43d2136c015017e0dec897914d01d632ac5b8826d1f1d45360eb827b18a2091411d86b7211e08641698c8122970d7418350f3832e40ea3b0cbc50c290ed6024903a802b0dec87681d700c609ec04a914117f2091c3b0823b0a761adc872904b211e197c10c82d3203a429461681a5020e050c84e83b508023284273836b06ea00540218c98a03b2fe480e90f31821450684a9140a29334648a2c2472195450e01f8181014945060eb83c7219543d60da90f50ae543ce01f80a48757075c13d8245075543b61bd90f321d909b602980ef04da44fe0ce80a8a1db03bc8768243048a314402980a9226306740cf912996e2185288cc62905420d32879d0f30486445e024910581de4142880d0770cf640e287ac2a1068943ce1bd90ed83ae432e13d83aaa18f37fc7058f8d1c0942e629b839e8e671ccc3b34fb981e640ea171c7651f7204b429a810f0b9a0b8c302830ca15b0d441a2509981e64142848c375073d41ee0ea803b20bb08ec87d807aa0b701040ea902f814a42e411d502585c20c1a1bdc27b017e0dec681824701c64094630902f1d2d411e0938481028540be1ae8d03006e017c0da8095205e43746e883070622069416986071d6a055c81c86771f4e41d43288669014a01f40bf842d039e03f4759502f86ba340c01b8d650302029432d904b060e0b4c1708dd102a640e2812d0791aca060401f80a50cae425c11d81d5212a390280fc60d0d371bdc1aa437b86f61a6c7208bab1f691a6e119912f18c10dee34d80bf203e3a5a1bcc37b06f2173280fc2d305c21e4c6e88d65225e3184073815300723ede03d902f20711a6e5d5912f18c21a6c1198e411f6b1e347d2c19d033e18523c6c05301551a6e8978c6101ce02fc34d878d0f2635923c6c1b5064a1e340a78dd08f1b00e408281a502a601ec32586750282050c2f482cb0d870b5c34fc6d70d951a6e073864f84f609140ea83aba0f608ea180c69b0d6d02fe05f83008547015c7dc8fb70605094e071804104a21e3205fc78f0d3e02fc11682311c92425463640bf817e1e3c34f8e1f0546341c1d58ec505a6193c1298c6c8cb3407c3764253806e038c0d3809304fa018c12990270ca6427403f842d1d9e141c76984150b4e3b52129c1a704fa0b4c10c821f001e074c724865904a50eb6084814a84a700dc071809304fa018c1d690d120ea1a2412943ad806e038c1d6864b0c9a44ec83a825382de029412986a5899619ae3b682c105950eb61d6807e8cb305fc0c08fa51ad9193e33580e304fa01040e9825104321a8481b90750d860294158817f06a23e7a1d5cec505a6376c3278c6d04620b4c04981a70c9e31b4071827d0d4e055c768905d05a6038c13e81a70126041c3278c6d0d4e054c6b680370756074c724805702ae3b440e890250a7600dc07182d30d4a05fc32c80a48d4b43b401790530a0a0f0c8428ed308ee3b2a1d5c06304321a948138fa70ca642740a2840100fe00541d5836b1f69193e13e864e8d3f1e3c13e82a3017e0b4c0eb869f19da091c11d86b7211e086411682311c22425461e4fa5821243b2773d08f20ed1a7e0eb827d1dce1adc847821904620c4c34f8c8e9dcf08ec18982471a410a8e15183019d7e3b9c1898e20854744bc3c780bf0602387c636827d0462039c7d281b300d23b140d3809300c60b4c3c98d6d020a411c0e98e4900a602ac0bf82a302b2416c768505da0a61e2a82dc05301de039c82980ad2041414e282850f1da6101c76743ad880214ec1d683c51d950a8e01c810501de039c76281a7012609f404c80630dda192c326913b0e9240ac0b78401024e037421c84c90546414c82cc6cb0595414e7ea84a7080e169c76750478f2635b401c80e7046209f403182190d42409c329909d080201fc31b836b074e3ed67d58eca9f4b3b140d382d31bb61a9c0a987979ada1e4e028819701550c063c7912f017e075c13e82d301de1e4c647823120ee1a84833823b048609141808e688f270b4c3c98231062630f23c9c0ef03ae09f483b86a120ce08ec1898243048a3844180c05320a10be617c85c506011e4682e83b88f1f385c8a18ea28d6709ec359478d8122414a106c06304191e2e03190468f0b01b47d2463f8816) (ReplayFast.packedGroup 6 0x1024868465f8d464342042c0850142394c1af82930506075c83c82c3048608ec872865f22863602729c35f05264254729502f837e0a4c1ad82e1068905262c78572810b40bc0428d191f36006c0a450538506075c04a80630e02423c8ab504783523c9a817d025225e338a812c1b506be0a4c14181d7068a0b4c81c86770d470b0c833824304750f063c780150d4638a461e8283078205fc8978ced05c644b470843c1a25e33b41e08db71f3e3bee1b38e2287830b540d583c120f235221e0c28303ae040c0a0867720ce08ec12583c08d471e3c7428efb0d46323a7cec29505851a8e14182e306261a8a77dc181191e0c4c83c8d8a9d6f0c4c7844e859d0a323e1898c8e9d6b01a489a4e85a25e39061898d209c43069c0d28df69a07035c0e7467980b619e23c7c0151d0a3adc00a8e851c423bec681878f1c823182759c5150a5d390607d835f1f3a0a4c070803705c63904759864d20ea43a40524eb381f62eac03e82c304ce3e3c30a8eb30a160f6c75a4f9d82fe03ec75f4eff850e1c0277ec3131d453bee5d58fa5002a3a5c74280f11c2e0d9c1898e8d1d453be600b903a9de3070c1a24eed80a240ea76ec0f11aeb014c6ba4ebf86be3a360da81ce9c43385c00a8e211d193ade14385a91d6d3a3674b80f71d0a0d9c84a83131d460a4c729d05f05860c8413a4e21a25600526f1c2930386449a6bac26920a11ad60e186b48603075411d830103f934361b683b6806b164406e4015802a00d476e4c778a76139a01ac015006a3b0a5ddc4cf0c191bee21284e686e70dcc37d46b585423e72339c42507890dee28d8574806b005401a8e22817f0dd4020c4251f55005605f801506f601047464663a27605ba171c24b20b5010675f8e211a1a0d740208c7701c200dc3398d7521ba378c0d282e30cc6055c35a42e3977608bc729805705c63b560cc819b0c2919ce0da867302a63b52339c28303ae018c1ae81b50ce63b568458de28ce706040828093034a19cc35ad0bd1df519ce01b80e10ce61c0435a8ef90a0e169c77e84151dfd1ad61ed86b48ce74224339904b208e01f21c5c03701c240ba020cebf03ae0a0c0318d0d212a417c729827102fe1374020824b0476416c35b80e51df2404428790791df63bb471080931aea11bc082844f0c7215d41c5851b14c53b4e7f583149d9743746664659848e40ba1bdc37b04fa005405f86591c3e33b40eb824701c63b2c61e823121953b2e84a905f1c2205fc82d465986f609f40318015017e00d468380e3036a196463682311da63b2c8458dda9d97024c0d2815302ae35b4768850f1a0e00dc76790530e92192c03f83d707a23b24765805921dd3b4e32c8c6d04620d74071827d1da640946ed4ed3806e01ec325867506ba06d40498063034a041c7db81430e920b4c76a8ecf20a6141c76884731da53b5620484071daa4464769465986ba038c13e909520be39240bf81d304a208b402080a521ea196a1bdce1706f63a1200ac0bf002a19623cbc4191f55198e04981070506075c031807b0c9640dc3a486330cc6419235ac07d0c961d243198401080a10241b58ef11dfe153c273465986ba06d45dd8fa501de073a00ad12f017e00547428c6d0f2e196476780f30072387c0738231012609f40318099036a0d748468ddb034a054c7db86ed05a6192c3a486b51daa10542838ed28d6b100415080dd069a01b43148ecb08223b4a32cc0e71c3e024c13e8063013203bc35a908d1bb606940a986588d6b1ad4202806d1d9541762b18204a03b0dd47d5420b84163ed6018839c99431d24336864b0e0e3ed200acca1225e0054118803518793ed603f8007800e0eda696c5cf0c29005689780bf064a005461e81b50f2635248458db702a6454c8414ca186f6385a628c47702891ad620386b503863b4a35ac401081203741508ed4878f113c09340ab82fe04d2021c14321ce05ba01ac37b017e00540558231045a075c031827b012a00d483c8b7118a244f45fc805706ba0f1c86e82e301c60c1c188823b185a05fc16986070d6e419c87281a5020e32b4825908f0cbe43440a28221014a100423a853b008632847c58c98806b09ec01a8d191b02091c0718181007e40ba01ac27b078e08ec872865f006a03ac07186b517f203e467d4035a03a3e6c84a905f006a3ed467d43c7848e0f1c84a8bf88d6b32ac84a8e78815702ac897913c815708c405546b38046080a055c35d01de06d48979131039d0056055801506f602fc35980c701fa039c0eb86b52292417407381d704f60d7486e9145036a018c04a8d2919c606941a5834505a641dc813909d080e10248aa8d2ca0bb075c8ad905d1a31456e0da81d720ba33340a9908b19c5417607391448d6b039c0eb827b20ba1ad2880c07b006e346282ec1b501ce09ec1ae91590c9601ec041905d006e43746718d2922020f6c16990f11a5545660eb903722af08648a7c2d30689417607386ed00f600dc66646b3815600541bd80bf0d66453a35acd19048e00dc82e46b3836a039c0eb827b0d6a1acc68c81d700c602541ae90dd19c606940ab8d2b0a1e14146948d2d080e427433490270e860864169813f09da185c1a346b383ae06d435a8d1906ba437467186b3220145563148d2ea29f02fc0da80ab002a0dec0eb86b5199a453c1699077204e194c3768d1902a6))) (q (q (ReplayFast.packedGroup 6 0x37c729443fa25e037c82d443ba04a30b21b9c47302850ce63af873d094d084e109808485d33e6c0d9801b0295084e06f808b191d02163c78015010a0dcc17482131d850ca614980fb1c41084e149835b067208bc72490b70b5a341c7678037042635b402b88e707e63b2429b82050412090c018876b07b60e7c2318ed0842710fc19c822f1c920d6c14990b71a0e16b47678e1f03020fcc7648537020a0ca40498063034a40e410988670486081219cc35b0526387c21d8d6d21ba376c4728d07006e0ce2473c35b02fe03ec74648e59ada43746ed835b052642dc724803b067110ee70f835b052610ec21fd02f1bb510ee01c83399f6e0b4c0da834485d3021476180851c3e3b140d3878f05120dcc0498063002a0ba41178e491dba341c21f843b0672436c6ed443b806e3e9c3288669087601f221fce491dba341c70f8d6d020a060419483391bb603ec21f4867806e1dac052842d20c510fe7248edd071110ee216816687130d9c0d98389039d0ca601b86771f4e41d48158651014a049c03e8243071a081429b8ec885d3387c76281a70512440c6ed82e91a0e00dc03d864d20ea219c052857d05120a9421f832708760ca2433c17f01f609a2174cec50512387c0d391031bb60d9c47383270656239447b82e90876392485b82950c5910ee0e990eb076340b410c4373802a0214636833381ee022a194c2cb10ce09520b3c5ad1d9d02163c7801503ae0a0c042816705260ca41998ced076208bc7088e2306b633b401b80fb058616b41218373047643ec03e43b1806e01ec3258e2303ae0a0c84b823b04860a4c1ad903322b10cce1948293066608bc7088e2306b642da199c3291c460a4c141835b216e384487583330c96068c8ac433385260a0c04a806321d6192c3a4915921ce070c71c432985260ccc0d4843b045e0ca45e28e5f1e4e03ec1af82c304ce140430a432986b60ccc0d2843b045e0ca40d1829301f60b0c121908b03ae0a0c11d86b7211e42241d8432998ee0ca221dcdc31a5e0ccc0d1829305060d7c21d4dc39a5e0ccc6e183289c5b3b7473c4dc383460a4c14190eb0c960d7c8ac4d2f866606940d1829305060d6c8ac864b21d601ec01b803918ee3b2c6714c7786b60a4c85b908d1b850cce14181d700c60ccc63b80fb05260254697909d21ca08ec1218e2186be0b0a697c5ad0b523c942048f2898ef03ec1ad8293012a0b0c121823b20ce4344351838b02fe0d6c74646a38b5a16a469484091a5d19e60f082ce887745643259100874f01a40df80dc86670a4c141835f036a0ccc3259159054708bc151433386be0a4c87582a286533b7472f42a381e20a0c0eb809500c642dc16182430b5a16a411d8e790d4639ea0b3c0850f1e0a0c0eb801502ce38a421d82a3035e06ac71c8db701f60e9c325909704760ca419983370486388c1b382c31216249414a82e90c590e9e676803721d601f4708850706e50a8e0428167002a1e3c21d82a286e738d41e883d71c5e19e4716436b805a04b2151ce291c42388c1178e1119da00dc5ce8283012a018c151836b00fa192c3a485ad0b5238d42048e3a85470d9c151436b9c42388c1b380fb045e384467680370506075c6a4836b1b6e09a40bf838b04860dca1b5c28303ae025403182d50206050433b867d1f4e18dc813866906d60e9c110840118ee38ba710cced006e01ec325903720ee0c9c711843f86ce239a21dce2901e210ec21f8e210c9643ac03d8e11007241b40cb8d489c4340dc19990769aeb16b471a451786c2185221dce2301e210ec21fc22f1aea384221dc0f11c520a0c8818db7036609a40cb8d49007201ec325903720ee05ae169814e82cf005407d80850f1e00540b3822f02d602f40d381a91cd23d146ba8d210a0e141401b8f411e860f061ed807d07531954390842e82d702143c78167045e0a0c0eb8063002a05ac1898e691e1234845e783670752362c151c311060e17bc76a82a2877f066430a43a9806e025408281810716090c16185a90b5a036c7a38f41081242743808745211218e42c2807d06d60ea429d84e71e710ec66f78ce3006e0c44183807d0c0e0b4c706822107b60f4c1ec853b218d0e2626e81a104ce0dce1028563062109a60d9910882d70c4c7104167810a1e3c14181d7012a018c00a83c102720dcc0d382691a4200dc03d864b0c9a40dc84b902b20ee08ec169816702d6092c85286331cd2362c1b58127089a0e2479a805b217109a60d3828303ae025403182692136362c082803900f6192c32690370c6640ac83b90650a2e179c0b38127087616dc32382d886e700543c7808507820a0c0eb809500c60ec41898d21006e01ec325864d206e1d24815907720ca0b4c2f38373214a362a1b9d13b06e50ec600a878f010a0f04189828304d201a414181d7012a018c84d8d8b020a00e403d864b206e1d24319906508020dac1d883bf1e710dce08281810c6605bc0938517076210fc1c4837287830f0482f4e219aea39a21e0c2831c421a9c16a8f0905a60c1c1e0905f862637da1e0c2830d4e0b541b38f0884d3090c134907b1cd102163c780150782021482f8c3ca1df1684315505f81ee0a4c82f50e7882a101c71d85ab1c69417e1af8e2320be3e6c72980a70585021607d8084a19730b48178c80810b021482dd025185a423464046a3a0ce) (ReplayFast.packedGroup 6 0xc941fe889b09a2024c0488095030e1a4436f831887fb362c69585d307fa18bc19286151a9214441ac847f093621d445688c70bb617fc6d3d0b506a935266d387ff1b160ff431585970b3218bc69587a9011e10cc06e81bb09a612fc6a488b89b4f362c1fe862b0b2e16643d4808f19db07240e280dc87fb17ac46385f310c622b42e98d8b1a5633b43ff86151b4e163c3188db707fa221438a84870ef23dca6dbc5af036a0d6407d81ce9b4f34ac2e98d8b0c16352445c84bf0be617042be88490b1e451c2b88fad037608f41a243fd812e024421584d307f933b62e98da70c2a0c7c676832710e9369e37187791eee1f4a6d2c5eb118e17cc4318093064a40326c5c093012e138427888b9115a360621e84ae9aeb1b9c3ff86951adb04940c44d57890632026a4c093012e12b421e88ac9a57024c04b84c709aa136c6954d2f8126061a695c8b91822226a694c6df0d2134862be88489a1f024c04a8d078f0e1b7c18d4ced8126025418c4caf857a16ba647c58f0c59320685485fe98c3190c39e4c11887212b25f1c0630e0a418481387010016086a5e7c09901de03725e2c01b04052e7602a903a9727015c10448e781d203840738d0e8ec30ee488e807e8e6706dc351c0fd2249197e03084770ee23ea40a245598ba208222abc5210add10ee01e83cd0772447403e438987023bd41ec8eea87030f341e98eee854712dc7ba426981ee023205ac1ab05aa050203ac10b036206340ba404b82ea05e408c84bc802b005402580751d860ccc6368367016a436c1888ddb0c0e055c76840b5866631b46b681591da20d9c85e408580aa414203ac04b002a021413480df070201d407480e1087602d471180b505461d8c68c42a3816a0e2468c8eb701320a4c21883a6816b0a8c67680b51a9205642878e3685470a8c05a855719c64374720455782ae143c69540b58506075c84d824304d608ec69780b4887734a47928be30876382c0a981571b463d9484d826b087f142c30a443b9c6a423421f438184d210ec1c085ad00290e06134801507023204897855887030e040da8333191d0e061c080e506ce037c2ab81cf09ba197c7298bf88cbf44bc0ce91288ab33c940728d188aaf0e040728e848a8314947d944ed8aae15642e6426998220214025801504d213b46a48efb0a8203ec06b81b5036606dc7148db71c72439c14181d700c602540d5865e8a832e7407d821289db03ec0a981591c4636dc71b83670366143c2828e351c7213b48458e2889db101c14181d700c602540d7909d0cd243943a287430476090c2768f9d1c7513b60d786190b16150c29e854109d613b421e873308f909a600a85ad002a012c0428c1104d203ec473835f036a073c0cd81990ec209a407d835f036a073c0cc819b05260a0c0eb8063012a43745c981a50cbe06d41af829301f6073c134819702fe0a0c0eb86a291cf239c07d828303ae018c04a8bc501ae068c0db83131e82341c7a24bc581f6073c0cd819906262f3c30a46a38586090c1c586a291cf0d9c75b476381f61d8a134c26911ce0e240d98bc505260d7c1a58507068a16ac17a862a978b3adc473c26905470a8c0da850f2116239c0a981591c19239e6a081571b490a8e2878c6102b20c4c7a1426981f609a45e2829306be06d40e7834b09ba239c1c4829301320e9c20084f5208e0a4c151905287130e246f74bc584d23ada1c4c1531b0109a607d836704d20a4c0da81cf09ba239c07d836704d206d414981cf09ba423485b819d172606d40d2815302ae368c6ab8da5045e141482984071b4d09a607d828304d20c4c6c58d2102a606046fb8389178909a607d83131b162f3c0a98df71f4a09a2630c3131b1530f61358614985b137c30a4c118096005407d8c2d18c20ccc61e8c11191e143c6568155219531de2f9862a985b005407d8c2d18c341e461e8b7118c2084c1af8c8e985b0054042804b185a320400a804b010a30b471180150096021461680fb195e44bc75b829306be31da657c0fb1d7e3ada616cc2d066630f2616c367070203ec14181d700c602541998c11191e0a4c8468c2d034a05546568505195e341e203865e98c306d46474bc59a420b8c7344381995638d479280fb225e394c21f416787020dfc2e640859d2e021463080150096385c0b38d6506ce03ec5d58efd036a084e76a81ce82cf385c0a98e971ba206cc189908b1d45021600a8e1701ee44bc1898ea31ca63a5a025c015010a012c1098c6d01d2059a3c7d02d0435084e10980848103067c81d404b810a005402580e9010235d23b1c05121e50206042804b01c203a400a80810b5a34a2040c793010102d61b391511f1d0206042804b01d21e3c00a8d07010208bc2d68e2c810303a406f8e1f1b023c9414981b501321d8c05a835f22b2192c01c8081020a19bc06f8e2102fe40940938def178a3c6c2268345079a0bd41768e2f1e25388606f850d015e09ac3b04e1f9c42387a717c05506f20e6a710c5ab0ae5387e84690251c15341e042804b1a0e00526e1c3650c2934be1698ee69a0f03a42d6843e91cb067430a48678832139a21fc3131e81012e042804b087730f4109c0df0115012e04280df0f1e0054109843f0096320486e843a887f037c21f905b10ce0a4c06f835f11ca3e7c63bc4dd11cf068419082c291cb037c8128dee90cf)) (q (ReplayFast.packedGroup 6 0x15ec1bd87fc9b5f137c18f90069a8b15fc30e47d99f9e20cc6a287d89ae313543dd4d459066056c7e788531086026c3dc81cb0fbe05a46d9813f107d34de36682cc8fb31ee40138019013a026c41c813302460b3436586d70fb220fa423c09f013a211a61bc2cd0daa1e042ff48478af20dec4234c358132006404e8029041209d245ac52b111f1d443684825863a026404e82bd04e5204e08f82cc8fb7103c87e47d58e8a42723e2c7c510a6047c3e647c983e207e4412415b82b60c323ddc09f013613c4260415b8396056a3d9c43908a5056e066802904463f3c0ad88130fb61ecc08f87ba8f67214c08f87b30f9a05a43e487d50936223a3eac7b3018200647c98029013636c460d8215045e1f546d7855f0411223e06080191f26033c065802b0136223c45a8e1908e611d41ae8e1b1c2a13ec273854f1fc122d616a822f2105223e04d8c3505aa0d7461b47db803203047c987e10f5e1f6c24d87f5027e3f743f44813804e00640968fcf013a026c40987e10f5e0b3436586d70fb21fd2429c09f0136135c80648139026056c0138019025a218c6a2481382b6009c00c812d0f76204c16686d30d061a5442984cd10c62172429c88f02c601e4429488f88fe38dc0c2816910b9056e3e2815b0f761f8442b82cd0da61cac268904910b51f16447811f024a1f12447c7af02461fba0adc88f099e056a447c027003204b47e7809d01361f1416686cb0dae223c3ecc5e9027e34dc16c415b819a00a411187d9059a1b4c34187db0f5e009c00c812d01823e4c1ae815b00f21fa20adc15b18160b5460147d9804e006409680cd0052088c7e787d9116935167e780cd0052088c45ac8b5013a026c16686cb1ae234dc09f82d5114e05a46a24d379a6e0c4c6994d718dae1b7c18b8169114e357e2f48fe6916b026c3e682cd02d21b2c6998d450dbe0b5418b47d9804e006409680cd0052088c0608f931f9e032c04f809b09aa130426184e1086a13c41a788b50f661f6419a8d5f181608c41b38d70916b1c8c45a82cd066a1b4c69d8c0b0e56055c2295049886e1214229472389a217a409f8485024211ec3918452a08f114c816c2cd204b1b54396500d8882130a805c0190052080a7e7c0cb004e05422a3c5470b991dbe3b787510a513ece45f833510b93ea616c86470bf93e7e04f809d02913d962ee8f649f3b3f3c3cd4f758c8e0b627b2c2d90bfe191e323878090bf027c04e857b10bd3d1e270833520e1217e1bd885e8d3f1a7c16c47318e6211427a2c58f0b5d389e6c28e27030234727a1c29703c608927a0c2911e113ce6509838f14013cd63c38f298dbe0c52793c1e903d6173278dc09504f64272784c1db04493bf684c832120753bee2058371077a44541f1463380c6074c3194eef81f60d9c1614ee7881e0dc42a183bc9dab150c1dd4ed181e2097c8284ecf837605d2765c5df0c393b2607d8ec5836a0372761c0fb1d7f06dc06e4eb79e2e0f5c7954ea39b060f5c6be4e85884e0f1273dc28f04b639e60ee82409cd33b6c78381b505260d7c1a243b3820e069403090d10e02421431b908f0766088272fc3551ca71bcc724c6cd05951e563ca87749c830fb41f58cc89c7733440ab8cb89c7342842544e23860e1822710c0fd01de333a70fc29305850f1e02383c69aeb027414c80dc8ce30f64227807d0ce2049a697c061209134ae02d8d218a6e0822687c05b006523262fa85cc918f09ec0ea8245047523060dc811102a11e7620f879c917306ec14c8344915b0b0437a489b8a2a14aa414c51520dd1ffe26d86148fa7136c23343a3821605d2098c137003604c209cc3a30fa61a5404881391a5e1ffa1d1c3a30f121f4e71081398272388c4638829117211fc24d87d3113613240918c109093110423348299092136441448499c46231c0498091012a0c84424831b0dca1b042be825703f22302442c29b1f75218e24d8e369053388c69688c68f3b0df427341399c2e04e239ec5cf07fb0c8430a43a39c460ff446343998732007c1d146af80aa0ddc1cd4139910a04e444d86af1c46231c2e784cf0c2a1cf4690809301221ea41908d748e7b221409c889b099e343a398c72b0f111abe2638d2b09aa137439e88b90ffe1c9c1c68439024a115a09cc4db02710ff62bc88c0827338dc45c83fd119211a421a8e1f115a1cf439f85e109ca1abc398879d1c7211ec30f81390b96170c71188c7064a1f4c09f8863060620a41078079046a07dc460c563118138e624487d29c6f135c22084689c6b1c943a685290b6a114270fc3fd1192024c04b84350882387c45c4e2f89ca12ba716c44108d90c6619583189c47388c6ed87769c5307b41654e2387fa428c4644e2189a61ffa70fc4af09ca22b270bc11d1c1b1ea437182c1059937de241900a9bdf146c2b74ddb8dc21ea2608c093012e304421c873d0e4e114a6e8c5d70bfd36de14c834a9b4b0ae48864d8b8d4616ba1fec3fd0e82352637487a98126025418d43fd9b160ff42e1858f0c550ff66c587a9011e0ff43ff8d490d2218c2608c4c9182135261fe87ff1b161ea404786911b4a18aa348c5990b2e33b21fec3fd1136025c04884d10d2210ac442838d07f61c543938fc3115921d62cc80dc8d2334ac6c583fd1136134404980910a2211fc0c386910d2618bc3bc85f30bd6218c7b988c68d23) (q (ReplayFast.packedGroup 6 0x4ca8b5ccab07e22fea3d9c4c90f65406e7af806700da14146534f5f80da406c1eb83cd0a1e14147af501ba036305a7abc50f1ead45a6231905aa2c7009400b839aa037008400b901b00da458c1e885051ea1458e28785051ead42e6036806b1d5e42e47564d9f9cee0f6c73a4c17982e01b40338c0f22c6366c1ed8d9d0a0a367a8b3c06d00ce303c87d806b1ac6009400b839d0a6e44ac6aa516380da305c2838d9e9b573bf430a4c17982e0f4c1e88dab0a0e14146d44dad81a200840be4dab9b5a143c6d54c1780ce305c033916283b3076431e516588ea1f1a8b1c5050a0e458660a83cf1825457e38190611f4e1c040048142a2bb008400b8615063e04b28adc6d10d6208d21b0c61506c20c428acc021002e1854096831f0621455e28a8528a2070a2488151558a6e2e4a8a9d153045e08cc75c85ad1d1d454e7218e7d046216b472b51518d9a0b428a4cf1d228b0f3478a4fdd9fae3f72056c0ad05653ece29b8fb29df3030c77c5143804a005c1ce913d8ba2185289ac7a30e9144c62eb861aa25708bc3d8508b80d601b40338c5f05160a24654862919194006195900090c301ac0338c6500d230c42f986230be2189c8458861192544a60fb82caa24f3ffc300512583f215ec29851238f4e34ba88ad0f518fd443636782cc8ec3004c0028760a2130f5c6fe510180ce31f287dc06d21f60f441eb8d8ea1f701b40338c0f0792303242ac31f1859205e42a8816a1eb0f441eb8f1090c30b5443050e787a23c8286ec12308b1432e0368067196a0f447b04217a1d6192c10b87489b7311d46dc443b86da10ea863c06d00d6019c62f8e3f9c7e08cc74550b980da01ac03383cf07b6317a136c26d059542de116822f18f1428644782caa11701b40338cb70a86329283dd057056541c611881591a9d41be6118155180d2266035806900ce226460f81591a692266035806702ae055460148559132085442a4827875e209a781c5ad1e053256036806900ce32d46198475194d2166182885906ba3252836c8ab10b2085440d505f844219ec0a2505b8042005c099505382a637c264ac06900ce30cc16a8c94911b048c446500d865a3fc4803c3531fdf1bdc3cf47eb84b60b0a3d5c7eb0f551f463e887bd075e1f1a407c7b1103604fc4074fdd80d6019c62c8e89046638f27ebc231045e39327e7c2310f613f361188eda9f67005c01182089f0b09f410646358c6a086a7a3cfef06a906e60dc814a9e470db41e583b69e33074c70ec28b0435386626f84669bd7007c012802b00623dc42354db3884e139a6d8c5551e11355e1bb83e89a8317cc31644b7896e05f2699c061035a427268fc3850b99341625c8f9099d30a0c11048cb91961aa266fc23b0d76232e37785848fab1f542c248c59b4e180245dc5210b66155c2b883e10472129c7eb83148f831f0446d812313511f0608f812512711eae3d581250f811fae08f81230fd5227e0349122910b01ac112802901b921963bb874d0a51217e26681691f991ce639c818690bb1654426c5f10c551fa62bc87e890870e4441c8455107f16d4297888f059920e639687fd8daa0b3a3fac5b3208d1fbe2f9833b0c5d1fa61c785288fc31104283850f097e01d471b47df836a35d23e6c51b06f622142b747c98a3608f42b847c58af607cc15682588f730cb41aa47af80aa02c23c7cf1919120f34791472398b23a4c1e68e94849f1e3c03f415b87d63a4a00ac15b1f9e1f140e5824f002a20fc391885d0c111c8e3ef809f004e006404d849b025e20e43dc8437024204fc3918d331a821384252850b0982210a00ac15b03963f3c00a87f5013e00ac00c809d06f621743fe860909361fbc3d787e9073e04fc1c88dea802b056c3e4815b0fc2072c04f809d0136005442e86090936027c04e837b1f9e02640158019073e213426a8509114e1f3409f87f890bb027c04e85c10ae921367e78099004e0064097884d114e224c3e680a3024204fc65c484d813e026c28284c08f7713440909048849f072c3e2824f02b62134402809f0132027404d80a306f61eec42e88ba8f77231406680cb013200ac00c885309aa1eec44f83a1069e232c1c983351a3d21760b48ce890b70c9436ec5f10db9215e1288d0490670c7c69647f98ff233941f58cde8ff30fb41f88e008fc3033401482228fb30b242e647c5849e21940ad87d903961f840b487c510651f660ad809f0136217426a84c10986170c2828608849f056c3ec81cb049e217c3f087f910ae134442d85db1aad1fe6429885d0f9305a43e2c0990136028c674424f9f9e056c3ec81cb0f921fe4127857d09a6183436a87c50599093e0668099013a00a404d84cd02d238746748db3049e1834374831705aa088c70947f990a61fe46d885dd099642aa45fc57b1147183436a8e148f931f640ad81cb0f92386404f8099013a026c45f837b112e15ec05184d319d205a444987bb09823d1c45148bf8fb2056c0e587c91c3213442ee809f0132027404d85730aea15fc2e384c30afa028c674858f0f0e05a47d988bf1ef2187270cc7ef1b62133c30686d5013e02741bd8e188f931f640e584d5098e17747c2815b013e026400c809d00520dec10380a30f9233d27c2c09f013a36c43f787f9087215d42898f848ecf1d9c70dc72b08a138663fe8e1583f20b2a6d8c09f013a) (ReplayFast.packedGroup 6 0x1b460b916106e5305e2878c1686e730ec03680d301a201ac034850f0712305c1b98e091d5e054c08186ed0c9619d405a8f3d1f1e2fec719914f20710dce036806b00d205641ec8dfd1d4e040c376864b0cea01b40348dfd1f1e141c5fd8f511c5606a41b94c3b823a0d9c2d485ad217a03540368025002e303c1cd839d1c6e14cc1f4856e981f303c1ed83d91e99303e7a783d71eb9239606880c3039e142c4724bff889a049a5fbc31f0642034c06182c30d662d968bb806d218e209e1178e508d67005c35944e988e61f1a054c06d00ce0efc63f80a909d118de04a81d70c6d1e9e30b834c89d301b403384e9194a01a4615860702061e9c0e583108f4f01ac036806718be01a461580d1018614140e78ca706ce0d7428781ad18ea3234651827d01d60b5420387a7210913a6033806d00d230ac0aa87c681530efc033806d00d230ac63f811d004a005c2748ca3104e32940aa847309020f546538c9716ca2ffc64680a9187636b4132ce37073502a6033806d00d230ac081806b18be02d433b902b181e030c00b8c1317ee02a4132831318d5304e01f8181024d303e033806d00d230ac081817f033a049c01f8bf697ff2ffc1b1806700da01a4615810301a6034402e8bfb1876024c1a2834b05a6422c3148ca9181e10240ce904501ca2fda607c0d10186073a5fdc0d100422fea5ffc06700da01a461580d10042069461d8bfb832205d25b2c8ab00da019c5b786149157009400b84db0735209e033806d18fe2dbc28586070a1318541b1831089d3019c03680691856141c2878ca708e6329221fcbfb07922fd21dfc43f077e22ac287850909d23da441345098042005c28484db09ba04bc41348af80d2019c61483c9185d209e03390fb182513a60338021002e174c0998b64887f22ac287882707ae13a41df88ab00da366c27f916f087d209e27483bf115601b47888d8f17a6209a342c4770f8d13a61e883cd077e22ac274916d0d0a209e303849d08c24562342c3d1077e22ac036850f229119962d68ed889d3143c6c943bf804a005c1ce84e9077e15743e88079104e206a1dfc8ab2306181c00b802500ce0e6c23184e9077e01a45ff84770cc9145e06980c30a2e30f4161466588fe1f1c45781630d0a1e0430044e9a30622ac1df806d231245a46cd806d00ce303c6b9860700d234fc0d6840701d201ac6b1805d004a005c2748d990e02423c1ce85371aaa08bc0e9821905a60b54185835d1b1113a624f806d00ce303c6b980691a7e06b420380e900ba351c380866d211e1d1c274806d00ce303c0348d3f00d6358c012801722ce199403c813f1aaa46360e982189a8f030c03680170122024c6658d471b43063c81d4d7380d601b46b1827d051635cc2d48da09b33035403680971aae36628b4d1691155462e26084a51149460e8c191898a1e22aa8c3cc091afe0f446c151839156460c8b48d82a307460c03388ab07a245a46045183915601b48b48d7ea287009400b845f07352f7e5ef8c7f07b23c425efc3d3079631f2455c8ab004a008400b84dd09b60e6c8a1813517bd45562ed85fea287008400b813500da019c8a18c0f07b2363a8a1c3d3079630325efc06d00ce2ea660a8d9d079a3652455c3bf1156138428848ab80d222ac5d483cd07a644ac5ef8f691a852f7e1df8ba908ee2f7c45583cd07a6450c8aa91831af1450e895806b1ed235a25d4c06d00d6450c6b18ba91ed1450e036806922862e447b48d3ea2872f7c455806d230e35cc8a18388a30f22ac11883bf183201b46ce8bdd1ed14616208805d035a11dc3d3800381ce08c413e87491a5e192c001807aa30708c440d4c1988e6206a455c8ab22de45b430a48ab877e01b40348067181e2ffc60a847707963034033806b180601b46078025002e169c1ce8c190aba22aa8b0c3630c292f7e5ef85ad00da45848c18d9d07b6366a8c1c3d307a236a28b0c06d00ce45846074bdfa2de2f7a455c54311554576036915d1ebf3d7c1e9918187a23caa7afcf1f192b0f6c78e4bdf80da185442c8c950b5a2f7a60bcbdd07b22f4a5efc4ff07a20f341e98f5489ff2f6c232c3d717a50efe60b8f5f077e2f7c1e883cd07a646042328f5909fe3d528c0cc171ebe0efc5ef9155a2de45528bfc1d7041945f60fe8527073945ee2bd81f922f30b448b8c88f0a6145561e683d30c2a44ae42c8bd697bf305c7af83bf00da01a40118bdf217245c41ec83db1e9a381c8aa8157225639d28b8c06d1eba0f5c8b88f4ea0cb0a0c8324bdf982e3d7c1df850717bd45de1528231218d45d611c8f6e97bf01b47b08bdf07b23d442328f69a2de1852781cf031ed10efe7af8c1700da019c1df9175194a328c1ea9171192d45d6033917519620f248b88c9ca2eb019c1e783cb22e2326a8b9c795214545c62329143a28645be0108017033204b28aec06d00ce31fc64283cf19050efe60b8f5f0a0e0efa83ec2512041406e1e58c749f0b423c10d4c9580da019c5ba8b6f07962db2633c22d1f092dde83e82cc90b3009400b85d30ba20e7a1dfc06d00ce32d46438ca70796327c1df8465804a005c232839a877f019c65a8c9500d6319c5bb80d101861f1c24988af10b20efc0e74f5f982e019c7af901b0a061424643806716ee457485e501b9ebe305c033901b0a0a32cc1e49169193d45b601080170ba6))))) (q (q (q (ReplayFast.packedGroup 6 0x22ac035912b077e054c05680d304d63c0430a87b11dde099c8a9426b80d63ae40a98fce824f02a402e83d3079a44ac1df8153020604742838381181e09ac3e38477024d0e0628383bf00ba054c05483cd07a601ac7558f590b5a46141c0412781520f441df803907a601ac75d8d311ece3c0c04883710dda192c3198fb31cfd01761df805d015205548b2405d824e02b405483bf00ce0ecc65883c9080a327433288ab09d2145c3c7810300ce01740a090450cee0244000902b17fe2ff228bc06716ea03940758bfd0a2e31e23c7c067076632c40688021035a06943c790cb188213c40be478f80ce02a41d98cb1079232741df811d01aa03440d690cb22c638dc27d44e981a20b4c05683bf0206049c03383b3196202a420284e901a601ac63282d519260d341e48c9d115614444309119023a01b43e8855b22c6171c234468f83261852332c06b00ce319413e828b18f216a465b44e980d6019c632805d06ce0d7463c8c9304fa03ac16a81ab0f4241121d9c1270152019c28386851969049e03380a9077e04740938c9d079232c4286850708de32d423b888c8323170c2e58302824f02b40338b751156458445580a900ce0efc08e80ad024e32c406880c3039e06440338b750c290646202806b00ce319406980d1004606740c8832117fa31041208091007e0394637828303ae0c4c1d9914f1925049e0338b7501a2030c6078cad1156141c7c78cb522c211dc0e7819123163102056c3bf00ce02b409384e902a6055464244e9824e02a40348067184a0f4c6f94127877e02b403380a900d2049c61283d10a1e414a093c3bf015a02a4033815309d2049c23b866489d3019c05491010792143c641412780ce02b41df815301a2030c2878c831f66312409381cf0a0a22ac0338b6b01aa034c012801700460e6c22d8615033a06441908bf3097e20ec12083ed07d2092c6364127815a0efc0e5811f0fe102b603380ad077e01a4612810309d2457464180a9080a0f2463e878f035a11dc3d28c710d1e19dc8158b6b01a2030c012801707360e74226845f0a6e370c62480452236049a3d2c06700d230940358c5904fa03ac891478f815a019c274866522b91a3e0568067015213a48ae83bf00d2309408183730ccb141464344e9815a02a4033850f0a0e321464384710f8d09ae06180171dfa22ac30a40ad815a039c07080a907a20f341358edf1db210b4685426b8b5a02b407080a907a2030c036801722ba45245e38d1b22861854135913e815b02a41e8806d00d602b427491491d3243ac7d98e6089d30efc05680a9079a01ac2748e930dda1992274c3bf007202b403d85ad1f663f72056c64d015a13a41df80a907a201a46f88103205600e406880250042005c1cd8bff089a346c0938c1302fe05d471244e981520f4c03484e90a1e37ca274c0a907a6143c05485070d0a3cc21b9c1ad08ee050a056c0a9079a01ac74983d11e2a192c37c806d00ce169c2d6878f1db2104c2a182810b0902a603680a9015a0dcc27490f50a1e3c72274c373077e01a403680ad1bda02a40a9806b1d2a005c011850f1e3a03a4274864b21d6348472e44e9815a02a41df806900da37b40a9810306e6143c78e80e90a0a3c840d6840709d20c9433a814105a639a4036806b1d2a0174118827d226913a6034806d1bda01ac74a805d05f23c1c14482d50f4a41121b9c0a9077e01a403680ad1bda054c7af8f1f0a0e13a479040ad81520efc0368069004a005c61d8373015a1a3c77a8de107b63bcc1ce85070a6e3bdc5b28c188d1f02b41b983bf015200e434781530206239c21690b90dda19348158bff8186009400b903b073605fc5ff4c0f804a005c5fbc2651f11239e3478153007201b447390b904621bb432686991f66367c5fb8d2507b6349a5fbc1d3004a005c128917c91cf0474012801707360e742d38e370faf14cc3dacf890add1a3e073803900da01ac0348dcf1c1208c41ed81591c0e01ec32986c9085a3384034806d00d6373c13e8025002e0e7429b82b304a23702216c8590186005c040c0811b5502b61b983bf015230ec01c806d00d2181c7d98b65085a054c03b8de11b821f5c6fa868f19c23be4056818f020a36d2347c06900da01ac0a98dcf0072047c129c1d304fa094c3da83510cb6423c10c82d3061502b6034806d00d6373c13e88590a1e381c06180171df2239c34786c90159239e034806d00d6373c13e80d501a60174011817f031e36d404981a7062605bc6ec849f1aae090470282430806408c1a888e48faf01a4036806b1b9e3ecc6e081d304fa181c42c80d101860d743eb81cf05a605fc10c86a120ea1ed44728ce08f6b0944052442d81520efc61d806d06e63ecc5b28607007201a43da80e900f6192c33a842d1f9e378408180b51dca1f5c28282d31dee06b40a0442d80da3ecc3038c3b007201ac0348dcf1d16040c034806d00d6373c07487a100ba2d9403d864b0cea239c750827f035610b43a448e780d201b40358dcf0fae0b4c2828141035a3ac23ebc35d06151ed61df80a900da143c61d806b1d5a3f3c7794373815201b41df8373181e181c60b81530fae11fc27f8c3b00720344061850b0c2a0d8c0e788e517ee0c840c888e70f6a0c2c30082d30eee15f47db87591c620fd46754c3d85a643c260bc06d00d2442470343738a1a) (ReplayFast.packedGroup 6 0x45f6265876ca24b0e3c892517783f2435a8b7c05d106945b62ef8b48a2d307e454051678a2213d46764ec985260d3271cc1f91d9112a625487868c371784272843d1c72186a8b2c4cb099e2cb2348c6910c553d7e21c8f5ea2c7137c2344f65864a3d92105c05b04151e562eb8794a2bb01e4624515987c2129a85ac0eb05024082812c355216a3dda7f6d02508ad3b660fc8ed89fbb07dc7ee425583f20ab412a4de782a6379a6a3cc131fda0b2a12bc1f91a8e095a8a9c5df0c91454645682cca29f1b34340514983e2281a8a1c1231fd144fe2f58e22a26b048c76f51318be218b2815c6f321853aee75d860c9fab40ac37f44a99faa12a2809c05b20260e6a895c5df1609112e016803108953a860918ea0a2470e347e1511b89223bca88cc4e110b944262ee90aaa01312341c690090c654406091893091930074018839a8b6732042d987308a33174428c88c8954b17742ec8aa4a1f70ab41a950cb80ba1ef2863c14b05f142e621084231d1542be2ee85db1515371621a8dc4a00f401c30e508b89ca44c26e2cdc508d9414e0f6907e9a8f351c35f502383e20b2a698cd310c01400e1d78e769137223c44d4fff83f229da717c11f1c5d3fee0fc81f713b93f3e2eb8fce9fbb07e44eb4fcf8bb62d027e5c4d70882119c71b83771f7701641ce4fb789ae11047d9c05b00ae11b27c1c1f91dc93da67fd85fc9ecf0a942d74f5f887a2c927abc75110c13d462bd87589e6310e4781c437167d3c060fc81f7139d3bf6111855a9df31d3c37a4ef788721cc271ac3931c693bce09187f49dcb07c45094edfa05a116222fc45f05953b660fb89de9dab179c31e4ec983ee274a75dc6f721853ade09188d29d6343547b94ea1a05a22ba745c5eb0c5522d645a82ca9a3f10dc22944e98706347a1c2c031003e0e141bb84e89cff0e6c29c4e69824a1fd271fc4d3135938ce269898e9c631ff43aa47f58fea30da717c32d221938ae2ec85fc99cf105c6734e1d83ee226a707c12516ed382609282cc9c0f15e46404e059f4614aa694cd290f51380e0928c109c0309742d74dfd9a6217fa6fbc09f1ee2119c2348377025200ca6f2c31d1a593786085812c9bb30c9c655488780ba221a434c05d10d1373e1968caa9b8f06ec1a54dc5823a0b326e0c123059936d61888b9e9b5b178c196861c9b5736942d74d9f8656428c7e983148ea71cac3a94d9b8be2156a6cccfed0c39362686a86009ae73a8c6044d4785820b4269fc12502462382698d1510eed34962f590ee9a4320e422b4cb3886e32ca675ceb7190933a600f820899cf108c2d74ce586363fac16547958f2a17fa670c3911f8532ce09285db1bed32b67ff8f729957369c7b94ca9840214e2653c1b1039d327e0d880dc98ef1d648574c6d824a31aa3f2c05d0fc931ae41c845898cf017443c4c3f8bd618ba61dc1dd041130e62eb8c80986742a43004c318bb6320232cc0e30cb1197e0d6865e8c7f03a431f463780c618da3f0c4db0fc130be2098ed498530a4c7644c19887a38ba60bc40b0f051dce14387728ee301943b8476b806e1daa3d2c05b0f49145e0de8516837304440dc4c13865a3fc2608c4c9182112de0de84b6877f152c1df4c0f85323eea151c1bd05452ffe14b8f8297fb150c31a4b9788522d9614d80dc92d33f2c166495983f2095a473c6451eed23960ed8222915f048c824480b83ee202a455c49b0c1122363a7852a90cb0cec6a0486183e615ec44d4859852208a241dc02d00360822416c0ef227d209e0ed82268ec303cc05746358ec218d240dc1d719d1202602b81348fe32354469848d11bd1f4626d84688f8f17942ed85e116c11ec61c98b34896f046425b47a783a60a2410c43b581da0ed23d2c25b040f14dc0ee82068f43256403c8a368f1f135422084be874706f41d1477f899a400a376c54f1b651a1671f8231104d19961a58c770689117e22f81f103ee25e222fc95b03f225a221fc0fb039e0b0c216c4dd07f90efe2e085bb0b8e0794148822486c33eb40e7425381163e6c0648161803e3eaa056c5d90a2a21942fe40a98a86387202ec16100ba02a4056825307a601a41e88e0f079a380c4558b9722c201ac6ea85ad1bce08c42168ce701a2030c7c78fb31b8e09440e783211011094e034806700d630c460f83cf079630bc61485ad1846141c61984711f663074116881a82c3143c02e825300d2019c054843f02c23ecc60e416180d201740338253015a02a421f88591156181c1b08c2300d6307c23f822d0f6220b440d85db0bf61dfc341816084a702a402e843f015a0efc01c83d10c0e01a445588591f6637141b08de501ce01a40358dd3045e0344061861506c6073c472817f04a6339221fc069115e0f341e88e0080bb02a402e845f087e0f341e885051eae0efc21f81530d0a02a221fc45f00ba0efc05680a9023a181c033849d09b611b4220850f0a0a19941e48c9f08ee22941e480d50186019c012801707d232641f684a5087e368461c46658a0a03540688067004a00846598c9b08ee22941f48cab094a0fc461f843f031e05da319c4c908721142135c777099210e4135450983a6319a22fc05d015a458c24d845f10b2142228bc4b902ed13a6101853887670b4c45c43818b120d6c3d3426b8e4a1142093c44b0b990176054805d07a20f4c1e681271eaa)) (q (ReplayFast.packedGroup 6 0x7bc28d81cb23e20aa41c391b3233a14e2154d1f30a360f7c80991d30f3a0aa45798a85146e2c745b082ad07163baa1efc5391f160aa45798a85146e2c745b082ad03e239441c5c3af16990aa615486010eee1b342be8c33099e0b8e8118a18855329a45418a5d099e40143bb87251f8629ca0f7c2a90ba2465c8ed81cb0e3211040f783870557066423641ef85523d7c0e591db0e32146c0bf82e30556474c1c281ef23a60e140f684410a3618841c542ab8a3614e41ca817f03de0f0c220838b0c420cac0f88a0b1466177c1ef83530de61bc43708f79055648221efc25111f20ebc510438b87862b2c57791e50afa0b2c36886d50e1a18341ee8ade8557187c0b281f589c21e3a0f7c3c308822a0452789dd14b6177c195862103de29c41d788f903ea0d4c37986f50de21b843858f79062a0f7c30e8287071507d60f781f5055608cc32c83df062a1b7c38442e38552072c38c88530a36175c2ff87810dee3b043b4853905c63edc903476985520e5c1ca81cb0bae17fc3c086f71d823d7c38c88530a361da417187891bdd0b8e2c882e28f131e241f285d70bfe1e0437b8ec110a61f8417185af054a0d5a3c4c3c30f110f761ee83af07ea23e23c4c5d70bfe1df438687770d9a0b2c0f889fb13e215f44fa831118720f741d783f51a2d1da63b4878891f30c4468b4789948629344e783c3148e0c447cd8fdb11f11c6628d91dd241e027429c91f9241647cc6f78fd70b26008c67642a98a360aa429c81ed0a36476c0e5920f0e3236243c48d11065615f416582af0daa2eec50b4d1195aa0e34565478994ce0e3452d4719a1ae1c648e4832b05960abc3698a1714161cac51084cf1f851c665338a4f099e0b2c31086d3086a386a171c59319d90aa61c3851b0396404c8eb91e31a22013c1f0817f203244148e4832b05520abc2678a16855f07c472942a9865615f43b6860d0f123e1c16086e90e320aa415782cb062a0b8c1ff51c995aa47942be84cf0cd5441653389dd14b60c4448380790246302280ccdd10eee1e0436686f7203247241959105059547f61228352a39337443bb86cd23fa133c8e450199ba21ddc39292190ed3367c19582390ed2406290cca451486133c7e18a46a42f16342b8521586a60b2c909c245062946e66e887770d9a0cac8dc82ca8c430cac8d190b3059608e40b286cb0ae212fc7bc857f09c21882908c57d0ed9483e8ee8e7b23e9483611c8314a41747e48f451eb8656394a8f2c1f113f943ee19590fa9d7b47dc2d74e459eb23cda42bcebd10ae39128ebc51b23c614e402c8d109d8321a419591d69c97027c8f54d11a3ca39fa684ccfd1d8234441258e5699fb33f412282511a1133f667e82471c9548261958316a33b07b46c44f5b818203341614f599eb218647ad417382e646728fbc0db23ed481e8698570a40b0a3c14a8570a3e3146c8f891e3070a16a473f8571240700748ffc28f0481476e26f84d9039647fc8fa91daa4030c3c78651dba3e6476c8f1503381ae40ca8ffd1f123f1387e8e08e1ea3fb15f461c51fb8b5237ba8fcc51b0a7216a46f7857106ee0a3c1f491f781920b0a8fad1d323b647ce2c88ce71bdd47c673d91ef8a3647b62d48570978b00b45e251eb86ee00ca8f4c37723cf339c1f451e586ee14e28f1cdef0a3646fc8f0c01d006239fa8efc1030285477628d85710aea16448edc38507d1476615e827687070e0c1f451a18a3646828ebd16f237a43ec43451d5990a3b841188e9a8ed315fc2b844a38dc21da42518316a2db1f1c8b651b9a1461e0437b910586a609146cf4f5f9ebe46e428d853900a644120b8c1710366046a55fc327157d0d5619583549ca7394c87d51d38a3637bc2ba81dd237d2b9e1f38dee84d72b9c1354f5f8a36474a781cf5f1e062cb28e9d1b90a72098c8d04e5f8656397a8e8c05d18e220528d7c54314653dd62eb8f751ba136368d78d8ca39f17d416285cc95230cac548515d83e245728e6c9ef064e27fa8e5c335065627827ebd1bf1bdd31c66388c491fae38f28e4d02313e5471e1958ad4a38b0bfc8e1c1150b99470606380c5069546fe2ba85930481242652e89df150624247ed8a72858b0b148df509980aa42628dcd1b701de0212638d1b918e146868d08570a37f0b1c01951bd80ba20528ddc29f0449000e031800295230cd454851b9846608b462c4923a316248a8dbc321236b17448cb51b3963a0e3459c4ae7959a0e3456b426b95e62bc456b8ae704d640128d7d1af1bf146c61958314a35f054c6494c719d123f5c63851ad80b204ca544c33515113e5619583151f2a18823cdc6db0f3546ae26e8d2ca353043408785cca34f0b1c17d51a5836a0d2a8d1c2cb06563b4a8d0c3210ba216a430a819f04e5467e2ed8a22a33b112425f519b8622431a8ccc5d91695465e26e8614a32b29ac52a8489120146468ca9191091e12044a45195964e24fc2448afea32746548c9848f0902246a8cacacf1582122448c492392462b528c5d18b0906462c248891aa313462424184911281464e48b84851585464658484851265462649b848b163d46168c49185091e1214583492395be1214491518f891a124c49a4a5f94be12342418a5294bf297c2438a50a3172b042438acea3132c9449e848915f946164988481128d45c68b882caa3072b0c543813f122d) (ReplayFast.packedGroup 6 0x6b40d585890f2a2e3c1e88464971f17442e78b1503ee282a5c5c53b17b22ec421d855517c102d681b8675045e02d410e8f1920ca0b4c5e888b9176d2e2629d8b99171e2e2c6cc85550c962e2481b822f1e312e0e2e78311170549f693b82bf057a16b493e527f91d60494466527d88fe0404017801b0c1e14440db927c878303a41e0527d8ba2173c2e98311039e2f1c5c1817f01d20564338927b87422f0293bc01b057e0af493b527989062c0a93bcf9316d509d67a18f4104e949d61cc8bd496d7173c1888b6aa4e7493c24e8bd696ff0e645bf524f80aa493a938c5d10ba60e62937c2870b0d37ce6978df3002300441db526d91ba048c4d54179837a12cc0bc490b8656242a935c11702e949a61128302a4cf2aa41938ad695c32acc1938ae0a4cb3c044fc461b82d2186a895c5e1225512c6258920e84db17741364fef886e120c22942ff824a0bfa7e9cf731fa63dba449c4cf0996224a609cfef1825429e12582471a9d35ee0a98d7a8d3f17a409f869e97df429c16540cd81320274065cbef01962fac1228bf08197091c1258c46802b03340658015068931a626a84c2988b00ac00c839c97df2fbc622825118d1456e8ad82ce9c03163c7009012a4c700c401782c8a4c3182c91f525f813a027c1bd4ca9872e32a292ecf43077e15c292dc5d311a3243c09288d0a4b3173c2e9849c97230f445ee4b8b97162e445c780e90875415e2bc88b4972b415c15b4b8b972a16b45c5421d83a608bc10e5247938a07dc4b74f838bba41fa4a3cf830ba2174c4a389d29f0717442e98f82934b1bf439a494783ee298a3bed0b10efa05642e78b6b0622072c4d2477d8b9e251c2e9877d1269447688e9070a15342a471552438af6490a592d0290a5126962e99247164a124408f89a4a4af14543b7525581d23662929c1dd22d92c962e785d3164a04944db52518bba2bca927c5d10ba64242926c1231359492e2e7812312ad49261cc8b6ca48f174c46b8125126947162908570985b07dc86b42ff89a23fa217dc5d3064230b20dfc2fb05fe06fc8e2814aa48b0c9418a524383f222d2175c5cd0ab60794175524198a60f4c73a4fb5803a3ed2175c29d05d6088a91fc1f7116948f62cd8864948710a4521523b866a17747f28647214548e621484210aad0ac68f98233056148de2e984d70c2948d67458de31fc148ce3098272a4630164233522f866a0c52916c0590259485e2909216a45716342ab522992ae121459a4a8f95e20cd45474bfd88262ff2913c0e100fd489620c83c49fdf3fbc3dc522381fa1442910c01f1f25487e0fb81f1147d47ce01d91f2a43b00ec03e521b8452089417381e48287041c0a14b93a35204b20efc1df17254866083816e9e4f3c9c1204ffd9ffa408a907c4211aad482e0f19120a40f3c9c7e342b1a0ae0ac28fcc39d005e04b28f9c23300f5125623a8494a3e300dc03e51e59902478e2ee85db152947760518906a3b7006c8ed41c18382053a8edc02f0739475e2048251216946ae19091aaa3a7078c14b8222a3930034009820ca36f0efc7a08538a36710542c5519d89aa13c425f5199853e08a269bc1231a6d22d683f85b1116941ee073907b00fd1916322915499cf10841f4459199ce16442b7519787ce12f28c5c4d3186545b602d8e4a9f3b178c7ce8ff0a09b06c404d80fd2099457e0d88174a06b06d481a466780be199a406c09d013209c440651518aaa3e2a326c16f0c9a01f2791c4111e45448e20284751e45441604e829701b941c62058371076d07ae12081eb0add19c601c8670a08b0d6430a4c51835a314280cc51b0ae1404e2c785709f0f135c2208f869fb7039c03f4fc583ee3f0e2bc866a9f0f12fc0b28316986f048c61b4f818bb630da7afcfef06a93bde26884589b5b36b43cd8fc49b8b01b40358e9508ee3a7231ec6cd0c7a1d642638dc49dd731642a18c7e9d830c9c16b4e538a2a17642bc8f8082e713640b9484989ae212210bc063042d1f6e04b87da9c3701848224df380c2457a6d3c22f20e11e462a18791015136661eb803d00f9190e8be85db0c8504be02c8fbf025d362624e8bc88b4b17c42d2862c9a2310cc4e74c39899e448a5ffc05907351dfe4b4877e969b07344e74af39b4e17f243ac11f186d165e2cb8874957f16643184a5d89ea43ba526cfe30efd290e14a8ec2939f0cfc19e80dc921345441aa48f99b0a32140a98df290fb15c45ff855a8f8f170c2e2811a8f43132477b47898916124c43e464d8d1219323bec491091a24a23b4c5d722d91c6621c84568e1b070c1a541efa36e07ba0bec1b102f91c2e55f8af28e133a441178c7a8a3f147c8f046f58a3614e232cc7c723310aa61958d99059507be2e881cb03de11fc32c82a9230a07ba154c1cb03de0aa42e8847f0cb3465c32c871885530aa48c881ee8c43164c90285ae855307bc23f85d10552465c3108659833238da310c1cb0e310f7e0f890d687bb428c1c5c78105571bdc1aa42a983de072c85187810dee0d548c541ef8aba0aa40e581ef23b61c6418882ab070e0e5c1c58f9b150a28dc58e87a103e214dc62442ab88821744155919687170aa47af81cb0e3207bc28d83dd0a72474c7db838507150f761ca839707170f0c1c5857d0c021df438687770d9a0b2c3ac81f1146a28341ee8a2287170c447cd89088553))) (q (q (ReplayFast.packedGroup 6 0x1bba8f6cbab198d43ce2aa82248ddf1bbc66a8cb921e62fa2377c6ef03c633040d881b5197647861898cc6a3bf16b46615133836632e2377c0d7224116268bf805f036606c40db81b5197232ec6698cc721e632fc899828d0c32024c0d180d90cda1dec37784770b12470e665853b07893c6e1728f1aa2ff104c2078ccb1f423332879c06121e644ce07380e9215a330a1ddc477077543ce0da8cc7051a06dc6698619082a06c465d8093034619b437785890a763d0c875c313198142b62d68ccea0eb003466083bd0a763d0a82fd1d3012a33027e3c2d304453ec607486669eab03ec6614f1b844600b40a64dc585223d041148c9d197903ae29d80eb199e0a5c660829119860a7c66a806104f23c6c3a285890c3236d62838cd281d70a5c66080950522330c14f8cd500c209e407584090fa9003e0d5806105aa00243809085211e003c11040098012002c82f4da381d609e414e8299197e33045c78b91197a41947d886869b1309c4122823313a10bc665c82f1198d343e08991c299bf33343ce8cca856309ec12290ad0561337623b815099af0f441e98ccf0a063342142c095050a1c02658ce21080a329e20184091996333466a854f0f3932761178cc505ca32fa610c3791a1d30160d58cc505ca32e25f3c11102952f962d48cd497c332e45ecc1b919752f4613c827b04fa0a046608cbf241633525e6c0c9084633340468e408c6f06b40d4863719712f1e3628cc301d608cc01d807f0caa1c845e34bcb998608cc07582811e860acc1228cc0978f100438e4bc381ea38845f486c5046600ec5d84bc186b633120a8c15119712ede7d580c91f252ece1b38cc4976303a403f471d81d610ba362c3d107922fa48188cc88d0f091434346bb81d61be438e841307a210ba197c2e519890ad613d8095118e091435d90670dde1b14868926f065e0ad25d3c28719bd1d6e2b58cd519a6105414782c304b62e9c65e8cbf03a60a2c2c2875b211e0884169830719892eae16f8cc4974f3d0c2b0831119892e6e04a917e973322e465d4b91845a08c465e8be901f32e3c07c8cce971f2e3484a8be8971b03ac14582310f230f445fe477384fa018c106902103a2075c1218fc71981093e000800b049d01c6209854303ae025414580630f220ee437f870520c2409c3b982d300e22e2c3804637918232ea038c0710c6e04040a64b8b8346053a5c4c54306da104c1de45478a9a151a5c1cb83193a0f447aa4b8387920f346584b7b8afa240a5b5c32b14312af61958aea951f2a3c1938abc95232ae41938aec924b0cac19a8a8c922b0cac547490b86560c9c52048cf8f4e0c9c49247a792162452385ca910e151a667b98ab88a8b14542a2466197462e841f98b7a8cb730140aa8c2087430e84125824519b90e8666b82471b790ae669f893e84eb09d408f812312e909d647e8125119d079e7208d92832f065c6d183f1199d065e1f983eb1999050601881e723c20e8205ac2bd016a42c45b540bb8ba244ca05ac5cf057a0c4405d825f0132050405a85d305720af40cb8b83176643645c6865b0b5a054c01d860f178e03a413a8bc90a220f04761840500da2f0a32dc153007610042188bc701d20f0413a8bc88b7f2e445f2427580be14145e584070b7e192c13a45bf979606b408180950cea1d248ef8373050a0a0c1438dc517862efc5e684271851065e0cb85be84eb17442e98d9907322f0205dc2bd0cc21a6405d82bf057a090c3b5817f0b9e174c18881310f4e2e0a05dc0bb01d21a6430881410076173c2e982bf057a090c18886611712029432d9061211201fc1178ba50b5209d42aa8bcd0a762f0c2048b8f0776122c6c44b898b9e0c442e9817f039e04c45c1815303662e3205dc5cf057a0c4405d47a78302329c5cd4699828217442e785d3048616b42d485650a761e9c5c08be70d322eb42aa8b8597b62df61e692748d33038401d85d10ba608bc0e98f190d4240dc83a86990c9602940fe90eb02fe047c1c7839902622e123d3c5cf0ba60af41ed83111b111d8e2e787628cc3173c1888b7c828319840a0476386222f02330c25b0b7647b22dfc05102691196169877282e3016409a4141857a173c6da40b58b9e0af418880b524ee006c15f814101c243cc5be41418042009c0a08da5016a49dc2e8883b173e00ec121802f003610042e885d302621d8c0bf8b7d086202945e386610e4210bc1eb927a828349dc2e8883b173e00ec05a8109171a0084013802d0b7216fc2e982b904860364098817f1852065c17e8bbf16fa088c07080a5174a196c11782d5211e1e9a05dc5ad178d02d60108027005a16e42df85cf0b7a0afc15c82bd06222e0c0a080bb02362e3405a80dd02e206ec17e8bbf0446496c16a8ba4816b16fc2de80bb0236050493b82bd0b9e0c442e8883b173e49f42d68bc701d20404017801b005a174c15c839f016902ee08881b30042009c15e85cf06222e6c93e8bc90c1e16e430882bf057202ea0a0d277057a173c1888b8324fa2f2401080270c1e16e430882bf0572054c5c6811103662e6c05dc1cf0a0a1a440d0825f17660d2c1898bbe816b10042e885cf054a16a42b28b89016a192c90e90eb1b320f445d3855517a502d62e785d10aca14ec20086750df202d45c580bb083e15545d583eb174d02ee29d85bb0b723bf416981410176) (ReplayFast.packedGroup 6 0x8760318cb9043a189465f8cc505aa331c2a38be90a12087c29d82d30512162433d82b719861a861ad8344856f0a249058509043e14ec2a38be904622e6c66080631972087416a8cc705a61dcc15b809306a22e6215bd20b0ee60adc0058f850d8d19ee1498299198633049058231173518962aa821e8a8f00bc00d8bb68a1300bc2008faa89db331c6ba8cc081ff018c65c8021004e16246f180ff198e441c16a8cbe881b0fac6828ccc843f00bc1e1421d805e0f0c206842519a6018c65c8401035a1064667927d02020a2420f8ccd012e42142398cd100c2427481380c9003614ec7c98be9198a15543038cbf093a206c10f821d0a1611146608231197a11b43d28cc2881b00bc7d5407f881a01fa275c23108ca1036002821886df19ec40d4111852200b47e34089a10a0b4c113406380c6022466a811119760cbe1508cc7053643aa044c1111976018c0448cc302d70a4c663828f21d502260448cbf198a0b9493b408980c6031c00d816b04622e445f48089199503e690585430a1203e465e416b805e05ac2048413199e1e5c665416ba4160cbc0888cbb01260a2403180db005e16247d58ccb0a8605ac3c5432f80c6036c0638111197604540898289005e008401380b30352069c6698cc70d6a42c4614829d19aa2fa46618cbf04620cbc6658cd717f90cbe5bc878480c70454089802f16f20dbc031875c816f333429d879c80c7018c66a8547004e00842c4836f01ba0cbc65f828901be42c471086c517fa2fa2031c547004e00842c4836f01ba037c05b8cc7065e32fc03181111976024c08a8113051200bc5bc840d0e223334276862509d617342b4834f19820b4c83b86a1211e1c3c380816d0df518962c480b70e86331a276cb790b12044c08a80b7198e1c44666853b09da189466547118ace1d0c2e646258a8e009c010858906de037406f832f197e0a2420590b11c421b1431a8be8881b009c010858906de037406f80b7198e0cbc65f8063022232ec049811502260a240178b790c4a18a42e68cd30352159c666840d094a19b438886fb8a421bea2a3c36f022a044c0178b790a8e1d763c28cca8a8f02dc663832f197e1d742a38cd48ebb0cbc65f85a9198608c48f947438c4a0bd41a74547972233148178cc286df0dbc1f1d27d199e42c492d8be886df02dc663836f198a0b845c5436f88020cbc65f8063022232ec0498289213a19b43a287110a8e33541b7841f07c50dbe0888cbb01260a24200832f197e018c33687110a8e333466a840101260a24031866d0e2242743a28def06de1294669842507c7332c2a1858486df1004017801b07c60dbc1ce8cc88a8f100421384290846332c6698743199902de1978cbf00c6044465d80930512069c05b81c10a8e10042138429084619b46658cd3199a1c443a1c4a50f05151e05b811502262de42a380b7022232ec3ae874319991d7601780b70eba36cc66581c1022232ec0498289034e0cbc65f80630226045401380210b120374275866d0e220dc42c48b7907c6127c66f85cd0ad243aa66fc62309f51d7605b81c1022232ec0498289034e0cbc65f8063005e009c010858901ba13ac336871119a61d7466684a50df70f8c1b886fa8ebb32ec3a1c56b21d51bee6d98cca89d736cc66584050866333a207ce2101b9070601080270b12037c93e80dd083a333a05bc1111976069c1978cbf05120084013858919aa070406f927d01ba333c20c841b1996334c2a18619016e1d748d940b7a4fa333c20d8cd3082e333425280b70e8613aa0e0ccd52242044465d80930512069c1978cbf00c6103c84e8745005e070466986fb0a860f0c66546fb8c320a248d941c1881e00bc37d8ccb03820cbc65f854300c6044465d80930512069c84e902705a6206c110878b1982074c5c88cbd1cf6330a207c413081e337a890c589224217d40a75121822a044c5bc85210b990cbe1979120a4ef16240a751ed805a0892890c02d04450a261448279005a088c144912119aa0a348f65121851209e40169120851332fc13e8cc3004e49dc1448cc7004230a293bccbf04fa330c1448cc704f240d414585a119a949d631585c10add3f6e0d78b8b05c2331a5f0c1ad03522f827a0c14b1971371601883c2993b1024146870097b3331c5e0c1ab1972069c5ec45198b12052a232c2311fb50eee1dd81af198e2f04149858916f210fa1ddc3d124fa104c0328287012a19a43a4866d1f4e192c38385190776150c65f8f4110b232f4169803b00fe371465c8477002231421ddc095050e104c28c806524fa4274813866d0e0e0f442c4863b077632e46e28cbf08ca053a28cc06524fa19b438383d10b1214ec31d83bb1972052c0a782c7022a327428c883b1979443e143823a994f3d0c65f477b812a091481046efa04e206a2c4d2770b1249d4667877b199603641eb921c8b1349d466785890ef6329a2c4d275199e49f493d86ef197e068c85881b1036a2fa465d8cc701260a2488782310b122f94661527d81d247ca93dc53b0ef6332c93a8ccf01b2139c3ce837522673904666477ba26649d466784050dde32fc85881b1036e06d45f48cbb19a6331c07484770ef549d693a927797d2031404552758b1249be2d38cd4a4b7039c8ef521da03a3322905c0e723e742c45f44f1b81ce47ca377c6ef01ae3c6c66246efa162)) (q (ReplayFast.packedGroup 6 0x4c65d80090802104420580a919a5002601080270b120024669800f01fe335421480dd1c42051400780ff19aa07640048cd3001a04640448cbf0082332c0318cb900c20a2401080272162290c3628be9198632840b587050e0e409c32a84eb0276020a0b5c04119961b1407f8cd50012334c08c8429002632ec0179071015302a4666414581fe33540448cbf0012334c01080272162290c5f48231198503fe007800919a600840098cbb01fe330c89b8ccf0232022465f82890082332c2a186c5185e1c1408dc7450b0903fe0208ccb011232fc0048cd3001e008401390b10e662fa45c68cce801f04640448cbf0082332c0318cb90512046c07f816b19aa150c0078cc705260a646618cc11722368c8328ccf0d521c1c7738b89199a3e2466440ff81b604640448cbf0012334c0208ccb00c632e408080b324fa482c6678cc301fe0a54147814519aa330433e85430ddd05ae08c8089197e018c65c828902020a8414d8cc7198206ac16a911e823704640448cbf0012334c0098cbb00c632e414481010972333404b811b02d633541508cc7035643fa0b5c0131976002466984b9199a127c08c8089197e010466585431df5046e06d81190012334c0318cb9020202cc93e920b199e330c07f81450cee1c3c08d41198082332c0318cb908ea334400480eb8a0a334a044c11901120a44661920b00c632e414e8cc7035603aa08dc01319760104665849f0972305c666408980c632e40048cd30082332c044847502d5022608c82911986482c0318cb9053a331c0d58297198202541448101005a022208cc01319760464017801b0042009c0168b79044608942a591ce82231084054c4b907d1003601080270b12037c93e80dd0836333a004c02d001232fc054829d1f8e002465f80a9053a018c65c81ad0082332c23b80131976046408b8289020200b45bc8c510cfe1c1c0889085012a025c0068cc1199a0ef429d822b0ada0bcc2e64111805a046a054c009197e00b466380a90222482c66182910237087c29d82248223331c0888041199604040318cb90152314433f87072096002465f81ad08ee004c65d811700c20a240169085050a003466083bd052e14ec0ec822b19aa0bf42f98619116504460208ccb0202018c65c80a918a219fc383904b001232fc0d6847700c20a240889085050a41d2088c013197604645bc920b19860a4490d853b043d02a60048cbf0222330c90582d300c632e40d6802d044e03ac111400980c632e400482d5043a331a004c11b1986010466580a919aa150c0e08063197206b423b82890202087c0049084843b046c6618041199602a466a8543038213842c482d3198a0d6c1a68e8b061d07060208ccb00c632e4080828f0526330466382d506de3142054c11b1986018c65c81ad0082332c23b82890202162414a81c103b2421416980a88237046c8f940f98a862e4407c411ba416018c65c81ad0082332c23b8289046203e42a18cd50236076604a8097198215ac666411b80c632e414481ad198a01046658477020234bc8428e3b05a60b54663835d21e103e65f191c90779004e07c801319aa00840138589052a0704888801319aa018c65c81a5012601046658061051210042118429083a19b46668cd3199e1c1c08d40f9802633540318cb9034a024c0208ccb00c20a24661920b03b219b438380f9084610a420e8ccd19a6333c08dc37108ee1b141db40f99986482c0318cb9034a0a24049806103b219b43a3821d197e046c16a8cc705a603e40098cd50b122e1c669834f0082332c0318cb908ee0694017861709de127c25283e9199907660318cb9043a32fc08d82d5198e0b4c07c801319aa0104665858908222e1c669411b81f201046658021004e162408d8cc32416018c65c81a50126010466582890202421423b847519a605ae2828cd082371004202840e81f3004c1978cd48027087465f806319720694049804119960a242a184130026046c661920b01f207645f482d50cf6331a08dc16b00270104665821d197e150c0318cb90b12046c009920b043e330c054c2d5198e1a8466240138082332c209821d197e150c0318cb9034a024c0308289213a19b4813870703b208846618b9101f202a45f48013000a0ef409f903e8443018c65c821d197e076466282d5198e01046658413034a0a240498061213a1d1408d85430b120e020ecc0411996104c0318cb9034a0a2404980610cda1c1c84e9027043a32fc2a181011c361e2c1108b910026074c66183b9197a01e48968be8823701046658413043a32fc2a1806302ca32e40d2809300c20a2408082d3058e046c21a821f213a19b470d90850f16409c38384791722088400981d303b20ee43558079046d087e0208ccb00c632e40808021004e162406f927d01ba333c20d841719a6197c666421d843a0a5c14e91e1198108768f6802d043a0a745d58222843b0f8c663854b0aa208740208ccb19aa104c03181650f8e32e40d2809305120404017801b0042009c0168b79210a11d4668821f198641ac16391cf05fa3dc4303849c843f018c65c853b198e154466a80610082332c20981a50512024c84e821f0e8a00b41898cc10482090c2c580411996104c0318cb9034a024c03082890656410a10fc29721d5087616991d321d501060318cb9005e08740d6804119a5) (q (ReplayFast.packedGroup 6 0x2fa411888cb20c903ae0758ccd012e01846658419017a01b4009802b197e09f48588be90462482c2c4813b17360104276413b80c2332c07fc53b2449010605e8013005632fc13e90b117d208c490580090b1201043c540f9998e06bc6da40eb80c23e8466540bda2fe33540308ccb00c7153c74240618012162403080bd00c5022616980090b1204ec0a8407f8012162409e8f4080c300ac65f8061199e01fc8588be9002608c413e8089241618d41e98cd1001216240a58cb9035a03aa044c0090b12018e0a5806280ff150c937406380c2333c93790b117d2004c0158cbf19720184667827d0462482c5fe841301f20f4c23b8cd10a06334a030c3a5002600ac65f827d21622fa4118920b0b122e3403f83d1080a33540308cc1013a0a6c06e80691972018c3d1807180be1d2438086671942192c8478005010604fc10c4063835601c46634061805632fc8588be9002608c45c68cd5074a01fc0048061198e0a84031807119720e9c04d8cbb035203fa038c2a1001216245bc81a5035a32ec669809b01ba2fec30a8193096605da031c02b197e075c04a840521622fa41e8801304fa08c4905805f001216243a487011942192c8478083043204fc7a04061805632fc0eb8095080a42c45f4801304fa08c4905805f001216245e08701211e0864020c2d51e8100ae009802b053e3d9c020907319950106015829719820a7c66a804108260a746638013241642c45f4805f00c20ad465e406183b634aa020d0b117d233241e6806100560a5c6608013054a01044138d89197901068588be919920f3401e806100560a7c66a8413052e330404a829d198e09e40098063046632f4662850f0081018e90590b117d23014333406180560a5c90b402b80d6004c90590b117d2017c2c48061199e413c66680970056332c031840b06e208cc2d38cbd198a335478490cd11ca0b94140853b198e32e40d5870120c20ee43b88cd719a500ae0308ccf00d6162420c80dd00561554433406380c2333c035858907c2018c669841b220a169c2b9406380c2333c8588be900c60f4c2878cd080c7102c04b8061199e004c90590b117d2169c66a828100c618ec333853b00763c2465e4061802642c45f4806119961014038853b0aa2335414086bb0b0901c60308ccb00260a948588be90b123c2465e803b0466076432986c91796089404488848027330c0098071197e0a44030c55500c101c68ef8ccf1986004c036858903c601c4204840319aa333414a809f01b901c66618be5198605140388cc10506477c667927d21622fa402f816d00e233040eb8cc51986051405e8bd905260d6c2d482c319aa090c5d341e380e2330414190b117d233148ef8ccf24fa330c009814500be1004212842719a633540b68fdb035a32e20b6c0950fa901c68588be900e233141178cbd19860d9c0fe4071a3be333c93e8cc3002601b40a28589198a05b488980710802109420f8427197a334c6668cd503a6025c78c828b204e0794106416d998a477c667927d1986004c036814521622fa402f8589198202541419065211e409c0f1816d01ba1004212909d19a607967ed8d33197105b604f816d1055078e660809524fa42c45f4805f052a0a4c66a8cc717b232720b6c5490a9e15da038d1df199e330c009806d0b12444c3d2841f2265004e2d681e3199642c45f48589199e01c46668013198202748838cbf0b523354720828b03ca1e941178cbc8027332c0a290b117d2333c0388ccd21f21c14813821f002632fc141881b043a18fc1698b8b1971004e665814521622fa46678071199a43e437f870f03c61624009910719aa026c1438c17197605b431f421f847201c46668ccb199e078c2c4821f197e0efc0098576843f05148588be921f21bfc83381d7050618fc2d48cd517b2443c14990e8843b10148588be924fa017c662835b198e2f6416a8285211e206a038c1e30b12027c8838cbf199e332c8588be90b52335414581e5045e32f403882bd0d660aea038d0b117d216a466a8ccf051607941178cbd16f207f4038861504ce40641024071a1622fa414581e5045e32f40fe8cc10776334c20283d124fa05142588cc906da10ec03884fd1c7507f614787ea83c7332c0a290b117d210040f185a90b5a335466781fd199a108466983bb0eb633020fed0b117d20f4493e90f920c21c7c21741e5a1622fa493e879083c70af45d991f683b30f445d84145828a42b20e0c3db07522ec20a2c5a919aa051465f8543199614ec3ce8ccd07d6405c664416b845e074c01d8bb103fa1a743294145a15a14ec7a18cc10b1216a466a8291110a051466590b117d20efc1dd8cd3084215d20a2c29100c104660f2822481ff438466940a9880a0f248a6407f999632fc03f8cbd015233545c691f280ff09f4032927d080203240048589171e33542118429199a334c04b83710d8a2f8484e87490e02409c3259061076e3374169807f20aa2fa2054c2a5179a2f1c5f4408999aa10a4669806524fa10040ed81e3197a330413d877b00c718dc0d681af05e101866e290f28083104c668828124160f4c0208cc1012a018465f8b9117f9018666883d3219a209c66382e5197238ec23a81ab1be50106140920b00823d0c5c88cbe80830f4c5fe8ca680270a7c2a88884801f0dd4376400d8a32002601780411996) (ReplayFast.packedGroup 6 0x130212cc0a309a63dfc12c429b8536121c8c7429b8536122c2488af48537249c2418928852f118c7de420d841a0e8466d4289a4c6059a142c29d045506f60de862e84cf0c94906424f83f23922111c5130b6235142b84221891621ea10fc5150bca16da10ec5512331086e2ec907e837b0da4521862c82f705d40bd81bd0979086664d83ed1931085e3fc8dfe841b02841d08dbb04a2375a0fec0a1048e215a0f2c1671f55078e14e8ef083b3031c68141d39e72074c1c68a0683a70e4c79c41d1a4da049408f893a835703bc057419389a231b20bbc58f10c905b619383351599057620b83e882a304143384145863a48da09ec0511f7104ee08f815d229e0b32083c167078503fe1958a8a81f315f42bc8a7481d715d405fc4231aad02f60fb80bd05a102e61939250806b164c01a40b7817e136c2e98fcf0172176c2ee8aab0baa18b419d8ad9016e0d04192862b09ee229c2ec8b3d114a0abc53586150a421a8c70040bf8bb62c7c7e780b90bb6177455585d50c5a0d0431584f5114e22940758125017d03ae7e780b90bb6177455585d50c5a0cec56c8341064a18ac27b88a7114a0b3436686f306a60a946c540bf99da26c205ec88f0a5902e67e785db0bb2165459e40b78bb6286a054c02f003e04b2044c123023e269a041c09f08423afa03fcdf11b06054c641407b91f201ec69c8159184901ee0ab8155181101ce2e185cb05f901c68dd857080c30af41b44043996a32dc30c8c9280832e0c1eb8ca4807713440928ede80570b642398ff08027041c021400d827e122c7ba400b890610dc1c984cf08a1002620381af0e91001e1508ec4800b1e9c19a88ce8007015472540018002004c07d8bd1198500060098cb1000232fc0158cc505be452a000c02b198a0d748588be90b12000465e81d30026037c063802b00e20014325903704320b4c001806119860ac4660821b001a32e403988b9042e069465d4003800232f40e98071000a192c81b8219198a00ac00980df21622fa402f80890e920d740014005800232f48588be9007601c400980c91c4203e40ec8041199100060388013018642c45f4800900023884005864b01f2332400286a9211e409c3838007012a025c66092531999001e8588be90026003465c8e2101f2332406f805f0e0234cc03f8cd3017e332c1e8800703b100160388013001a42c45f480011c42002c32580f91992016c002802b198a0d7471d8c3d043100168588be901f2332400980c3018200240e88005006607641ba8cca801700ac8588be9001a32e40008cc506ba01c400980df00be00245bc903700061d2404481a520ee32ec6608ecf181e1a3a001c0950126002c6608cbb07660862000c0710026037c0308cc301520d445ca80710026037c8588be900f6020c00080028153018466180710056003465c8013018e42c45f4858900e6000c0d68cd31c42020c32590370152332c5c690ed19a902a6009800d197238840d68cd3034a32ec03880c90186030400480a9081a3322054c05b06ea00cc0e8821b0a763e2a041c013001a32e471081ad19a6037c8588be91b32020c66486c5017e332a001c061198601c40068cb90026037c06490b117d2017c3a48701207e000c325908f000a020c10d83af238501ce0068cb90026037c8588be9012a024c05c8cc119760ecc3534071802642c45f482311ea9010680e8cca8057004c7aa802b21622fa40208233046203ac65e81db197d010600980df21622fa402f800d1972331c0d580710e02423c3a4864b019202dc66480a9197e0b54881878b09d602f429d807303b20102054c02b001a32e466381ab21622fa402f801301be01c43a4864b016e332406388e5015232f2038c02b198e003465c8013018e030c0048095012e002c6608ccd00e232f40ee916d199203ac05b864b206e03fc4728cbe81ff0b5410c40eb8026031c8588be90462088c65f40b7802642c45f480f91c4101c6015800d1972331c8588be9046601c465f82d5102101c682f802b998e00ac0388cbe8153004c06480b680e301c40498cbb012e333404a8cc1002603245bc8f43198a152c2fa82dd0b9a12ec1c14071801a32e40d5801301be031c8588be900be1d24380864b20c202f403080711986332407c8233197a36c47848ccb0a7602a205ece21002501c60068cb9035642c45f4805f0026037c3a4864b0192030c060800916f201846618cc505ba0b9c0388cbd016f2f0c8a88cca80e3076c610406181f6004a020cf8b199500ae169800d1972331c0d5801301be03248588be91c4203ec66182310056332480e8ccb07a201c4000800b07621192015c03d01f20f5c333864b001640dc10c401380c2332c0208013084a2f84669401380c2332c8588be9002600ac65f82310082003465c81ab198e16240368d75198209f490580b70c96194c81b86c920ca0acc343853b048632f480a84e6816f03ac6678061199642c45f48013005632fc11880f9243901060758ccf017a01846658013005632fc13e90b117d208c49058041199200f41eb8667049e025c05b404180c2332c1ba806119963eac05e8061199642c45f48013005632fc118920b083e333404b83c30a7601043b98cc681f300f41eb8bb081d7169c0308ccb01fe33540308ccb0832162403680eb01f235d4660802b197e02f4009827d2162)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5c09082090abe0174441801700460344090806d040646ac06185592076136c82d87ab0002035401284d507d20174182881703da01ac40a88510fca21e410a819307e23592036c06d01a204840108017093618242e181cb025a1f42036c05d00da1ef240bc1210042005c0118203041215648d584db025a432c090855f01a211fc7fb8899102e1214836483589b61272033c0d100d2019c1b3807a824346f444390cb00ba0344090887b1eee1ddc36684db0596408c0fb883510fe20b618e913c8243319c248805d01a221ec8aa87770e4a04840e587e48ab3005c0118559040520ae0358067105620b4601822d180d20b611782331ab51566068831d002e008c2ac8614905701ac0338d4b180208c46a748119ab6301c1178d4e900b10dc3b34797885a4142036cc6700ba21ec036806900ce008400b813300f6048c2828796844312147e040d1844242f4068480189aa18523fcc4d71c591fae6f38d788d67307c1168c1c81a3034411087eb0621034e1178dc881a3034406181cf22de034c16190cb00d2019c00b80230d661fe44168241019634240ab820c8ff313741108d2d06211fae06880c32356073a3f4c49f07d11f5619391fd1edd1f1e190826e8e8f1d1c6fd47878a2a02f2322c4830c8a13443c347b58af2495a3d2c47718fd1e5e69c8d7f08ee361a1abc6cb0dae0d6a110c797110e017443490cb0f6a21441108f730f021bdc758835703da0a943d247b580d201ac17c832500ba409443d47b388c646b23cbc06b00ba20540368017004615842b18883041221fc3d281f70b521e5a3d3c5ed0c111e96035806723a11e8e639901b18f11e5e72e8e3d0a8639923c8c4db0a211e2e08e846e8f0f120c7e04785846631923c1c7471bf11dee72686071cad1dce3058c6a824313440908fee8c8f0c9c7f286471c551dc604d8c9e8ed3183c288475d81460002122c24519e912d625a8421070512ee2ed84ba8eb7136c23747478e8e11dc2398f3c8e8f3cfc23a8f4a888f11242238032842f1fe410b8ce307e6382a3a2c62d09f51d0e0db851085cb18bc172851082e320240b885388e67014c104471f8916449a388c4330b5d1c3e33286308e0b15e468341d783ae0a0c11d45258a4a08fc2b846ff9af631ea37dc09d172d1bbe2398142837706ec93546eb8a2a07dc29646c7a1aa17ea362c4d3099e266225bc4cf1c7d0e8e853800082f312dc1d1817908d11aee23884731be91a9e2bc857d14f919c60fb889b225119b619089b70cda26b42678ea111bd19b61908801100a26dc309866d134619c423684350b8e110422186b5138e179435d89c30a7232a40ff8f708ce30c8408e831d059a1b3437986d10ea2268c4ca86a70ce20a9412e90c12026272a338c321023a0c7416686d10ea2268c35380a911be26dc2c88fab0ce2271c1d7896d062241e47ec46718d961b7c36887510642268c2ae858d138619c43f446bb8d42145481446b5a42e48ac12e91e68ce30c8418e89950ce2272c8e2869d86564832347c57903ee45c2336c31d06421a3c35a866d2456146c2b2468f932a26dc35d86cb0d3a1a3a35dc9a312da26dc89489c3072a15741e189c7075e237c18890311fb119b6190831d132a26dc4df86b50cda15d42b789cb047215fc2728f948d6b355c354c0c901b2073a34ec3270d3a262a353c51b0a42270c4e386a18a2a1fa234ec3250656272c2f984f10c5d1a3e36f8f7908820c5c0b2919d0f1e272c27085e10c3d1a1e0f2855a8ce30c8418e89950a2619c42cd857122ea262a33ec579151919ee2cd85568ce3166c6a08267238919b62c787b51c01199e1bd901908460fa232fc23103a5196660581571a7518fe1128f43052209c215ccd3f0572047c4d7463d804e04b231dc02f003e04d231bc1b30b110ad60b48125056918d602d8537212114262848997066a25fa312c089024a24da2dbc4cd02d2047c2c5c9690309162691181ce8adb0b34369868302c601e45144551a05a1eca2a5c54b023e49322a5c93d024a237a2a4c327203d151e08f89088a331e1c36f92088a130cac193898c89fb3de476544ef872200ea15ac969056913b64928a9089d705ec26144bb8bba175c55942f18af20bc2172c0fd05c912e62688d6c865f136c19743718b760dc2131c2631fe512ce07091f089530af43754479806e489a232c293206910ee2388f22884f185c3b4440d8bf21032079c0f31739107620490b4882715ec4ac42578af6095a207c4df1bed10362eb865887c70c748ec43bf853646121dec37506fe11b21ddc56f0aea109c5b243b9840a08240ee9232876f03bc5ce42f781de3682177c0571fe9050e0d2814282cf00bc0a682ef05ee059a1d9c32123fd0ec602a83770739038e071907c875306ec6ba43a7835e186487e404180822e0c1e983cf0796326a020c041074e0f641ea8ca2874f3d341ed8c96808301047a743a1a22a3c721c0c4db093614421b8c5c10b92041a1b7c29d04510d6e1938d5e869f179c7f2434d90c23be4861432f893611a2187c49b0296042408a87d085fb13340b484a885e3133c71a42e780f23052172c41d000d0b6628a85791f461fa216ac4d10242239c7f742bb8ba61ffa020c0411eb9018618e8060856f049477b42b5824a13440c242b1815a0e1c71587770c7a1dd214fc0dd09f2168493a404b8096) (ReplayFast.packedGroup 6 0x174c26d8fad12e6295403a847f10ea23ea068c3570676190c005847b09b6174c1ab8fad0c220bf4068816904da10f40fc821b06b6420a136c16903f209b41f78ce481a3163c4cd80d1087a09b410d85131252268217ed1e313022a540fc843d05fa20a454c4611a3c625cc5298a39087a0bf452c85150c223b5423f8ff886770cec44240bb81761592321c47b133e2c0c2ed892d117621d223dc1cb06af0d5c23d89308c23176c28a878a856314542ec82b08b1715f452b447b86ae24b42bc923f11d10d6e42d8b0486af0d5c269835700160d6c08f84a10b150d6e1ad835708f61844561447b8af211ea308c11f0e3d150639c84ac88f71d6480f8777064a3ddc71586dd16090d6e1ab817f117623e21abc35706b6268c49e899e86b71504169835b0016174c216847b14b6239c583869f1c2911ee005847b08fe222a23dc5410bba002c2e9842d1ee61ddc3ba86e10e5e0b4c00585d30b1e019c4c585c10ae208e47b7831b1586460c23d8ac48a830d6c00585d3085a15042f9898a8a8328e449281f921a90d6e44088bb0c162b1c58a8b031eee190c3ba84f10dae18441ad8a9686af150416983571346267c4cd91e30f110d5e00585d312b20d5c2bc887c86af174c21688a309162b2c52d83571c29228e45f8a52911701d42e9842d09b6163c30a898b0b8617043e990130ade3ed41d991e890fb10b416988a323ca2c1a2a0c5411346267c4cd85db0f13122c703454192b215e42a08a9b152a122c4b4454192b2002c2e9842d0be61e24317862d09ee16642a0478986820d0c2a0c54108fe21f43c4888a90fb1844351887c8a831504451c8a31862296a4c5c58f00ce25fe647862b0293052401249598016174c21688bb14ae15f44ac4969a3ca2a6a4accb1518622c0a49ed26112c112860b2816909422c3a494c67b0be20baa492ca9b121a3ddc54a42e585ca18aa03ac4411c6e01d48ce48f9962a267c581892d0bb621d2250c441233911ee21e84a108f5239e56583271535239647288e707da0fac68a48e79e260fcc68c4021804245ac1f583f317f1239668d8f2507e23c52467cddf1b7e08cc61240158676005442841a189ee18ba0bec17d0341232e45c8a069137226c84148bb962a24b42458b028c872c54581864316151e2e10f8b250daa0e1c3c582cc917307e44e848a7864e22967a38d5e83cb498c0f246878b8e172c343489b83f2296a44cc25113a1223e0e68596910f049475b48858dba1592441c9a30906266a43fc1cd01b921f626e805c90f7176c85546fb911e1baa00bc0170df51dc600b8770888f005c22342e5802e0b92177c01705dd0eee00b83ba8753005c1d441bd802e06f2041c017010500d600b80348007005c0014879802e3082434c01722d9001e00b800690cb005c91a4851802e273a415c0171699205e00b904c8b2f005c2cb4815802e290a407c0171c951a4600b8690858b005c162440f802e103a3efc0170fbd1f9600b8ec28f7b005c6ba47af802e30a23d5c0171b491e8600b8bce8edb005c67646a3802e1a8a06ec01701b900ce00b80328ec7005c7b845959b1e365c23b8d3c80bb005c8b3400b80ba002c2c784f11d1515064518a5280bb16540058f9f00ba15023afcfa10ab5150600b8f9f09e213548a38d110a81017600b80db0192036402e4611802e17cc34845958016019e2c784f100ce03548a385c30be6404c45c919c8ab3047c886454189e2127428844a783ee145476a905887df144c11c901285fb446417e43838a4221f2175cfa110f90afe00b8a5d0d4636aa0a4c29903d60e0c903400b8016052457b8af9099615e42c78e8b004a08e42f58c8f064a3cd20a4c00b029217ac2c780bb191e3a2c192802504720afc1c9857922ae14c40fb8a08857f3ca43a541498176133c5898b0b0b1e3a2c01282390292179458141498b1e3a2c27085eb191e0c9421c83ef062a144c373856f0e7e4562012c149004a404a05dc01710ba1b740e185950be21484915921724723e441c183e91aea366c43e82eb003e0afc05d861121ee16ba1f7c75f06721b8c1f08315053f08e40a4400b853e002a133c521245648e47c8826707d10a7e2c781770aca17c4290885d24561b746738f91067a099e0188efc8017099c5858af7161e15e4267876d0e4e002c580426787de15e4265829f15fa183437490a915f61b741339216853f163c1f7839907260a7c2f8852124561b747c883830ec60baa14fc3ef072615e4265876d0f421d3c8ab829e87df2be45638b150872132c2c7855907de2c4c42e922b0dba13841f08325094e22ec63043ef899617641f785408ab349e458a43ef8b1e10e426590050eee1b84392873b0c660fbc25384e10c5617042f9901322ea2a5a2a0c7590eee49e42fd43838b860e0c25a90ee853f2c642418b04843304940b88000840702c43d780530de904ce57e83931629048600b8447232e00ca06ac4d509e2171c2e084bd0ace019a068c1f9133d030e270914680db146c80940698bd6135c24d806880d7005c2a04069802e13c46b882e500cf13c4315405d87ca0a7a012c52319cd008e687814a804308645fa4017a19604842e780d1002e136c8b0806c802f017400b887b090a21e200bc01701a20484036802102660094182802300d2019c0e587ab1a8620ac407402580da181c09040238046)) (q (ReplayFast.packedGroup 6 0x20324bbd07703af41a40eb42d59402258450188e905aa282a4b9c5c70a72116c24e467b92da028c4ee46278d0a317c1168c7481a3148406845a592ea25dc61c89728b37189c31482be83c714842f8859b03c619ec7c8855a867b0cf42d24c6d8bba3ea23dac3930f6917a62f48ab10bca2aea2f4c5e70bd22d2258bcb17099a13445084c6b9cf2147c120433f867e05d261ec59b238a2174898823d1879319e7f187ba98c7049c29c4c619e62115a629c2a10e19300626989c6826730040994c51957a2d7a2d0c4230c550dee2d0837706f530f627b8344986f15c42b9852307d130c61d18d4c824f0de40934c2f89a60b62614c0350ae119162bc86448e1b371c38684be8ccb339c1f4863101b21992035c85300d530962d88e0483c7166c2f8885d03c618b24bfc58f12fd305e2bc860c97f73f2c43e46458afa29fa035c06b10b5085e3cf8eca8043079c0108153042d14262848a8901fe1914385498d932a2fec4c64bc188c62f02115c79d228215ba106c0db0455032e1068153019507ae3ce81eb15c300c45704c05924e0e4c4964bc18c762f025facc17180a2fd2610c4891e3d05ee28b817a982f3ccc64583d31e6d302e0a6807a980f140c3c74c0587b20f2c6464ae18a462fe207fcae1066a03fa5fec57917f9162e2bc858a98030e3c1c68b3097fb15f45314a89a4ce0cac54448478afa211a4dbc9b71e192fee196898a83d7139c6d9879d01b607aa5fcd1bf0add2fd664983cd1e790f9e1f384ea8dff1bfc6f44bd1879a39d25d9cbd117652fa6231812e83cf065c0f38d9097cb30041168c02873f00bc1cf4be389be0e621c1c58d07052f365c78bcc97c33e847428dee9797474c10e90188c37186c5874b95979631623c5c78b17292f7e74d81571b952de65ef8b7897b3317c1e58c5c97a32f4463183d91d512f461ed83d518b92f3e00f83c2979b3c7c8c08c8497973a541e88e98978f15c42b9809f00d51e163c290b718aa08c472b47859d1e1e147214bc398aa39f41e88e76978301641cf47eb978208c43f54bc19ad2054c6ea4bb3976631925dbce5d07a239825d9ceab07ae3ae25d5cbab18c60f3c62f4bab87a60f6c7564b9b98ca3aac1e68eae9733313c62983c918992e5e23f83d907a60e241198e6e972b23d42448a209723288451b84e514512e265a28b5109ca2d7a1d0c3a1171245146414b8f971e320c1e78c7e971f0f4c64a4b8d8ce63a147454b7996f23c5a0afc07902bd2e2e4f2813f141d2e2687a83c918f92e1e06d90809707439c7964b79990a0f3478f4b658d5a08da5a6cb4709162552592c493090e250a58bc9670992258a586c5d90bb62b720e0c407038129a62da845685c70b8c5344b0b887a3b52494c9290b992c0626991088fe317e43f84af78d9a44a257ac859233216ba566c1ed1f052b161188ed695570e4422a4a9d83b21e8254dc00b15fd2a661bf84668c8f1764323414183b60502494c5c5125111860058b168337066c23081308057178401540eb81d615c20e0c0e903812a462ee887483fb0a940fe415182b205420a0c01d02810a2e1458bfc84ab15ec12a4a8b89262a2a547c38d187218cc59d46878b861a1a494c5cb12524672545c4871235038e04880e2950f134c4e24a6b829a429422287d0924b134c492485f89a6217a52ac4d30996259a4cbc4cf132d217e267885e948713347f44a398bb6177455649cf89a6236a4e5c95512260cb448f49b79bd2055c63d4915922a2a3a4d5c4cf09962ca24cec4cf133906f60de8a5d105525662ec895889232ccc2488954933b134c4d4499789a626aa4cac4d3099e26ba4c6c4cf1c650e9e20a83a69317133c26989829107133c441496b89a6261a4b4c4d312d525662ed85dd155d0d0e1a1826e927b03bc139487d90fa38da494c4f1037618ba492c4cb137523e6092800091cf472c30e44eb89aa13aa45dc1f11d6111ee2ee847a915b124c246893891470c44713489b864244f22d0d01906f616841f44599868216646a0488b89ba3f22441c4d312c5220619182ba80e33d0c03843ab818e40ea1a1c3ab04e506862f98343034101ce039811883d707ac2b9487d8882135c275810b0985217e26589a690b7174c22085cc90530d0406e478b890e124c476478984de1ccc139475f816a40ca39cd23108d11c7e2498b088387070c06e42598afa096236cc4d119651a7e26884c91375190e16588ad2181002613f800888a710dc092883908a5184626984cb1339167e26484391fda0b322cec6cd1c11155e2ee857909a642aa250c579203d11ee2488c3687df04fc19a83ef1abd0d6e19a8f790dbe0d6c7f843ef8db23e74370835b89c23e1a19dc23904450bf6441899882db16742cf80dc829305240b68a8682930c9c1958a9c81a31d7c2ab407589b6126c7cc83631a5901a618e82ba80170bf400580750bd6174c03480d10b1e052464742fd801601d403480c281a33a2c2d38380818717ac2c78c8f1d16070c2c78f9f191e009414c82be80eb01d458a835700160cec5838a9b08f6268c25080d101862c3c136c4f1228d030e36e8b190a2a17a421e80c310bd03462e984db1f5a0c9444d40758c8615e4321835708f6034419d800b00ea174c26d8fad05d607e410d826d16190bae2c785f10a420bac915426d888213c48ce914702ca0c948414075a3c6) (ReplayFast.packedGroup 6 0xd961c9838f153508461b280ff05c6136c2e98615063e08421b2c0ff07be0b8c5318a3f08f6240a17ec9df248628c216ac9d921461ddc36682d5049e238c409895a85c715e491f42d5a1461ddc3668c77139e204c22f429b93be3854518426b8f8207e413a416b8136027c26041478af22dea08bc1f703f2276a07fc55d006b03fc08b80350dea146c2f985d10b3201b42c7856f0c5612c425a889b1e4d017626e86910d46017208bc16b006903ae1d78d26806b03fc01a85f301d6174492f86f50a360e5c1ca82c50b9a216c3b1837b047e25fa01ac035022e049e093848b090e24ca093c71f1291045e8518f7b028d00d6075840d0bf61dd47bc8117006a17e415d8311028e0a6c37a83971f36049c135429b91ee21d44b7414781d6045c37a826b0dea0e5c7cd85f9006a0c4415d84db01fe146c92f8395047208f411f8f4304ba049c3b180330b220a6c0a387d70b5e15fc8458d9f13ed051e38682f90372051c44f84c30ad61c4214dcd9f13e909ae1db82e2824f3d0c12e8c70822f00d444080ea817f146c2ba80bf203103ae07f80eb006a1bd42cc80670cc903ae01a85f90dea2f84188849d077e40c478f896b190a03ac16a811707a21f5c7954117881a17ec3bb87250e261b8437a8fbf070e0a6c28f851b00e22f8492f8035024e013c02a82e30472097413584cf022d09ae20685fb0eee1b3417e83651b3e0b2c59b8a1904d62bfa1b2cd9f164d0bf656b8acf13e62b4c56090d704d70ebc313411788a211647e08435022e09ac27542e3a03216a4138426b87c208e412e856b23620c6c2d789b9030210ac1fd41179cd22642075c0350ba21bd428d83870c2a200426387d701d6188411c86650c021ddc3c087250dee0b8c13582fd1b3e045a17ed127023e0d5449f426b8bf209ac2eb891910ea263a171c4590c66048c31288d8856f036c807429b806a1bd44648323056d05f63428627189d04ae26f801b025605f201ac6f5006a0a6c17186f5006b174426d851b24be00d43eb86211b8616440e3887e806b136c30a8365038e1f840e680350b5d0b8e2e8888b05c6153437a42e38ba2222c37a83870bf20b8c441860118661ddc3928ca085c71bd42ae8c9c856f174428d8801192a47a45fc422b93c2367c4f7416b8bf207ba07fc0ff0bf246d418f83210dea2e3c0f740ff84560adc171898b0a3e03fc37a854d147615f463b816b15510b8e171822b05350b8e2ae822b056e2a942fd87770d9a03fc37a854d05fa0b8c269897511050b8e1c3851b0e261b3463b82e30b1e01b42b783e107f210ac3108c6a85fb157411582b7154a17ec3bb86cd01fe1bd42a682cd13a622ec13a42b7856e120c24682fd15290ade11582fd1316157428f822701fe17e415b82bd07c60ed473484bb12b90ade11582fd1316157415b87f5024a0e344c042b7856e1ddc2fd85d90076262215bc6cd0e4a0adc4ae902312e115361db83e282d701b40b582bd23fd0bf62ae822b0a3e089c07f82fd0bba17ec3bb86cd1c121c942e8854d1176169415e8fad07c644bc28587848a9b259461c896085fb17e424682fd0a13177470744bb861a31c2115c4db01fe20b411580ff0ba2105626d8dc287cf398c64282331dc10c060e3888e845703fc2fc855d0dea136c92f822b05921f843eb42c98b5e1d0c136c1cd006908ae37a816b0ba2146c92f89730bee143c31081c71e4e0734614416b8a36164492f858f1e8a1c443eb885104d9045e47090dd135d03fe07f829b01fe11fc4ff86f519320d1c121851b0ba2149c2fc8c7906122f2c08b8e3710fa3e842ae85f710b646a4164823f0a4a0c042d3816a822f2f2c2fc830913fe03fc37a8c9918f20d1c121851b0a4e15743eb822b206205aa07fc5f913fe1bd41a383870976045c2fd87770e4a10544c68a891f8203fa093cfbf11920e6c22383e6822f27fc25d81270bf21bd428d83090aba08ac2fb885b022e0d1c7868f1f061703fc0a483af1229045e15d85f90bf61dd47bc8bcb06121bd41ca851b193232a409389ff24be40c41858525203200cc12e8117180e16ba185c57f0b5231c44734301a25e09a4138412793fe1bd42fc8347070e146c2e884bb060223247df82c918c6049c2a683091bde142442f8f890d5e344c78583f719010c0637a83950cce326437a89ff097617e418585fb0eea3de43eb82bb179640c412e8c710b5e15fc473428385060c024ffc06719321bd41bd823d0ccb163c33283771bdd19962c786651bdd239e47389fe92eb408c4ba4c998ba2328c64c4c9f83e23e0a64cc8810dea327c28f851b193247a48df4ca18c163282651c323100132864e98fc1056e25924e9c57d13a5327e2d48c98971f163c0338c9882d731ec7488f0b1cb22e3c0b541278bee049a64ec51b206223240388c95093a1e125b5cb6b13e5326e269895e993337bc3eb85af23ee355a5d3cf4318e125ae6428e63045e08cc74d8ee10b5249723ebc5a70fad105624e83bf2401084685187750bae105485582110afa28fa108c33504211056492899d06b625aa108d0a30eea1b5c3bb86e1069245cc20a85d7247648bc16b82110afa2e9a4ecc57913b1325e26a84be992b47fc8f749d98afa2762384c7091cb127fe4ff80b913dd322e80c8def0482036c6ab4c7981fe121c0a44c638a36318a63ac5a70081277604c87851a12))) (q (q (ReplayFast.packedGroup 6 0x174406483e924c617dc274403d9e0a3a447838c7b1dae00f413e83cd046241ea161c0d90b610a2e3ec856303de15743ce80ff0dea355c7c480c9084602345ce82c307c60c2438586b51e1e3a447838c7b1a261c2407283d105150b0e37a87d90ac607bc6ab80c9173a023405f80db1f1203fc2ae879d0ba215a428f830d10ca136c1614865861a282c33d8724858731c46e182c290bf0c1c2f78310901f27f41958a368fb301b43ec8e7b1e8a141c8a347d98a36451c210853909e2355a35ace6119063a6478e8f2f045e46ba34ec31d068511b6032809708161c02207cf0124ca07c452543b39cd633dc1f98e6685373b94531422b86360e72095c1f71171034606882fb072903460688199057503462c6921723a6034417e85272456103c26f846d23b63ed41d88377101e08ac6ab80db242e04ac35a8240845748ac2c685d30a42485c8e980d109be11b48ed8fb50fb217542fd87770d9a1dd42f8880f009e21a42fc830923a608e42e982bb085a0ecc638822b06b60a6a068c5c301a1103e290858d2456485c293847f23a6137c7e58f910ab6170c39c84671f6a103a2b4c5691915088e34e82228df71bec894485b83f23aca0f2c1e51f551fd67da8d2a8d0b031c06283448823158c00540118cea1bf423b841100220dca069c0d30d0a1fd4116862708ea307a3facc4f08ea3072342c685046608c46dc474782b2369c0ab8d3481a71fd423a8dbd01a6308a35dc6bb0e8d21468e591cc909b14148af8c96905b35bc63781531bb91dbe5cb87f5079631ca2d5c5ab10c9192635483c48a9b1534324876f144a139450e46599b1a19640ac8155184d20a60ec8fd110521e145288a53090a23ea414c1d91fa21e1475d9192904b474c42c8270873f006c1cf47f98082181408347f58c4e39423c5c36f23323f823b3c215027e34d23aec3c507860324910473b8bde1822398c3bd07851c9668b8bf307a2346a38fc6731d0a18aa389c3c31e3d1b665c18c868d5f12741df81cb0262152c6c241bf8b8606fa348ce9508223a7233ecd831afa0f246bf42739b6e431413940eb941628cc510867b0f1603aa12cc9a304b2296a333d225078a3a1475e4259855a0962332c5c719521d8a322c0a91bd50d0e49e83428c67133c57e4141a36e050411246258bde22aa308c9070262152c057875d11bd16c673c8c288ad315a42b58fd68b4b107c1dd45a383b601c2225c225089604622d0ca67024a25ea2abc7310b6a1dba2a6c5df0bc2287a039c5ef0b9e01cc17c43a380020e8c1288d6a89f30e4c47544ad83f207dc47143bd81520ef2213c4270c3d117e24d8ff6837f171c2e581be88a7133c3da440d873a11aa1fcc481086e17943b3423f9cde39c41e88b9882e717cc4bf4121847e13640b9812086cb020c2d0435789f2168c42642eb85d62f7218dc03119d10bf60e580b8857f0814108429f83f21b1a136c1c704d9078e2ee9053001903562bc800d03da0fe205cc00d03da415a006c00d03c603fc05c899d124a0c6c54385f301a902e607f81e301720a7c43d8fe9023e250a14fc87b1365003600680ff03c6134c05c8a392155003607f821103c60a7c4c389b3057e24940068067150d003607f81e3065a00344e742bf83c603fc4c38549017302e418d857d03c6084407f82fd11020afc5a385db08bd0bf630581e301fe0d9415f82fc8637175c2fe838b053f078c10880ff13262b6c2ed8b77023e247a05cc35701fe08440f18a39081a182c2fe87770dc21cec1ee80b9155a2ae40338ab5087a05a4256831b07c20a7a206c0ff03c602e44c3436583c603fc2298bfd0db229b21abc21101fe078c4c98adb0cfa103448f4349834217cc2cb862b1a8213d4414433b8726115a15fc5f30342163c7cf82be83c715e40f1923f06760d2426984cb110617cc4b380d58ba6110406a892886930cec2bc821101fe17e42a0838f06ad0cee2bc854d116a0d9426984cb0aae0ac42d2833b138226f46cf832b04720d242bf91c4867715e426980ff17f611fc30087770eea1d347bc8529248e367c195833a8b4b134c1c3838f0c2221243fc847f023a3e044cd455787ba26521b2c579247e31dc1b2454d85c6084464d85790a8242ac1c785db15850afe2cc82bf0c55078e171854d03c6134c4ae8327119a259409f8c6c83c715e463b85411fd20e1c1c99109023a08444f789e50ff2078c85489ec8a9b08444f082110aae257a2a0d0ab0b621dba275c38f22e112ee26784d311a9124649c838d1259122e1c78c0488bf27144aa8b4d10e9114e2be8978881b122c54842a388d21ce48fc846682f70a8c0bd42678b1a099a1efc4cd0a810e9e14683a682d71344229412182d60482180c17f0c4902b61c780ac85d70f345eb421184220bac2fc80ff104a0c0441282bd195e1c44218885111090bae10880ff0bf20bac2b24365a33e42aa108c1cb081a084403483df01fe26542bc836503ee491c50c8cb314450d961b2917087bf103407f8211063a0aec1ef440d8396103410880690af248fc4418c76881b084407f80690f8242fa1fccc2521550f7e59984cf166625542488ef285fb271459984911cd1084610882fd072b17d41bdd22b1f420e0a17ec0ff05ab17e42b24211842203fc17e81cb05a90846108837b039603fc322924312fa2c04520437b842203fc55c8c9f14fd) (ReplayFast.packedGroup 6 0x2d840c28aef1466408c365858f00da1b7c11c83151ede0c946a08aba83eb0614577832b03ea092416591a321061b2c36a82c102ca3de411042498c2e09240f0916903de2d6a0fac18515de0cac1a986f70f3e0614577832b06a6190c37986e1062a0c5c11c816503ea18341268a810af22d6c8d0824883eb0614577832b099e132c59a81f516a90886110917d0c1a2d542678b3503eb07d42134249830a2bbc195833a8443092454081e1844207840c28aef0656163c5b0422183c20c940c28aef064e0cac55d8d4116c107861a183b309ba10b444d8b5b016a2cd44ab924b059a1b2c36986df0e560c5411c87c703da1ec42678579044207821d9c34307662cd21a1c5d3085a0d0a1d9c9c7024a13442268e090da61cac5a492291a3d0d0e0c28aef0677271c2ac89568543036427a870e83f70b3c71886d30a5e1cac53441e1899e1b4436987510e5614bc2da833b0efa11420c2c185166a255c5a484cf1d4106160c285d309be3f240c2c185150215f460081e1030a07ec54041859802271c4ab811f059a1b4c34a818502d22d540a28b351d422d220fdd0231465062e0918773108504ae7958d1d23aa25841fb918a8143144426e80a1001a1e340c5812b03f60d0c00082a11b2a0fcc6d443438a2213743c88130856b0c446c242a1814217e43c883be83f7144426e80a1001a1e440cb418b8a221374050800d0f22065c28884dd0142003484a818a82571e4428884dd0381028628884dd0f2204ac84a81fb014207064438999023e249a050c12b01421e4428884dd0c2607020fdc197031507062b185a9073220ec10283431012098c2b581e6832f14dc1cc418b80c631d2050c7910142149c099812b03da144426e84c70a9615e441c818b107e0cea0c5cafd1c621a842c68b3481431e4409581ed0a22135426e84c70382152c0fd8387025607b428884d509ba131c3c88197135a2bf416886d30d2a062c050909518ea1bb47c8863b03cd065e3c8851103f604ac0f684dd098e0a844d1813105a21b4c34a818b01420fcc0cb8d8321be09f2150c38d03f704ac28884d509ba131c3c882a1165a26fc09281fb0e5a3182150c7910256144426e854b09ba131c0fd872d0e321dfc4d641fb83da1ff20e0c13313862d445988439024a3482095c51109aa13742638791025e04ac09981c113862d445988439024a293422b41c18f22144426e812f025604cc1cc84d5038207ec0fb83111cb507ee50b896d145204942cf41c18a2213743c881cd0262152c0458d531b2e364c6ca8c0d03ee07ec0e0412b856a15a42d487690a22018c15a90b10ac21354263879102560c94150844b0766034c8468c708767002c0e98a07141a28242bc85150a9904ae2d487690a22018c15a90b10ac21e441cc84d509ba131c30983b3025604c42c9844b01a6074c4b08a01024a1652225caf50bde112a069c0d30f0904ae0d9814b005a46ec0d9800b029e3fdc0ec86a90f4209dc2c5882903a62dac4b08a07024a04ac8bc43b38b52144403182b5216215843c8839909ba131c309851d0366052c01691bb029e3fdc0ec86a90f4209dc1d9858b1052232a28ec6bb0f050ad6031879107321c2a097c5630f22147c2ae91bb0a22135426e86130b520ad428e83b7025e450481882770b42285c4b6867b11f116861ff87850c4e07c45d583cf0b4208b46bb451d8f22144426e84d5056a14e428e86ed0e1742c402042b593462bf415a8b0e88371fa40b741c38836070a1d1c0cb074630c21b5c01d06d51c2604a8efe8d6b1e14075469d9ff628bc0f88a7c8c8f484c7b445e39da60b3219cc43d09ca0ce216bc5e305ae1e6c7f845698ad2191c561869d02ee2a5234ec6b5160e191c5618acd042117de0f68210869f0cd41a7456996121ad458385f7160615a486b81ed0069191e34e8b090b1e191a37ac1ed1c91191e2fb8b03203208e434e8b090ad22c142b18b07140638ac3238777152a1b849228d408d6b17dc2b18b028d3b15a4895832b0d3a3d7c30e469d8bee2c0c2bf90190472158c6cf8b068bef17dc0fb8a028bef15a4582851505961b443a885790a5515a62ae856114062c1c581800b185a2c2229ac32b16390ffe5e1924107b60f3c62743fb988e39441e98e5685872fac5f8822d17d909f613e856301fe0f843ec8b1d1416157458c81ef13460ffc52d86f5070e0ddc16183fb01420f8c565832b0ab224c2161c9a30e2a1c6c16086f71c120d5457e8acb028a057416143fb9346134c2ef83e107f610ac1618acb065614d47048afd0ad216c67af861e8ad3138484f816502d21e3c58745358d9a1bcc1aa42c3857a0b0a1ffc4d3204615f405186d10e2e0ffc1c386f484b30964565427d83da1f642b1855d0a6a0b2c36a878104fa07b416586cd0de62c741aa8aca8a6b07b43ec855d0436158c3ec81ef134607b42e882cb0da61a542698931023e062c3bf80a3161e296c18e88008437435c10d8b1a84fb17f4851827c85871a742b58cae85172b2c5878b1d134605a4859427d8bb22c6a0a4c311074101861c283e9007a0574030842301b63bbc2d740618192146c04f80d91852036c120802d218d00f604f828b0a6a00f480a83e901b60324161403d8ac60c34121828b0a6e1f642ae879d00c209f482a84e9007a05241d0850f16f113a62d4825b203109f62b187d90aba)) (q (ReplayFast.packedGroup 6 0x245ce8bff02223402009cba50026340400480510f2d004e83c80131d2605fc0c681c50396384c213800f034a07a4283850f1d3a3a6c37786770d12486424f84a51f123a5a0f4cc5901c2017c0488e9904160294202840303d23a52105ce9918b2003c32583ed09663a5c7d08b94814b069400786750e9240e413c833105a60d14748401380263a6c1f980a48027109c00984751d2a0fc40f4cfa11d2d004e0bf800f04161c0c0f48e9507e23a5c7c8849f0426384c0d2801284273e445d281951001082e0078fa70286063470941e9a24610ec74c81af8a0e3a720cec00907e63bb46804153879e054c2b44181880e0f020a9c47108ea3a748718dca826f3a4c086c3f30f263402077c9a5092d038e7c98c5881630f4c23a911d0965003e06f8c59035e003c052c50f1d31009e098812d021e119a007c00f004e44bc62c4027804e029400780090a163a6c7768342804f002405280270162073a013c00f225e009c74a81b31b9606dc74e847708562e542b440b1814a003c0e383b518b2038c84d80b11aba006c0a9814b1b95038e5d28009014a071c1b040ab98b2024c5d290451b863a44744831304fe3a0c7d88c710a6e098a052c00f033a067c046cba50c29009e007912f18b20c5c0078ba50f2635740a98dcb036607a2007c33b1d26009c06c901d001e02346e58027036e3a742158e95172a11dc2b4408d86763a4c01fc0090119009e007833b1d2600240138bdf011a3162013c33b1d26003c6e58009174a40c462c81531aba084c19d8e93001e372c8188c5902a635742318059039604da007c00f1a02039400481b321b6053c0a581b91aba00b40138e13007e04340c0820b1d2a01940778c5902b23a6c2828e9d07da06a474b80e304820bd474880ab051e0292120d1a70c561192077c1b30296006c077420b9a02081e7d0826e81c70a542118eb4801f0cec7498009011a31640d7800906763a4c046842b174a003c6e581b301c62e540f4c37502260f0c0a781bb837e154a071c0e302fe3404004833b1d26023462c80371d1206ec71e8c71227243245d841bb86763a4c1d98e9706ee442a007c0e300120cec749808d18b2054c6ae818d0332384c0d284631a0210ac0078b9503760e62007cc5900be3a24048800f0c6a3a7c71e8c7123ad06ee7448d010a6e38f463882771131038e004833b1d26023462c80e31d362f7c0ac8d5d021248b2071c00906763a4c0468c59174a038c6388537178235740a98dcb0366073c2858fad0409038e00485051d3a101c19d8e93011a316402f8e891a02024421581bb172a003c74f828103d2107407182431c7a14dc10541e9835209320ddc03717621954390871c835f3a6c5ef815921b635720d3d0d91b95058e3408162821b10242038e9f102a3a72077c0091f2503b68978d0081bf002404540c187d63a62055c3131d05029604882410ad6090c74f80a5051a418a004c0c5018e03243d08d01001203f474c83f307da3a4c6ab8e96801303f474c849f0012037c70980ef1a0206046ae80ab00b2112a055c1a7093e002406f8e1301de34040c08d5d021a03043c780aa81bf00240bf81a7018a49aa004c0fd1d32030474e8407034e03b406f80ef1a02024407a80fb18b23a2402f8037035e044c6e581e92432384c10381bb014a3a44004865683d300dc02f80910d161a34844865d0cd211e415380a4837703ec74480f518b2069c07681bb040e06343b581531ab9044e08990d8835f030474e81a7035206b40d78e131b963a4417688c082230fb41bb8e968183069c2e485c5018a2e9407a8c590182008c2828bde818309ec74980c10192031c3f28e89018a1e8468080f518b2069c2e285cb01da03f474c8ba50966192c84b83ed1d2e0ddc0888e13040e1dac0c08d5d021a016401982ef03d238f44638e8284f7032406380c50f4210e2103c1a70b8a172c0638ba50486091c7938e82834f0d4c06080c9040e031c3f28e8901ea3164048805f09c203b407e8e9901be0fb41fa83f707e63a5c74983770222384c2288e9f08120a0413d84b30c961be43a485870b0a069c8a9427b81ea316413d8e9b17be056422b8d5c88a3081c07e8e9907da3a5c1f98e9306ee0444709920f096a12c45d2856b0ace3a0c2e6862308a1115e06283ac88a32e941898e91208a314a225c3f31d2510e668080fd07e63a6213dc505040f03245d282071d2a018c1e286870aa5081e06280c7019203f474c8e9d0f42340407a8c59006e03ec74480ed08723a5c1f9827b1d263a7c1bb8281040e41ec8858c70840f3a641f98e931d12090c12882471c7a3a0c02d8206887303f474c80c5018e03243d083b284f703ec744809100ca03f474c840701be03141f9856b1d263a0c13d843920ce43948688d330352372c5f38e1288730ddc463910b1c79109e86d8dca849b06b412643b387da34021a9c0ef1a010d0e0ac8d5c84df0fb474b40ed84de0324076901d1d2503b607e8e9907ae3164076833b87e6340218bcfa11d260fac74b426f81fa03d45ca42558a2e384a126ce130372372a124c7770dea03fa110c5f7059507d656680fe8243181c77a40a7864209dc13780a7024107864b1811f11d5005e3de80170e8906160f08a3303ea2d841108b5b22d20b2c36886c10ea22a042bd818515de095411c90130a2614aa110ca8103ea) (q (ReplayFast.packedGroup 6 0xfa429c8261070900f68ee88de8007000c15e85a9007a480c80c403da3f60af41c2851b0ba200f420a8e7e800747ec28d9205000616a480c803d0a720ddc1cd82bb04ba3f4201ec5a9203213a48694003803a47ec28d92050ba200f42d48c95203209740018801054202ca01ec51b0a7213a464a40038aba158c00d801d23f6146c90285d100060e5c0a085a9192a406412e880101660364139919b007902ce28d83e91aae0e142748538816331c4432402f803600bc5e28e7e81572b1463d40a58bae09242fe408d81a20032043ca850656293a042d21f139a07e44f540839db228c40f88a7e81031a745cf4011895a004203ec2f30231014610a800880931394571404397ea010c72283cd1ec218647b14047991208c4771403f9dd6322201cd0a30eee1b34110401387b20f6c7278f8d1ca9004648181f111e1003e26e800c801300fc74c801100723eac00f800f1d26004c74b8009174a0fc40408d00807f004c74b800f02b500e60078e930022004c74b84190181003e00883751f561bb480b8ba5011a003c08981bb0d71003e00884251d3a037c62c90bb1d3203a474f84010a76017c0098e97012e003c6e581ad007e00e47448281074e1f6c70d8e910c2e0b4c5c3403f81be31640748e9f00263a5c04b8e83050e046c69940399d3e00442128e9d01be3164074853b00be004c74b809700720e9c748403981b20d7c194825d04be21741394011808e00e401f81b3174a053c0df80110fa23a6c0d980131aba003c00481cf029e06e47fb8e1318d2152c3f881692311011e01f80131d2e003c86c81b9003604542828e131d3a13142878f9b094a2e544954039807e004c74b80111aba003c0bf804718b200e4024808d0372384c282850f1d3a3a645ca81a9094a03a432640499d3600fc0d98011174a053c0df873b22c60efa023c2e9007f00446ae8dcb0206004c74b8e950816003c01f8e99008e3a4c1f88d0100921c8c02881ae8093012404340479b9600fc74c8e9500fa340402380131d2e003c28780b11d3501f66e5803f1d322e947d280f2807f004c74b800907da0fac6808e9300aa0edc04282f702fe067c709803f01d2011e8188c58807f06940088d5d02063a540098e97007e19dc825868908da05bc13c84a51d3a06dc3d084291d3e0a041438e8904be3a0a01fc1a5085600446ae810300263a5c74a840b00ca025c00783731d3a06dc8188c59172a00e403e80ab014a192a009c0130a1e3a64071800f008e3a4c0418c5924aa4224074805f007e340400980e11b9643640dc81b30036384c04980e5035202ca072c405013e0024380827901ba108c74f870905023a0c7688e8881c3004c046800f008e3a4c0418c5924aa192c33a83730167141474e408d802235740808103034d020e01f80ec80a30dcc23b867f0e0e3432023c0471a0200fe01f850f0025011e02a8009207602141bb82fb0735004e00880e11a02020c0248013008e0424749404780a205fc009837d083e043c70980471d3a06a40088d5d020a3a6c00783c70cde44ec20d405181c234040418049001240ea009c0e11a02020c02480092076011c74e8e9b1d2a11c404180111aba043c7098105001e05fc0098e9300a23a6407285688107011c74e80e11a023a6c1f08ba518b2043408880e71d323a247d08edd1d2a0f4c7d284710022357400780f3001a3a4c22780ef0875011e21080111aba043c709810501c2340474d800f001204d47498047015e414488b817f003e31641e3815107d219bc059849f0cc5011e0088d5d026a3a4c023810f1c26041404980e11a020024121808d0092014c62c8e3d00be020c13c823d1d06075411d86b70c720db4071408d81c23404004903b033e0c84046413581c234040048ba5010a12c41fe8b9c82233164074810c821f06c400480e11a02043c81d801b02e9043e070818f1a01038606f83e101c23a74283803e81c33164070810d9d363a5c0088d5d18b200e4007810d03023a62086cc59021a3a6c0088d5d0072003c74983d900fa192c37e843b01c5043662c810d1c7a003c00485ad0b4e3a246388e9f01ce0a0478d86530d9241041598d0104860212086c01100b614dc0858399188a3ed43b1850f08d1042e26d839882130ddc1328f9081cb0f3c071cfa11d2900fe74c844b007e3a64072800f18b2038c259865507da1c8474b8fa11d2a101421740e39d32081c5ca405186ee013c5fb4037893e3e22009c43b1faa0f1a008c013006e3a4c07180111d2a10647d580111d2a00dc028801306fe1f4c31d40e3833a3a62008c0371d26014474d8013001e0f2c071844d09b6119c08790db1b9611d424a87350dfa19d4008907102863a7412a8e9681c7038c74c83a521b6372c08485070d21042600980511d3600dc74983cb001e11d468687031f4e1cdc0a184991c260034085880881c704dc01bc0e31d3200dc74a80511d36404462c83d300a2038c74c901118b2004c0798d01006e3a5402c8e9b001e12cc32586510cea1cdc086844d026a04240858dcb1c2611d40a1410d80a23a6c0078495084d038e01b8e9500a2054c74d403780b20024071803721763a6201bc10d1a0200dc1ba80511d36003c1f68e97013e107c7c883c10012101c2048e9d1d3e13cc0b684e6821b00240098eec80a3143c74c810d1d26118c0868e930026) (ReplayFast.packedGroup 6 0x1c62082c9590bd1040e04e89dc820313dc2cd40ef8ac6284a070c0e1141a000c00540e18ad2038405385e1039623a44f8832b12120d5408e81230de228047bc88630c3e139450240eb8ac6039a070c8e901c225844f881010a8e2832070c96101c203ac50040e181de029c7fb89e312c223a440986cb0dbe1b443a880030ac2039c50485151daa10d408180e113a2216c1c387d303a503860808a0d01c212a411c922e8207000c2bc80e681c30384080c411014d03860708961014e283408089e3060a23a42a389f08203000c2b48103020a28240f682cb0d96039c28a8ed5086a0c6c500843d020228143e98fb7073904162b080a682072584075c4d111d23a842b440e181c2029c5008625014e28042b48561141203ac07381ed13c6040416585150da21b2c3a88ed50a5a10f41c388491409040650080ef8936029a075c563014d03864b081ed024a0b3c36a80a70ac228242b48437043e03a2053ca0b01c207b407f80e71172282c07081ed01fe039c2bc800b141a003407589f121461dd43c087791ef21bdc80090c122fa138415280a7140903b6195822281c3282c82b80e70596435c3658a0d0dbe0382075ca0b042207b416586d50f02435c7c185fd141a278c2ec923d141103a600180e781d2039c0e58ac681cf039c50380e908c20cac15791ab14ad03a6230899f01d22b1c1958559125903a607380e905961b2c36b899f01d63fdc23f845f15f205ac2b440eb81ce118454b8a07069e158458940e9933e03a423080eb152e0cd40f684a904720c5437182c1102624b2075c1ed060a281c2b081f114ae0af41f184a9225e2e9a073c461162a435c0f6800d08c22c5486b81ed01ce084456340e9a292295a073c461162a175c2fe87810dee1ddc37090d703da0cac6cf90c10c8e08e415287c714ad03965db8c4881c739341998c4881c3163c0368def047249143ec40df8af23fa2065c1ed001902c60fb82ad049e2d92033c38f0d1d012e0258066815f063c54e404b9ae213c402581c71056073455f80dc80970d5c06c80c901b6032c27887ef09aa072c02580af082e108c20f90b906ca144431885c3109a0d741af802d00360a147cd8bc5001a02c2065c4f109aa032c0e580df097a0f9426a84f11ae20c7430a85b9105618ba06fc5c308920cfc31740cb89aa46742de8fac81830bec0a384ad116902fe2678ce10ea61a82030c2ab0c19014e2b181ee809f133c82490dd071a15a2021c38d032500be18888e4800f177c8034003809e001c0308fb70ba2200428d805b0ac602fc0f7804d00ae000c2ae8591078a00bc2d3850f0a0e40646f78c0f04fa0efc02182b9175100be027800700c23edc017851b0ac602fc0f780030aba168c02680530b220f1492f85af04da127418880df077e04aa030c04f000601848fa40bf809e01c6003801f0a36000c2c885d100da163c6f783e90fb2303c400402f8a36000c2c8802f00da3d142c784330a0e1f7c318402f8a36001c027805b009a015c02980610ac6000c2ae8591078a07bc03884330a1e1434237802f01d618441df854b05cd01c628d8007009e158c0f7804d03da0184001855d0b220f1492f85af04da037c12c8a0a809f01840038563003a000c2ae851b0b220f1407f853900e2013c02a8397017e3d140f783bf093a1ad205fc5d10a3614e43eb88010b4e40642198007072e158c00180ff00c2164428387df228e07bc19183630d5d018605f8003000e080428d853900aa09c411e80ff0ac609dc33683e31952007c5ff80c10b4e37bc287881700c1030600382010006146c07f8ca90ac616bc24e812e817f000c00382010a3614e402a80ff0ac609dc336861307c6007c6548bff0ba210b400d817b0a0a01861df88a2800f3e6c003402f94b6268c0518afd005e086201ec4d32421001e01e80070ac6000c2ae851b00c23d140f78203017e09f42ba8f4321a603fc5058a5b1346028c0f882c319de08c467940bf807a158c00180611e8a07bc2d780070a36497c05f802f02e2030424e80a08183141413681c1077e0ad205fc2bb00063d1428d862106b24692030c03d000e146c001859124be10cc2d390191bde434c13e83850532070c73f8061057500f600380030a36164401e84330b4e40646f787df04f900f6001925f0b5e09b405f803d03da000c7a285d1085a158c2ae821b051502fe01e81ff00063d1428d862124be174426a8801088e3eb43e6870d04f900f600185af0afe3d142e8842d0ad2158c2ae80ff030a268c58e803d09aa3eb456582ab0a6a085a01ec4d30c35001e2b18007106a001c28280070ac6000c2ae851b0b220f1492f80c10b1e169c0f7826d093a037c07f8539076e2fa422d80bf192e12f40dc856b062209c436c8725230e00f433d80cb00f2233c3d28a70817f146c29c80ff0b1e157405f8f4306221b646388b9081bf14dc0a440c18006421c00340618752303c29c91e906ee1e3c1cd40078a36000c2c8925f0166037c03092230fbe001c80c40b38a1a140405085ae80c3000c28d859124be174430a80df244614442d3901900c21dc40598ae7097e1e3c22381dd1cfd02ce2d38def01664062030c55d01be14442d390191e8637bc3e480610f92406457387e10736030206fc5630006157428d8591078a497c28382c906222f32060c51b21a614e2059c51b0fae))))) (q (q (q (ReplayFast.packedGroup 6 0x24440b785e7042a030408481750ad2062c0a99079212606320bac9110f1605d20c5c02d01820b34368875102de0e1c3758003128505d619a8948829b0f0c80b8dea8183030401688d7024a24d400080d786c6173c3ff402d8ad205bc0608ff700f2062c0c78215216204740008ff706ba064c7b68227045200b406b8175029a19640ce882d062631020cec11d02aa196c1898c1a832731940aa86b9183d063e08f8984831b359c6b483d51ac1062e0c581cd0115062e2b4807902de03047fb818b026230542478a9f0bce08540848c030f160cd48c8418b82de3fdc0c5818d147a07c416880030da23d5c556418d89b637920c5c4db02de37942b48079042a456c00181408303158c5a1417ba06241e4237416f8ad2158c0b74171899e07dc2bc839303f505be0338b42825b04b43c2416d8a42153c7c8856e828307dc0a041698ac60e62060c4dd106502f613b804d077101ee9128bb2800300040b481f70ac602f406086090b86072c3e9807b026208146a84169817a030430485c30f4e038406a8169091e12243e98a0e82d3361483c8b79244a33aa000c56301ce02f400080c10c12170c3d381cb0fa601ec858813102d248946b940bd8ac602f407387a7202e40c4000807b02d308140b48943143a45745364169840a0ebc61080111cb902f60008515070e030416680bd0da21d44294852d03da149c3d3903101c2405c5e689d9063a34b41f18be301e5056e7ae8f6b0a863ae20a9cb9b17b20f641e98ea681470f0c1e280310419000630485c30002136c0e5856305450006000807b8b9e3eb415e80b2800342c40e5813101821e9c7fb86b9035601ec00088dd014624120a8cb4b166e272458d843709a21204823414f9392049459b40c1829e03043d381cb03a1053e0608609023a170c3d38ff708d6158c81891db029a01ec479892f00ce2542060c14f0c1204742e187a71fee0544234846b0c26131c0ad8009042a158c8ed9031181603020a8c16902fe054c0a787a71fee0544004821503c105a63d38ff702a2072c0a9814f0c1204742e18009042a0cbc4b1415b86de21641b44153829e1e9c7fb812301aa08540048151843a3db4113801d005a2f1a0a7c11d0c12170c1978ff702a2072c0a7898282a3158c7fb8123073224442b18ff7024a05440e5898082a304940a881cb130d054624083911e2d053e7fb811f024a243a0a4c3bd1f55050e0018204828307c45364137890e2d1a09ac59701ba18b414985ae825b04bc3a3812d02aa1aca097c81117ca08cc1188d4a825b1d1c837412b831a04c2094c22d189904666a3832d201a08b416b41138722062a088c3890f45042636182cc815f02bc0c786a8804f009c237406d80a201b40848561120a035425688ff0a4e08142b085cf0222489433380631b8616ba088c3af0222181c72e41118bca0ebc85883ff1cee313c2d683d902fa1bac107874b0eae1512084c4dd09b613541c7827511fa240408487290ea21a842b089048167142c059406d8b9e01b421684db0a4e126c2b0805117f60a8c39885c30b8e172c221860901aa42c40fb81110b4e05742b741118b9e0ffc3fa87f880db173c216806d01a9029618d83c280db01440fb852707320e3c098856100da35f46a98607212a0c6c6ca8c0d07b60f4c6c988671b1d01b62b08051071e1bec0e8405180a2044c498811101ce03fc089893103da425403690d7126501b60528113062224c406a89170222039c2c7806d0aba35046f78f43125e0c943ce8009007e17641188f68814b014408989310222039c0bb80a51265014606a81130222039c486830d0aba2f2c028892e822703ac088c119022623ec2bd8111122e07e433584c71a5a0c7c26988d28233044c47d8527001624cc8bb89308227149c0058933022624c461680d48227044448b831d1a5a131c7e280d4822301d4293800b1cbe24ca03ac1f701a901ae09181e080b30164054812d1f7614cc8d4405d80d6295426588210222126c26d85eb05ca13dc03a805d0b32388a088c06b099628ac52a8a1b0bc204440018a24822346ac7ee8daf13ee190c8d182a9054a08e42bf85af086230da035c49b09b61104088852705460444293806b093629ac4319079009603540e58307068e21444db406ba356218c09488530936136c22087390bde01ac1628fcb15c104460888863023a126c06a8003143a044c1f78ff713d5044e48489f88223012c269896f0222000c518411189b61cf424d8849070e218c08e804b22f6277a06ac08d0182000c4788561023223ca046c0c1011a133c475408d800623c4060860b11ea023415888f2811b035447588f50182182c00188f1116a07b404640d5899e030608980c111d6044447a848311d9030600188f1022223d406088f500060354478411391da000c4788579022623ac27c85568227044c09785cf02560474001813511e6126c8b185c30b960bec0838011040a400c07041358ac204ba089c113025f23d400188f10af219ac0f6800d00220bec47584f90b65044600188f10ac204444794113800623c4089856111e504ae00180df11e1046e2bd866a8233149c26384cf09a6132c47588cd11de110424d832f109204741c3873d11c60044087ce31021d044e46684d302230b6407040af836202ba087c57b10b5043641388248187012c06141098992) (ReplayFast.packedGroup 6 0x23bc2448a1a8317062c244807901622b620c5c91d12820ab41d78e508313185c038856101863f740098187171a149c10280150ef6062c0c48e768317030c2938617040a3f743bd80710ac2004c0c38b8d002a181c72e8189875e286c1568ad8830f030c0c389010c0e185c06189d71fba149c102807100f242c462441878c2e030c8ca89d71fba149c1028071120201e48588c548027158400a80c30c2e01c42938ae514ee07e41028a2701620ab40378e4d0c0e1dec00983fa802b000406181cd0a0a005205ed12f0179060e2d38e8a8277000471141398c0e3292097cc7f212a0ccc72e822d1db504b6247811281e3126c0004097800244fa038c05300e2025c00540159a4a005461f40af8ea2387451440978ac62c3a038c00b00e203fa029cb11145602bc5ac805305c62d4a029c0af16b203fc0578b59012e07b44a7855d16ae17646fe811f00a62702057c5610ac62d4c51581f70ac62d4c5ab812f0595025e4a784891681025612382511c8d024e42b81fd04963932048c04b16bd023600189530af202340fb84eb00a1023e87d8aca809f023c0278ddb0eee17f42ed8093012a207404888a8811f013c6ed8777011d02460fb8ce4811f1574715813880f704c42e98b92809f013c04787b7009e023c00188450276024c048811f03061a4c160880b05a1013e0968563009e07e40f88822809f04b40c38561011e081404b8091012a04e40278cf119f63d0c677856b19fe150c3ce8cf8809f023c102804f0126025c03d80af1c2101ee04780f10c8204ec3b08091012a0ec43ce807b0f7e039c08f8256830f158c096413b811e03c43ee812d0122025400185610ff604e42bd841303f2145444686be811f04ec0788187011e06243fb84c90fd9062626684d11121023e047812d031217ac0c384c709360b94270813b025a03c404980970f523834373811d0e7e0cbc21a84af03161fda0c3c12d031217ac09d80f1011e024c04b818709b6126c17284e11a921d0425587f71c1a062e08f87ca830f34a409d80f1012602440c387f7097222420c3c0f1012602440c387ed0f5a048c60884850fe506260c580f1100e04ec45e8093012e02440c4418b800604ec0278093012a062c43888b706321b8c1609129103d062e0c58193031e22a426680930af214620c9c093012e10f404883de831f013c437418b827603c43fb818b0126025c60c87f283171d04374818e83130f7c21e88b2827703c40c4813b0096201a09dc12d0276385c431413b809606240498091027622820c4c12d01e2013c049809103161f8c3d486e70d2a12e44358863023a134c0c4418b8126025419583190dc61d3c09680f10326000c3fd856103161f9a0c9c55900061f3c121806d0259063e078804f0126025418c87e2825b000c46180f11006024c04a84d30e0903c6078812d0d7903c6078818f1096013c43b80910006230c3e2882e831f03c445880f10f521b8c393818f113a30e4444418f81e205fc0c6c66d057503c68d5818d01e1062e350813881e303c426e818b031e023c0498097107a1ea470686e7023a1cfc43187d11082170c6c08c1909c20b94427418f8126025467281f903e2000c411418d8936062c078c0f1012202543db87a90dca1b0420980030f9d062e0498095106e33940f88818809f072c0c6818f0316000423f8193063a013a0c9c09301221f743db81971079013e2e78801009e1eb470187ca809f024c04881231822013c3fb81930e59065e63384b8831f0634000849b0f861fb408f8e0c8317000424d818b031e000c44a418f812602540fc8ce48317062c07881cb0f5906360c7884b012202543d486e50d82104c0c6418f80d222740c786e70f51064e34b84b8831f072c401809301221a5425c418d8006230a0c5c093012204ee69484b8825b1b7c3d440f19b823fac3d44019803218f206bcfb3041101ee11f8b9907ae2f42016c1db0e65008602d85370455000600080d703963fdc35c8561026204ec0168ff700f6094c7d08673078a028c80b83c3244a1444064801f098e40ec078802100a22ecc10a88d103cd0086098802081e304c40e880f1021204b203dc131027600b403d81d1132e03c409690b1021104b67508afa821301e42448c1481e3265c0e8805112760e342408ede80f7000403d85cf06c63e3a03dc001026204ec0168ff700f644bc078804103820d9c3c68109035503c689788c9173a089c078819701a501ee0008131027600b47fb807b20622324113812d00a20ebc0cb836702f904b600090310276065c096407b800204c409d802d1fee063403d90b1008204b41b386c523a604341d1818e80f70004098813b005a3fdc84a8827008201ec3b38367152612140c5418f9d4229420c6c70b00a101ee03d81d1042a04fc6e68cd907e6374a0c5c05103821fac60a413b8002035c0168ff70396062c09d80d5110622bc39686d500d60b3209dc0d512c62e2c09d418b81aa00b424480e082eb0f8c0cf873c805b00b406a8175141e15a42678123071a123c76f417582ea137c41941758ad200b42b18a1d0ac2287c06a8965023e0b34097c6d10ea21a82016c561005904b61b3812c821304bc1138229021a00741d540c1877209da03dc8d1023e048c4c1402d9fee15a40b7802d1222179c10a80c1021205d40c5875d202e01ea0c5cff7005a)) (q (ReplayFast.packedGroup 6 0xe645eb90730cbe2eba028d259001600bc2e885d3177a0e6402840a78b9e174c05380b58b9e174c1df4081810200bc2d785cf0ba6018c053800b0b9e174c24e85be811f2f4c5ea83d116d90206307847f0a2101460178b6907b22ee2017c5a90ba2173c2b2802f00a217442dd85b90b9e174c2d680b5040a02042ad808f16ce1a7452f80a7893a2dd2047c5d1040a173c07b8269225e3e4c00f8fab0cc247dc15f869c810316b42aa83330ba200bc00585d316e62dbc1e49248805f16b40478fa10ba2173c2e980b5040a02041cc86610d3a0844017408f801617442e985ad011e0e6427f408f8b5a002c2e885d307a22df2028c5d104860814199824300a216b404785d10b9e16a42b285bb0b722d8c5b3869d014e156c14882bf219d029e5b98fa1249e2dc41f58b6c811f002c2e885d301022e041eb8b7e810317442e785650ba602045d1808f0aaa493c5d68bd5045e074a047c00b0ba2174c5c240818016173c2e983d107ae0f6c040849d17b902062e785d324e5014692c824300a20a3c777808100162e7c5e4848d128d01462e885d30732023c2e885cf0ba604cc12181d3057e01447fe8188811f2e841258bb4810317442e78205010101463af85cf061217442e98205173e1a742078085002e3b24041832d177d002e04781cb0016023c00080510ad2126c0d380e103820b3436586d30dae1cac05380e7060a03ac0ce87bb1341039e005856900a2126c54987bb1301029e2f083351fcd023e07580e11592002c070808f014e46ac52c40a7834e0cac053408f81c2268426981a7011e065c07341a7801603840758411163503ae2b0800a81c30384005856301ce03ac7e2404fa04e013a0cfc32d203d03ae070800b01d6182c338419d8016189457d418f899e450a09ac6071cb503a67d083bb0a420dc2005c00b011e04d4073408f8a4e03a2005c003031e002c5658b1d01ce023c58784cb032f0aac60b418f831e296c0478b0f00d22bf488081330b3d063e001808f161e039c2bd81f90d49029e15780e0811f063c52d800301ce07e416586cd0de6002c58e81970396023c05341978006268c0c78a5b01ce134c45f418f833a1364190913d032e039c2bc818e833b000c4d184d30016039c58e8579182e0bfc57e82ab028a2b2a0c7c18f0cd5065e15d8632831f07dc05340e3802e225c59885cf1426002c0cb842d14c60a6c102819d025e0ab449c807901c6005c5988607031d067605f8001063e181c0de41979352012c59487c10efd063e05f80171662002c2b08b2f16421c7c06183af0536081473b84891271050e2b18b20804b032c1654017804a02fc00b81890eee050c2cc80bf14ba000c1908c350ed9005e52e804b02a2163c647862b186e13dc34280168287012c0a18893108e1d620a1c599017e29743b68025801a00940a14101801a07b40c74025809602fc6478a5d1f3e163c31584f70202009406387bc828f3b043ea82831fa502fe05f8197009617cc2f886170006051c246848300e200d4264819d0f6a120c5368aad0afa44220cec0bf032e051c24180030be616e421680b9136614245564147817e17542dc8147085a00340f686c6828f000c05f81970baa133c88d8147190102fe00185eb009645942f885c10b1e15bc3ce85f320263db40cf8185032e002c0998399075e3a9c7a9853d017e06720d2c72f0dae2c2c09f82db0a7e11f20cfc5eb00963c0c2f881850be62ac45a284a7144106761fc8b44832f000c02585eb0be617c40cb81851e062a9c59884a7142d065e02585d50b7206742ff87770ef21b340cf8b290596065c8be419f8baa06742ff87770be216e405c84dd07fa002c5fe824f015a29920cec5b9033a02e426e83fd2486297a0cec5f3009616e44d58aa31f0644240cbc1ed17fa003c1fe800c82ef15e4338401582ee0052049c857012609146854015802a03920a8c15105aa05de0bb885d067a17c40258266820b018c2d740ff8aba041407f415181fe15740bb810583da17e4082907e806b00d40a84181830200d601a818505c6287a01aca1f034a2d2c4a281f7032e0b4c01a8add033e090c2b48079234606740eb881a834b030c0cf4197832e06945a5804b167a45f41609129143d06965578197006a2b740cf81a51776183459184d305f626d20d2c32d0d35067e0018b4314de00d456e8a1f016215a403c894482df15f45dd4035943e05bc01a419d97de08d201ac185006a0bf45a14035806a06120cbc57902a3000c5a1403583ea2abc0c487770d9a38a401a414f829e0542097c9f3025e2b540018ad1032e394c569412f923227cc560807900062b440cb8ad3159e464c2f283af03ee067c097901707861d7418d819c825f04bc8588138833f08d42a287570d5506761c78c4c832f158456a800315a221b44f98197148a06746168ad6833b1b7442e8101068230f20cbc56115aa490c2ae8ad08327425473b418fa1aa06220c5c2ad07f506260c480030bfa176c8518b4705c6288a0c4c5f314ba163c7cf8c8f06921ebc388404f809e42720c3c04f204104d682b81f701c1039600185648093012457640138a4e030c10285611fba004c30b801501863d6c2d5903323ee01c42f58b8d030e04d407b80e4830f16ac2f58607026a03dc1ff40138186185c7ee801300e2061c29382050ac200545c681890316) (q (ReplayFast.packedGroup 6 0x17742ff87810dee1ddc37087d48057002c021802b00a629fc09b85dd00763ac465687770eea1e0402281f10dc21b5c37b814680a700ac021800b00a60cb415780d50926373a029c90309263762015c04300162ae451f802b2371010e005804303c62ae41c5802b1ba1010e17d8017801e002c45680170086014c48989cb1956247a029c01700761e0437b8053025e1ee45514053802e00ec69b87768087005c55c895508f62cca01dcdd10d3100ae2438aac801f0afc0e5802f063a0bf40a8800b00d21854400800f002607b401d85d7005640244d4402b805e0c7430a800f03da01a417e800b00563e0c551403b938a2ccc015c48d008500661d0800a802700ac2b1802b0026000423f800b0076014c16586d30e5600645478b28803300bc00c88550025014e512802b002600640f681f102ea29d201dc02b0032004c0058579071e45c40f681751fb900e61e190171531004e00989f70016247403c803915ca00ac00c84dd0076126c0bd8ad909120ebc6528673244a0e0201dc02b002627dc005891d025e123c04440398ac200aa009c02b007600e4053803b002601c4015832d114a020201dc02b0ac201c401d81f900a6428402e812d0015017659588611421014e015803b03f2149c121849b0ac2081400590b1117e44943aa86d505a204740a683ff0b5a062c02e4027804e385201dc03b00de01c453a82050016275c03c8fdd0056465485880eb18aa126c53040138056014c0098039014e00ec038802b00a6004c4538b3a80e300ac038808f0006252a047c06f120207e48f580d480e3014c00980b4807300ac2b1802b003200e48d58a748077158c01540398056158c51281f1055a00e43218052807300ac2b18a250bde323c19282ae805700bc00c803b0056014c00b800305f6023c01c8173156900e601c802b00e200ec2ec85fd0eee1d343504039803200ac029803b002e0bec01c80d1248629da01cc08f003200ac029803b002e0bec001803915c62ad453a8b4f03121b743bb8781064a1b3437086f72429023e04780ad003200ac029803b002e0bec0688fff1f0502b600c802b00a600ec00b82fb00e2000c04780f90159023e01d80390bba000c571832715e500ae01d80190c2e023c05781ef156a00ac5a7923b144900ae01d80af0072023c00c861703de2ad4571832d242e08e40158314815f00bc01d8019085a039c921803a811f00ec01c806f011e0f74524408f8076062400c861703de45dc01c838b15c501be017842d003100e601d81510072014a033c38f001500ee001806716a1009e19686ce8033009c00c808d016a0064013808d01aa00ec48e856100da0d344a640598722002a013c0030202038200cc00b0032009c08f8059167e12242b64059804e047c05b8493019637f2013c967004e00644df80b7092617fc3bb86cd0aba44a44dd402781ca006600c808f00de00644d884890076158432489bd075e3c7c4b3807903ee064c09c401980de00ec05784db00320cbc222856300ae15840134057a1c218da013c03b003202bc03784db02f61aa419785c30c120c1c2e5875b023e009c271801316760424512402783b216240da8fb524d1006601380570bde02bc03784db02f600641b590db00b2014c0d080130b322974001856101ba2cec0a48a250eca089407d80d280b3151c02c4057815e01bc26d817b00b200ec1838f99190a014c03c8e2f13d1009e24480af00de136c0bd811f143601e42b081810e62041401380570ac62cec0fb87870796313a082c11f070e1e1c0404059815e00ec082805909122b6202cc36b007621cc26d806f02f627dc03c8c8510be01643e9802700ae31540fb81f115c619945244059805e0162082c0af09b6047c037803b15b205ec08489f6815f04c408f806f0ac6041403c80af0ac2123c5948c2f165504162b18131023e01bc5088a25091e0e441cc8d94815f42c460a408981d6158c571406f8076126c09880890c0e1aa4287806f181240c47cd81610cf901be0378ea3203a461a01dc03b015e00340f6815121ae014a073cc2d13ad00ee01d800b0002126c23f83050ac6039c082894b126e13bc46c4105826201e404490b11811039e58b80d514363a8450840af945202bc034800316a226fc046811f02e22cb2057c0af00062d42057c0e7030a29e42bd81f9059602bc36840e7807617d40b683828077000c01d80e18172078c55a403b800600ec5a8803b00cf28a4033800a8077000424d800b08fe03844d88b1f0ac600ec1c88b3a81c3000423f80e101ce23642b1816b129607e403640e781c20004005847f01cd03ae0fb811281cf158c07340e18002126c005847f134e2a8449b8301027e204c36980e11421039e09184371b823a84369869f0e562aaa070c68302bd02d62b1894a814f158c55a408f8ac626ea040c563167500ae19a86e30dd21de436d879f1ba200ac59d402fa16200ba028c3d5001500be05a808116ea01440178b6f001649c45b683c90a062dca017c051005e140c08240818102014401780a7011e140c5de408f8102023c053c02f0209023e02880810a060382040c00b00a217442e983990102023c1eb83cd0a062f6a047c00b0ba2174c1cc808100a2140c04740518ba2174c053800b24b201441cc808185d60f641e98bd280a3014492c80a7010202d4070c5d10ba6) (ReplayFast.packedGroup 6 0x11ac302800300a5017600684670c2611ac70c805700ba17042f6853900f63e5c05e407b808202a41e1405d88d641e4020805d0112023a02ec46b00ae38642e4807a80af136c39c40558102003426d80f10052126c2b0856305463ed48ed85c30b961d8c02e813b00aa015c31f819123823a32040c00d09361f4c32280410b8e003c01dc1470b4e15ba006c0030019005604d809e801b003400a804b010200ec26d80b501760264075400d802a0234040804b010e025400680eb00f202c2040c04b010200ec053817f012a034405682af017d020601d80a702fe025404080d101420abc04b40818076020404a40a781760254250800c81333f140064095802a025400680670af205348b840818bc23d7c30f84e109ca02440b28fae80c3321478b813f1e3d005601d8daf002a1574072403b80c200ec26e809880c3000c01d8015802a03e406e80b302a100ee01d804b016605c40538081016e01c40304081809605c4053803b019a02020b8c0b302e2000c006804b225202fc01d80b302e5018605d806082e70aac5dd403b825e133c059860d0daa000c006803b059505c636a8bba81030abc040416d82da31f409b8f1082db002c0968c7e82d73eec23341579be23cac0ab90791905059e0888c7e82c33c54641813f1e39057e27e86ca807b00f4402409f813e040a0a9c1531e49033e06c80c9019e16920aec4cf024e01a422c41358186124206ec0150396039c00180dd000209ac10287c101ba0e64033813481cf072c078808d02ba00540d58003001a03e4102806719ea396c073903100f231220aec0f101ca03c400a83950619054e79684a51c49054605d8678829b07dc0064149801e03fc2344147882e1fa2005c3c9001505161e7800a827f0f34005413787a2002a099c3d3001504b61eb800a80ef01dc005412987b2002a03cc0790015049e247800a82270f2c005411187b6002a087c489001504261d7800a820f127c27d4013897e004a082c4c10025040e26180128203136400940ff89ae004a071c4d5002503862f0833880fb01f41b740cb81c62cca03ec29d00f9030e293848a8177134c06580e101a2030c001800d03e6182c05d40fb8a86390a05dc06722e1012e0258029000602ea068c0d1057502ce0018579001900ee0fb8094802b0af4059803a801b003400a408d801a0232043c00d010d03e6006869c81d7003440740e7801a19ea070c00d096d0376006854a81a3003433640cd801a471a065c00d12d9030e006897a817f003451b40b7801a299a056c00d1509029e0068b38814300345384097801a288204ac00d13f902060068a16801f1104009400d801a17e4072400d801a1574007400d8bea0dec2ae92170b1a48ac0388081001a0c6c12d815d0b5d0206038808104c20032048c78f002501a61c6800a807b12040054015807a005405b403d938600f4598812509a201a47f4403d802a2bac0488013028a00f453e40919386023408f8069148500f64e1808d023e0b34160803c802b005404a835116be31445a28b890bc216c200ac08d002a270c08f804b00d2290c009401582fe185c00a818d014d005635380910026005457580ad0996152455b409586a2314404a80918122028404b8aea81430d4405b406992a6270c03485b7002501a605089531386047c04882cd0d9a1bcc1aa8aeb00d21a9a050c9530c16028459840b783962baa053cb5f012202fc03880a681433a845a24099863e009204bca2f06a22af41578a7d00e202564e1855912a500a601485050052126c0b480291d160254005860700c642c41d04095816e00a201ac533005500a604b8563006a3f8461f8501005202540e4800101860c8c0124095834231142cb4035806a3a2c1a080290342158c04a8c450d45025606183291e8900d631485a7006900a600590b101963e6400085eb060e06842cc856114ba2e340208c750b5a10cc7f080dd022200a404e8099207a040c050880d019a0f4c1ec80951a45032e061905c80d701ac93f40418082002a05bc503030502860a9878502fa1dbc5cb83cb025100d60508e8a802f27d400b8561006a02dc0bb8ada817307e408740b78ac6005e56f891b0bf2005c0018adb016e04bc491818905e21dda05bc00315b617e405c8adf016e03440388b0d053e291a05cc493001502de4c8800b1516047c0658d30805f00bc14440b5805e0ff203ec02f00f902be01781e4815b00bc0b940a7805e25fa047c02f020d02260178552810300bc4004023805e008a038c02f085901be017816680bb00bc43c4053805e077a024c02f23510116017843e808700bc1bc403b805e3eb2015c02f0b9900960178614802f03fc007c017004a0f740074017802e15e400b804b0026002c1c784cb0a81009600b800f024e18043bb88c5005e02e4127842d1215003e00b800b001e00ac54590af004900ae0178017085a02e2012c5fb0af21ddc3a6838f1e0214c200bc00f004a2a3400b800b0056012c0098adb123e2a2c09f803b15d23d9436e403b887a17740d28ff880572a342768adb15da121c8aa87950eea0d6c0244025805e002c0158aad090e45543bb86cd007610b4012403b955a121c8aa87770d9a0214165402b805e1774005802b03c610b459285ff0eea1b5c02580130076240c536843d1abe069419286dd14f500ee0058b251d62)))) (q (q (ReplayFast.packedGroup 6 0x1ac00040058002030402040018096000c002815700260e64000401380ae0f141e18371003a01bc00f40018002015c009850f0031007602b801d0789007e00280f901b2059401182f8803b001406d816500e5004e002808b1f36031c062801d003608940a580e505f1001635c800480170f1406480d901d1002608080b4800b42c4000850f001600ac0048057009602b480b800518fe04e463d4005809602b403c8137000a3c1a004c001005605b402580ad00fe041401780af0786036c06c80870aaa011400480ab0276001403c8c7c8017004c005802a8027143c000400b8016000406a804b02c231ec37f812d00923c12005c04b015900060188507005a00c42d680bf0b86015c9128063025e004c00581090006424c102803f02160e647da802508d229ac113819901a625a4000400b8016005c01680310b5a02fc2e18057244a018c0019093040a00fc84c801f13ce27540138a1c802700b401885ad017e170c02b922500c63c7c02e80130006424c102801f013e3972009c03100ae48947908f1f017e170c031800b08e613946f6850d1182004a018c057000600ac0b380bf0b8600b401880510066018c005812f010a04f4196804703a60e647828f17170e05141e28f10806700ac016816700620144031800b0006021409e814100c20462018d055201640545e2804d006200ca028ce63028a014472e90171cb5018627084e50141011e26d879108d2119c270811d070e304c4e689ed017227aa016c0632162015c016812f02ce00ac912803f000616b405f85c302160e647da80d7015a31c40b8402d808e018c03d91d30006015c01680a3225e2bd43e380f3007d011e031804702190176897803f01ea05ea01fc17500c1002e02e803f017e03c4005405d807e01742d6802a80bb015c01f8051028a059c07b82691f262f3c788403f807e011e07880be807f000c097803f016e008405f85c30b8203e42c8805d008e0ab45418071029e02b40a187d302e60204808802a808f02fc2e0812f007e2d74010859100ba44a436886b103ee3b8404b8236807f04bc010803f008e036c063812f0042000c02e80bf01f2089c4138fb5003a3e4c0ba83e6808f011c114806381f202fa023c12f004200fe0048215007e04bc0108003212602fc07c8ab3157204240fb85af00c6425472e403f807e169c0b3802a807f04bc0108c71007e000c052403f8012011c01f85431f99007e00b812f18e23d0c03e810d0126020451e832d14e5002e2d6802b02ce03dc1348f931e2e007c005871282cf060c0c0901702ce3c7a0c1c18300a2044463e41839e2e04b46424181828a04dc642417ba13200aa0bac17518fe04a47884175822604cc63e41739e0e051478640fd82e603f40888145191905ce6488f3b02663d2207ecc93026e3cf207ac111028a31fa018c03101923eac00180fd01ea3ed4020417182c202020a3ce7d026639d2044cfbd0a66022209dc13b00b2051a0b5c06901d505a601580c11cf901ee02b88588003000403d413980020c2a006c1390019059600082b682c70004746412182420032036c06d00190586000885082af1894006407380e600320a9c001234905461c0800c829b0c3c0064147800213b20a1c001122900160008004827b0004207413b80022a22097cf99001904ae0008e1e822b00048e0404580020112082c603001903e62f7800c81e317b400640ef800227e2075c001025d039e000899281cb00041a540e38002073a06ec001123d03460008920819b000454640c18c0e003205fc609001902f60008a4a8177000457640b780022bc2059c02912c5005e0008016815b00041a340a989b6003c0b581488143038c288409f943a07e44ea409980960082015c02b1e56027c04c8f1c813f015c04f875d1905027e02b802b1e5604a480b8f14813304cc0898c8320623c52015c00d0ac6026478a807f005604d204cc00d02d201fe24d800c805742c4015807f02ae02647d0816100931ecc14b800d0c0614cc0244099801a00ac858807f02ae066c24d85050256054c082402b801a06cc8588c830372436c0a586b91b0604540ac8f2b093600342f782c7005642c4282850b0026054c7d081610a660e7a04bc1331db5019e16886d10d6201e411b4021800628c406a80971432288c087800d0936136c0bd8a2300ce20c42b08a35007204247a780211cee3b6417d8054812f15e40c7403989b600e204ac0010d5206dc083406b80020c1a014c001025e00a40258a1900d62422014c00d0ac600a40508099014e025c04a82b8812f00040978097001a07dc04f806c814f000409780cb0f822422050c4bb0006026408f8883133a07dc04fc10f00f23f7c168409989a602640a1800c813703bc0064099941e24d40fb811f0af219e204bcf5120550256000812f06aa2bdc379408f96d6000600680010c0e037407381cb0262015c04b80951812360c0479017244a35f40968d82812f40c4849808b1f3635f46c180c9003e002c2738d7e812b00342878000811f302409b8d7e811b048c69b8162811301248d640878abe0032040cc7b1e1a04cc0948f07202e3c1202ec00d0ac20f1202bc5610019014e233846b1c32015c02e805280f727b451a89fb145a15e40cf405d800604f430985ad0181014e2358e1900a6003430485ed20f201ea029c00d00ba) (ReplayFast.packedGroup 5 0x4440998e6f028e16b40be802b1e86010c2b9803701520e62006c53b001600040f58003040a009c087800d002e056409481331aaa39bc00e8fbc802f002c0008003021e00342bf853b03d6081401e8045005a497462585af0c32141c62b400d8282027a000c00b004e14ec2bf8001000600f4008820518aa00340f58e76801b009c29d857f0a86042409b813f1c8605a47398f4324ba426472b8cfd11fd00060058003040a009c29d861703d60004195813d007e39da000c53b03d615fc01e8027000201e400640018002324c2a1802d18c9003629d81eb000608142bf803d004e01dc006802d0256005c07d8e76802f00c400b8543005e193c76640179d1e193c743400d804e14ec07e8f3d1cda16b42a18ee91d4a193c7a18ec6801714ec024857f0b06160401980190016177c00680170656005c484801700060d5437986f10dc23de4076861f002e047c72f81f7136602d42518100801b15fc2c185810066006401e800b0006090c29d8617009a003400d80470a8625dc2f1815902aa32340118c2a808f0084013804702b204a40998d631d4e0074044404798be316c0898c5d022a042c05a8162801b15fc29d80030016160c2c08033003201340068543008d01362928f4324ba1e2419080170a8e2592023c065007a002c0018243004e185c6328077027e04dc755815b0b5a3a3c0c381a3066e3a9408a810b016a038a006c57f0b0616040198019007a002c12180270a76185c000805f00ee0134757800d02ca3cf400dc32b002d006601e800b000614941218021004e14ec30b8109021e0124023805f00f201dc0268eaf001a00642e385c90a46006a026c027005a497479e802f066e061a006c03d0486009c30b89771d9a027411e800d0b5a00bc0c381a3066e039479e401b8c2e036c06c8165044a0c0c79e83ad02960cac6ce801b02461034075400d800600142d7800d0f5639dc0d1804f231900662b784170842059407e8151003101261e28371019d00f684983330b5d002e06a8003004e002c2b885730b8e144c291803d12861bec1c3805900a624d201ec3e10bbe012401e84c709a602d446d403d81c202a449c81350079012637d838700a6030a005c09d01aa000c29d800b009205dc06e4049813a08e419591a30bc601d403890b100aa1f02023c109021e3292022cc430a86313a020c069024e44d201fc109002d00ce169801280630a640a9400d80b630ea000c00d000100be0908000805b0b7c000402b85ba0002013c0c10001008e1708000804303e4009401d8006007200fc09502a1007622e84db0546066401240198732012c01081d31eb2049c0878a0e8027)) (q (ReplayFast.packedGroup 4 0x42ef879906561872006c00f0026026400180d502460032003c12700f20232002c00b001e001404c804b000629fc4aa80cb0176020c09182ad00cd001600785df0002004400280d5000e187469b8798800f000c19580ee800b000c002800f00220cac00085df000e187415687991a6e240a002c0030016003c09e8011002e033406e812301f20814000853b024e006401385a71ab207ac83c8089000900660138e80802f0044000800f042a36b400180bd20461b540b740138016003c04d40118022002c00780030535003e005845301d6003c2ef8001002607dc154401589960022009c00b08a6003c00085df0c2e02cc2bc80111c720024265808f1ef9004600580eb0002177c154400f88a605dc005804b1431003648480ee8017012c01384db0016119c00e84688017002c00684430b8e00ea006c01301fe003c013801102920054081800d02f1005607f800f004e1ce4233801501f20ddc16280350151004607f800f004e1ce40a480911bc200360ca802480170034013800b02910036009801f09be015c03f87910e86002c0a681070fa2059421484210b8e06447a185768017015c01c9079003a0012000c0130a7615fc0058001000600f410281eb001a03540088017008a313c1078109046a1ab457b8942802f081401080270252) (q (ReplayFast.packedGroup 3 0x40938123002e00241668edf0da21b4c30587510e5611542da81170a5d005e09181270aa1004e003800112a2049c09180130aa20022009c00112a2048c5168a7b03e20b44369872b02b9002e005893a8023002c532400f80162cba006c00b1429001e00580070002015c4cb81d101bd001e000800700ae2542003c00b014e000400380571459001602b800b01d6133c000804101a10006002807100160004075800f0006039c09280dd0262049c005816b0732009c6ca40018016000c025800d000a003c03887c1138a0004195815f0599003600580110096000c0bf8029001a003c00389548023002c0bf80290b3a) (ReplayFast.packedGroup 1 0xc02b80010012002c00280010012003c003800d03ee01e40588011002a3f0a004c013001201d403684cf023500260098059000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32217 : (runProg 6 (evenMask 217) (s32217,get4 s32217 0) p32217).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1_H2_R1.H2 := by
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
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
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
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
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h26 h28 h29 h30 h38 h64 h76 h80 h84 h90 h93 h100 h102 h107 h112 h116 h117 h120 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u48 := (R u112 Z2454 112)
  have u52 := (R u116 Z2666 116)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u25 := (R u57 (R u29 (R u26 Z1242 26) 29) 57)
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u61 := (R u62 (R u57 (R u29 Z3131 29) 57) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s32217 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4114,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z909,(R (R Z5128 u84 84) u100 100),Z909,Z909⟩,⟨Z1977,Z6734,Z1977,Z1977⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z7267,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z165,(R Z4492 u100 100),Z165,Z165⟩,⟨(R u7 Z1139 7),Z5305,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2244,(R Z6842 u28 28),Z2244,Z2244⟩,⟨Z3433,Z7563,Z3433,Z3433⟩⟩,⟨⟨Z387,(R Z4776 u76 76),Z387,Z387⟩,⟨Z1392,(R (R Z5672 u100 100) u107 107),Z1392,Z1392⟩,⟨(R u112 (R u80 Z2484 80) 112),(R Z6961 u28 28),(R u112 (R u80 Z2484 80) 112),(R u112 (R u80 Z2484 80) 112)⟩,⟨Z3645,Z7723,Z3645,Z3645⟩⟩,⟨⟨Z657,(R Z4954 u100 100),Z657,Z657⟩,⟨(R u65 Z1701 65),Z6082,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2842,(R Z7131 u28 28),Z2842,Z2842⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4160 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z943,(R (R Z5163 u84 84) u107 107),Z943,Z943⟩,⟨(R u71 Z2018 71),Z6752,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z3235 u61 61) u64 64),Z7347,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z247,Z4587,Z247,Z247⟩,⟨(R u71 Z1175 71),Z5465,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2299,Z6863,Z2299,Z2299⟩,⟨Z3500,Z7598,Z3500,Z3500⟩⟩,⟨⟨Z453,(R Z4833 u76 76),Z453,Z453⟩,⟨(R u126 Z1546 126),(R Z5755 u107 107),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7003,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3696,(R Z7751 u28 28),Z3696,Z3696⟩⟩,⟨⟨Z703,(R Z4997 u100 100),Z703,Z703⟩,⟨(R Z1763 u102 102),Z6370,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u117 Z2865 117),Z7157,(R u117 Z2865 117),(R u117 Z2865 117)⟩,(R Z3895 u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4223,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1070 u93 93),Z5221,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u121 Z2115 121),Z6775,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3328,Z7495,Z3328,Z3328⟩⟩,⟨⟨(R u71 Z318 71),Z4675,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u120 Z1228 120),(R Z5588 u100 100),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R Z2345 u125 125),Z6889,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3531,Z7639,Z3531,Z3531⟩⟩,⟨⟨Z514,(R (R Z4868 u76 76) u107 107),Z514,Z514⟩,⟨Z1597,(R Z5795 u107 107),Z1597,Z1597⟩,⟨Z2631,Z7047,Z2631,Z2631⟩,⟨Z3741,Z7782,Z3741,Z3741⟩⟩,⟨⟨(R u71 Z749 71),Z5035,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1814 u100 100),(R Z6538 u28 28),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u121 Z2955 121),Z7208,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4010 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4350,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1107,Z5269,Z1107,Z1107⟩,⟨Z2175,Z6812,Z2175,Z2175⟩,⟨Z3380,(R Z7526 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u7 Z335 7),(R Z4750 u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1373,(R Z5624 u107 107),Z1373,Z1373⟩,⟨Z2401,Z6910,Z2401,Z2401⟩,⟨Z3591,(R Z7693 u28 28),Z3591,Z3591⟩⟩,⟨⟨(R (R Z571 u16 16) u28 28),(R (R Z4909 u84 84) u100 100),(R (R Z571 u16 16) u28 28),(R (R Z571 u16 16) u28 28)⟩,⟨Z1643,Z5868,Z1643,Z1643⟩,⟨(R u120 (R u116 Z2697 116) 120),Z7099,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3824,Z7827,Z3824,Z3824⟩⟩,⟨⟨(R u65 Z847 65),(R Z5089 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1871,Z6650,Z1871,Z1871⟩,⟨(R u57 Z3030 57),Z7241,(R u57 Z3030 57),(R u57 Z3030 57)⟩,Z4064⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4122 u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5133 u84 84) u100 100),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1987 7),(R Z6738 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z3120 u128 128),Z7274,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R Z4507 u100 100),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u7 Z1146 7),Z5433,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2251,(R Z6847 u28 28),Z2251,Z2251⟩,⟨Z3443,(R Z7578 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u65 Z415 65),(R Z4783 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5679 u100 100) u107 107),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u112 Z2491 112),Z6978,(R u112 Z2491 112),(R u112 Z2491 112)⟩,⟨Z3652,(R Z7735 u28 28),Z3652,Z3652⟩⟩,⟨⟨(R Z677 u30 30),Z4961,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u38 Z1717 38),Z6182,(R u38 Z1717 38),(R u38 Z1717 38)⟩,⟨(R Z2850 u56 56),Z7138,(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4171 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z968 u84 84),(R Z5170 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u71 Z2023 71),Z6756,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3257,Z7364,Z3257,Z3257⟩⟩,⟨⟨Z294,(R Z4599 u107 107),Z294,Z294⟩,⟨Z1184,Z5472,Z1184,Z1184⟩,⟨(R Z2318 u61 61),Z6868,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3506,Z7607,Z3506,Z3506⟩⟩,⟨⟨Z473,(R (R (R Z4840 u76 76) u100 100) u107 107),Z473,Z473⟩,⟨(R u29 Z1556 29),Z5762,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R Z2581 u52 52) u58 58),Z7022,(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,⟨Z3712,(R Z7758 u28 28),Z3712,Z3712⟩⟩,⟨⟨(R u7 Z720 7),Z5015,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1768,Z6422,Z1768,Z1768⟩,⟨(R u120 (R u116 Z2911 116) 120),Z7163,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,Z3955⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4235,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1080,Z5239,Z1080,Z1080⟩,⟨(R u121 Z2128 121),(R Z6796 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3341,Z7506,Z3341,Z3341⟩⟩,⟨⟨(R u71 Z322 71),Z4707,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5593 u100 100),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u62 Z2354 62),Z6893,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3550,Z7661,Z3550,Z3550⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4875 u76 76) u107 107),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R Z1602 u93 93),(R Z5809 u107 107),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨(R u116 Z2642 116),Z7062,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3763,Z7787,Z3763,Z3763⟩⟩,⟨⟨(R u112 (R u80 Z799 80) 112),Z5050,(R u112 (R u80 Z799 80) 112),(R u112 (R u80 Z799 80) 112)⟩,⟨Z1819,(R Z6554 u28 28),Z1819,Z1819⟩,⟨(R u121 Z2962 121),Z7216,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4016 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4422 u100 100),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1114,Z5276,Z1114,Z1114⟩,⟨Z2185,Z6818,Z2185,Z2185⟩,⟨Z3386,Z7533,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4756 u76 76) u84 84) u100 100),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1377,Z5638,Z1377,Z1377⟩,⟨(R Z2423 u48 48),(R Z6922 u28 28),(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3596,Z7701,Z3596,Z3596⟩⟩,⟨⟨(R u29 Z609 29),(R Z4915 u84 84),(R u29 Z609 29),(R u29 Z609 29)⟩,⟨(R Z1654 u128 128),Z5986,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u117 Z2758 117),Z7103,(R u117 Z2758 117),(R u117 Z2758 117)⟩,⟨Z3835,Z7843,Z3835,Z3835⟩⟩,⟨⟨(R u65 Z854 65),(R Z5094 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1919 u102 102),Z6713,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u57 Z3034 57),(R Z7248 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4076 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4131 u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z919,(R Z5149 u84 84),Z919,Z919⟩,⟨(R u7 Z1995 7),Z6742,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3206 126),Z7314,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4559,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1161 71),Z5441,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2258,Z6851,Z2258,Z2258⟩,⟨Z3451,(R Z7588 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4804 u76 76) u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5686 u100 100),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R (R u112 Z2501 112) u128 128),Z6988,(R (R u112 Z2501 112) u128 128),(R (R u112 Z2501 112) u128 128)⟩,⟨Z3670,(R Z7741 u28 28),Z3670,Z3670⟩⟩,⟨⟨(R u80 Z681 80),(R Z4982 u107 107),(R u80 Z681 80),(R u80 Z681 80)⟩,⟨Z1726,Z6206,Z1726,Z1726⟩,⟨(R u120 (R u117 Z2854 117) 120),Z7146,(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4188 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z976,(R Z5182 u84 84),Z976,Z976⟩,⟨(R u120 (R u112 Z2064 112) 120),Z6760,(R u120 (R u112 Z2064 112) 120),(R u120 (R u112 Z2064 112) 120)⟩,⟨(R (R Z3261 u125 125) u128 128),Z7378,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4615 u107 107),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1203,(R Z5479 u107 107),Z1203,Z1203⟩,⟨Z2323,Z6874,Z2323,Z2323⟩,⟨Z3512,Z7615,Z3512,Z3512⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z4847 u76 76) u100 100),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u29 Z1564 29),Z5777,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2586 u52 52) u58 58),Z7031,(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩,⟨Z3719,(R Z7763 u28 28),Z3719,Z3719⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z5021 u107 107),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1777,Z6446,Z1777,Z1777⟩,⟨(R u57 Z2939 57),Z7175,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z3978 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4322 u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1088,(R Z5248 u100 100),Z1088,Z1088⟩,⟨(R Z2157 u58 58),Z6800,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨Z3355,Z7515,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z327 71),(R Z4736 u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z5611,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u62 Z2367 62),Z6897,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3568,Z7674,Z3568,Z3568⟩⟩,⟨⟨(R Z545 u107 107),(R Z4889 u76 76),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1606,Z5826,Z1606,Z1606⟩,⟨(R u116 Z2646 116),(R Z7085 u28 28),(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3780,Z7800,Z3780,Z3780⟩⟩,⟨⟨Z811,(R (R Z5061 u84 84) u100 100),Z811,Z811⟩,⟨Z1825,Z6598,Z1825,Z1825⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7221,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4030 u76 76)⟩⟩,⟨⟨⟨Z153,Z4439,Z153,Z153⟩,⟨(R Z1125 u118 118),(R Z5283 u107 107),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2194,(R Z6829 u28 28),Z2194,Z2194⟩,⟨Z3413,Z7541,Z3413,Z3413⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4762 u76 76) u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1384,Z5646,Z1384,Z1384⟩,⟨(R u112 Z2430 112),Z6947,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3614,Z7712,Z3614,Z3614⟩⟩,⟨⟨Z626,Z4922,Z626,Z626⟩,⟨(R u1 Z1672 1),Z6006,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z7119,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩,Z3841⟩,⟨⟨(R u26 Z875 26),(R (R Z5115 u84 84) u100 100),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R u38 Z1931 38),Z6720,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u121 Z3055 121),(R Z7252 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R Z4086 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4151 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z938,(R Z5156 u84 84),Z938,Z938⟩,⟨(R u71 Z2010 71),Z6747,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3231,Z7328,Z3231,Z3231⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4570,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1169 71),(R Z5449 u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2267 u48 48),Z6857,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨Z3489,(R Z7592 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R u65 Z431 65),(R Z4828 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R u29 Z1471 29) u30 30) u61 61),(R Z5700 u100 100),(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R (R u29 Z1471 29) u30 30) u61 61)⟩,⟨(R u121 Z2535 121),(R Z6995 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3677,(R Z7747 u28 28),Z3677,Z3677⟩⟩,⟨⟨(R u80 Z690 80),(R Z4992 u100 100),(R u80 Z690 80),(R u80 Z690 80)⟩,⟨(R (R Z1759 u100 100) u102 102),Z6230,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u120 Z2860 120),Z7152,(R u120 Z2860 120),(R u120 Z2860 120)⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4216,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1023,(R Z5210 u100 100),Z1023,Z1023⟩,⟨(R u57 Z2089 57),Z6771,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3321,Z7385,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z308 7),Z4631,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u120 Z1212 120),Z5498,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2336,Z6884,Z2336,Z2336⟩,⟨Z3524,Z7623,Z3524,Z3524⟩⟩,⟨⟨Z493,(R Z4862 u76 76),Z493,Z493⟩,⟨Z1578,Z5788,Z1578,Z1578⟩,⟨(R Z2611 u118 118),(R Z7043 u28 28),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3733,Z7776,Z3733,Z3733⟩⟩,⟨⟨(R u71 Z742 71),(R Z5028 u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1788,Z6502,Z1788,Z1788⟩,⟨(R u121 Z2949 121),Z7202,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z3984 u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4334 u107 107),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1102 u30 30),(R Z5253 u100 100),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z2162 u58 58),(R Z6808 u28 28),(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨Z3373,(R Z7522 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z331 71),(R Z4743 u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1364 u25 25) u28 28),(R Z5617 u107 107),(R (R Z1364 u25 25) u28 28),(R (R Z1364 u25 25) u28 28)⟩,⟨(R u126 Z2384 126),Z6904,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3574,(R Z7689 u28 28),Z3574,Z3574⟩⟩,⟨⟨Z561,(R Z4903 u76 76),Z561,Z561⟩,⟨(R u80 Z1635 80),Z5837,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2656,Z7091,Z2656,Z2656⟩,⟨Z3818,Z7812,Z3818,Z3818⟩⟩,⟨⟨(R u1 Z827 1),(R Z5067 u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1833,Z6626,Z1833,Z1833⟩,⟨(R u57 Z3020 57),Z7231,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4048 u76 76)⟩⟩,⟨⟨⟨Z161,(R Z4474 u100 100),Z161,Z161⟩,⟨Z1129,Z5290,Z1129,Z1129⟩,⟨Z2209,Z6835,Z2209,Z2209⟩,⟨Z3425,Z7552,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z367 71),(R Z4771 u76 76),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1388,(R Z5666 u100 100),Z1388,Z1388⟩,⟨Z2441,Z6952,Z2441,Z2441⟩,⟨Z3620,Z7718,Z3620,Z3620⟩⟩,⟨⟨(R Z649 u93 93),Z4931,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u65 Z1694 65),Z6030,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u62 (R u38 Z2789 38) 62),Z7124,(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩,Z3860⟩,⟨⟨(R u26 Z882 26),(R Z5121 u84 84),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u38 Z1945 38),Z6725,(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨Z3071,Z7261,Z3071,Z3071⟩,Z4092⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4115,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5129 u84 84) u100 100) u107 107),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1981 7),Z6735,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u116 Z3105 116),Z7268,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z166,(R Z4494 u100 100),Z166,Z166⟩,⟨(R u7 Z1141 7),Z5306,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2245,(R Z6843 u28 28),Z2245,Z2245⟩,⟨Z3437,(R Z7568 u28 28),Z3437,Z3437⟩⟩,⟨⟨(R u1 Z389 1),(R Z4778 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1393,(R (R Z5674 u100 100) u107 107),Z1393,Z1393⟩,⟨(R u112 Z2485 112),Z6965,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3647,Z7727,Z3647,Z3647⟩⟩,⟨⟨(R (R Z673 u16 16) u30 30),Z4956,(R (R Z673 u16 16) u30 30),(R (R Z673 u16 16) u30 30)⟩,⟨(R u65 Z1703 65),(R Z6130 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2843,(R Z7132 u28 28),Z2843,Z2843⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4167 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z964 u84 84),(R (R Z5164 u84 84) u107 107),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u71 Z2019 71),Z6753,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3254,(R Z7356 u28 28),Z3254,Z3254⟩⟩,⟨⟨(R u38 Z267 38),Z4588,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1177,Z5467,Z1177,Z1177⟩,⟨Z2308,Z6864,Z2308,Z2308⟩,⟨Z3501,Z7599,Z3501,Z3501⟩⟩,⟨⟨(R u26 Z456 26),(R Z4836 u76 76),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R (R Z1547 u90 90) u93 93),(R Z5756 u107 107),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7009,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3707,(R Z7753 u28 28),Z3707,Z3707⟩⟩,⟨⟨Z705,(R Z5000 u100 100),Z705,Z705⟩,⟨(R (R Z1764 u100 100) u102 102),Z6382,(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,⟨Z2868,Z7158,Z2868,Z2868⟩,(R Z3903 u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4224,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1076,(R Z5235 u100 100),Z1076,Z1076⟩,⟨(R u121 Z2117 121),Z6793,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3333,Z7497,Z3333,Z3333⟩⟩,⟨⟨(R u71 Z319 71),Z4687,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1229 u84 84),(R (R Z5589 u100 100) u107 107),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2346 u125 125),Z6890,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3545,(R Z7646 u28 28),Z3545,Z3545⟩⟩,⟨⟨Z515,(R (R Z4870 u76 76) u107 107),Z515,Z515⟩,⟨Z1598,(R Z5802 u107 107),Z1598,Z1598⟩,⟨Z2632,Z7049,Z2632,Z2632⟩,⟨Z3754,Z7783,Z3754,Z3754⟩⟩,⟨⟨(R u71 Z751 71),Z5045,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z6542 u28 28),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u121 Z2956 121),Z7209,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4011 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4351,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1108,Z5271,Z1108,Z1108⟩,⟨Z2177,Z6813,Z2177,Z2177⟩,⟨Z3382,(R Z7527 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4751 u76 76) u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1374,Z5626,Z1374,Z1374⟩,⟨Z2412,Z6911,Z2412,Z2412⟩,⟨Z3593,(R Z7696 u28 28),Z3593,Z3593⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R Z4911 u84 84),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨(R u80 Z1644 80),Z5954,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u120 (R u116 Z2703 116) 120),Z7100,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3825,Z7829,Z3825,Z3825⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5090 u84 84) u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1897 u53 53),Z6654,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u57 Z3031 57),Z7242,(R u57 Z3031 57),(R u57 Z3031 57)⟩,Z4071⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4123 u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z915 u90 90),(R (R Z5136 u84 84) u100 100),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u7 Z1990 7),Z6739,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 Z3191 62),Z7278,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),(R Z4508 u100 100),(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨(R u7 Z1148 7),(R Z5434 u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2252,Z6848,Z2252,Z2252⟩,⟨Z3445,Z7581,Z3445,Z3445⟩⟩,⟨⟨(R u65 Z418 65),(R Z4800 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5681 u100 100),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u112 (R u80 Z2493 80) 112),(R Z6982 u28 28),(R u112 (R u80 Z2493 80) 112),(R u112 (R u80 Z2493 80) 112)⟩,⟨Z3654,(R Z7736 u28 28),Z3654,Z3654⟩⟩,⟨⟨(R (R Z678 u16 16) u30 30),Z4964,(R (R Z678 u16 16) u30 30),(R (R Z678 u16 16) u30 30)⟩,⟨(R u38 Z1718 38),Z6190,(R u38 Z1718 38),(R u38 Z1718 38)⟩,⟨(R Z2851 u53 53),Z7139,(R Z2851 u53 53),(R Z2851 u53 53)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4172 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z969,(R Z5171 u84 84),Z969,Z969⟩,⟨Z2030,Z6757,Z2030,Z2030⟩,⟨(R (R Z3258 u125 125) u128 128),Z7370,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4602 u107 107),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1187,(R Z5473 u107 107),Z1187,Z1187⟩,⟨(R Z2319 u61 61),Z6869,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3508,Z7608,Z3508,Z3508⟩⟩,⟨⟨Z484,(R (R Z4841 u76 76) u100 100),Z484,Z484⟩,⟨(R u29 Z1557 29),Z5763,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R (R Z2582 u52 52) u58 58),Z7023,(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,⟨Z3713,(R Z7759 u28 28),Z3713,Z3713⟩⟩,⟨⟨(R u7 Z722 7),Z5016,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1770,Z6426,Z1770,Z1770⟩,⟨(R u120 Z2914 120),Z7164,(R u120 Z2914 120),(R u120 Z2914 120)⟩,(R Z3974 u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4247,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1082,Z5241,Z1082,Z1082⟩,⟨(R Z2131 u107 107),Z6797,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3351,Z7508,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z324 71),Z4732,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R Z5596 u100 100),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨(R u62 (R u38 Z2356 38) 62),Z6894,(R u62 (R u38 Z2356 38) 62),(R u62 (R u38 Z2356 38) 62)⟩,⟨Z3563,Z7667,Z3563,Z3563⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4877 u76 76),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R Z1603 u93 93),(R Z5810 u107 107),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R u116 Z2643 116),Z7082,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3775,Z7791,Z3775,Z3775⟩⟩,⟨⟨(R u112 (R u80 Z800 80) 112),Z5056,(R u112 (R u80 Z800 80) 112),(R u112 (R u80 Z800 80) 112)⟩,⟨Z1820,(R Z6558 u28 28),Z1820,Z1820⟩,⟨(R u121 Z2963 121),(R Z7217 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4019 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4431,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1116,(R Z5277 u107 107),Z1116,Z1116⟩,⟨Z2186,Z6822,Z2186,Z2186⟩,⟨Z3388,Z7534,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4758 u76 76) u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1378,Z5641,Z1378,Z1378⟩,⟨(R Z2425 u48 48),Z6925,(R Z2425 u48 48),(R Z2425 u48 48)⟩,⟨Z3609,Z7705,Z3609,Z3609⟩⟩,⟨⟨(R u29 Z611 29),(R Z4916 u84 84),(R u29 Z611 29),(R u29 Z611 29)⟩,⟨Z1659,(R Z5990 u28 28),Z1659,Z1659⟩,⟨(R u117 Z2761 117),Z7107,(R u117 Z2761 117),(R u117 Z2761 117)⟩,⟨Z3837,Z7845,Z3837,Z3837⟩⟩,⟨⟨(R u65 Z856 65),(R Z5096 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u38 Z1925 38),Z6717,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u121 Z3045 121),(R Z7249 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩,Z4082⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4132 u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z922,(R Z5151 u84 84),Z922,Z922⟩,⟨(R u7 Z1996 7),Z6743,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3209 126),(R Z7322 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4560,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1163 71),(R Z5444 u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2262,Z6852,Z2262,Z2262⟩,⟨Z3454,(R Z7589 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R u65 Z427 65),(R Z4807 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u29 Z1461 29),(R Z5693 u100 100),(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨Z2507,(R Z6992 u28 28),Z2507,Z2507⟩,⟨Z3672,(R Z7742 u28 28),Z3672,Z3672⟩⟩,⟨⟨(R u80 Z682 80),Z4985,(R u80 Z682 80),(R u80 Z682 80)⟩,⟨(R u38 Z1729 38),Z6210,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u120 (R u117 Z2855 117) 120),Z7147,(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4196,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z982,(R Z5185 u84 84),Z982,Z982⟩,⟨(R u120 (R u112 Z2076 112) 120),Z6761,(R u120 (R u112 Z2076 112) 120),(R u120 (R u112 Z2076 112) 120)⟩,⟨Z3317,Z7379,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z304 7),(R Z4619 u107 107),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1205 u56 56),(R Z5480 u107 107),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2325,Z6875,Z2325,Z2325⟩,⟨Z3517,Z7618,Z3517,Z3517⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4848 u76 76) u100 100),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u29 Z1565 29),Z5778,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u116 Z2589 116),Z7037,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3722,Z7769,Z3722,Z3722⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z5023 u107 107),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1779,(R Z6454 u28 28),Z1779,Z1779⟩,⟨(R u57 Z2940 57),(R Z7178 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z3980 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4324 u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1092,(R (R Z5249 u100 100) u107 107),Z1092,Z1092⟩,⟨(R Z2159 u58 58),Z6801,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨Z3357,Z7516,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4739 u76 76) u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1341,Z5612,Z1341,Z1341⟩,⟨(R u62 (R u38 Z2368 38) 62),Z6898,(R u62 (R u38 Z2368 38) 62),(R u62 (R u38 Z2368 38) 62)⟩,⟨Z3569,Z7675,Z3569,Z3569⟩⟩,⟨⟨Z548,(R Z4892 u76 76),Z548,Z548⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5827,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2647 116),Z7087,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3782,Z7802,Z3782,Z3782⟩⟩,⟨⟨(R u1 Z814 1),(R Z5063 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1827,Z6602,Z1827,Z1827⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7222,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4031 u76 76)⟩⟩,⟨⟨⟨Z156,Z4440,Z156,Z156⟩,⟨(R Z1126 u118 118),(R Z5284 u107 107),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2196,Z6831,Z2196,Z2196⟩,⟨Z3415,Z7542,Z3415,Z3415⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4763 u76 76) u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1385,Z5652,Z1385,Z1385⟩,⟨(R u112 Z2431 112),Z6948,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3615,Z7713,Z3615,Z3615⟩⟩,⟨⟨Z632,(R Z4925 u100 100),Z632,Z632⟩,⟨Z1680,Z6010,Z1680,Z1680⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z7121,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,Z3854⟩,⟨⟨Z877,(R Z5117 u84 84),Z877,Z877⟩,⟨(R u38 Z1937 38),(R Z6721 u28 28),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u121 Z3057 121),(R Z7253 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩,(R Z4087 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4154 u84 84) u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z940,(R (R Z5157 u84 84) u107 107),Z940,Z940⟩,⟨(R u71 Z2012 71),Z6748,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7329,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4571,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1171 71),(R Z5452 u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u112 Z2280 112),Z6858,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3491,(R Z7593 u28 28),Z3491,Z3491⟩⟩,⟨⟨Z436,(R (R Z4829 u76 76) u107 107),Z436,Z436⟩,⟨(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),(R Z5701 u100 100),(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6996 u28 28),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3679,(R Z7748 u28 28),Z3679,Z3679⟩⟩,⟨⟨(R u80 Z691 80),(R (R Z4993 u100 100) u107 107),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z6254 u28 28),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u117 Z2862 117),Z7153,(R u117 Z2862 117),(R u117 Z2862 117)⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4218 u107 107),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1046 u53 53),Z5212,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u57 Z2091 57),Z6772,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3322,Z7387,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z314 7),Z4644,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u120 Z1217 120),Z5501,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2339,Z6885,Z2339,Z2339⟩,⟨Z3525,Z7627,Z3525,Z3525⟩⟩,⟨⟨Z499,(R Z4863 u76 76),Z499,Z499⟩,⟨Z1586,(R Z5790 u107 107),Z1586,Z1586⟩,⟨Z2613,Z7044,Z2613,Z2613⟩,⟨Z3735,Z7777,Z3735,Z3735⟩⟩,⟨⟨(R u71 Z745 71),Z5030,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1790,Z6510,Z1790,Z1790⟩,⟨(R u121 Z2951 121),Z7203,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z3992 u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4336 u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1103,(R Z5256 u100 100),Z1103,Z1103⟩,⟨Z2164,Z6809,Z2164,Z2164⟩,⟨Z3375,(R Z7523 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u71 Z332 71),(R Z4745 u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1365 u25 25) u28 28),(R Z5619 u107 107),(R (R Z1365 u25 25) u28 28),(R (R Z1365 u25 25) u28 28)⟩,⟨(R u126 (R u112 Z2386 112) 126),Z6905,(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,⟨Z3575,(R Z7690 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R (R Z567 u16 16) u28 28),(R Z4904 u84 84),(R (R Z567 u16 16) u28 28),(R (R Z567 u16 16) u28 28)⟩,⟨Z1637,Z5855,Z1637,Z1637⟩,⟨Z2665,Z7096,Z2665,Z2665⟩,⟨Z3821,Z7814,Z3821,Z3821⟩⟩,⟨⟨(R u65 Z840 65),(R Z5068 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1836,Z6634,Z1836,Z1836⟩,⟨(R u57 Z3021 57),Z7232,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4052 u84 84)⟩⟩,⟨⟨⟨Z162,(R (R Z4478 u100 100) u107 107),Z162,Z162⟩,⟨(R u7 Z1132 7),Z5298,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2212,(R Z6839 u28 28),Z2212,Z2212⟩,⟨Z3427,Z7556,Z3427,Z3427⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R Z4772 u76 76) u100 100),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1389,(R Z5667 u100 100),Z1389,Z1389⟩,⟨(R Z2453 u107 107),Z6953,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3627,Z7719,Z3627,Z3627⟩⟩,⟨⟨(R Z650 u93 93),Z4935,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u65 Z1695 65),Z6046,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u62 Z2790 62),(R Z7128 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3861⟩,⟨⟨(R u26 Z884 26),(R Z5122 u84 84),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R u38 Z1946 38),Z6726,(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z7262,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,Z4099⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4116,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5130 u84 84) u100 100),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u7 Z1984 7),Z6736,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u116 Z3106 116),Z7272,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R Z4495 u100 100),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1143 7),Z5312,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2246,(R Z6844 u28 28),Z2246,Z2246⟩,⟨Z3439,Z7572,Z3439,Z3439⟩⟩,⟨⟨(R u1 Z392 1),(R Z4779 u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1427,(R (R Z5675 u100 100) u107 107),Z1427,Z1427⟩,⟨(R u112 (R u80 Z2487 80) 112),(R Z6972 u28 28),(R u112 (R u80 Z2487 80) 112),(R u112 (R u80 Z2487 80) 112)⟩,⟨Z3649,(R Z7733 u28 28),Z3649,Z3649⟩⟩,⟨⟨(R (R Z675 u16 16) u30 30),(R Z4957 u107 107),(R (R Z675 u16 16) u30 30),(R (R Z675 u16 16) u30 30)⟩,⟨(R u65 Z1704 65),Z6138,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2848 u53 53) u56 56),(R Z7133 u28 28),(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4168 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z966 u84 84),(R Z5166 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2021 71),(R Z6754 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3255,(R Z7357 u28 28),Z3255,Z3255⟩⟩,⟨⟨Z268,(R Z4590 u107 107),Z268,Z268⟩,⟨Z1182,Z5468,Z1182,Z1182⟩,⟨Z2310,Z6865,Z2310,Z2310⟩,⟨Z3503,Z7601,Z3503,Z3503⟩⟩,⟨⟨(R u26 Z459 26),(R Z4837 u76 76),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨Z1553,(R Z5759 u107 107),Z1553,Z1553⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7017,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3708,(R Z7754 u28 28),Z3708,Z3708⟩⟩,⟨⟨(R u7 Z716 7),(R Z5012 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1765,(R Z6410 u28 28),Z1765,Z1765⟩,⟨Z2869,Z7159,Z2869,Z2869⟩,Z3915⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4231,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1077,Z5237,Z1077,Z1077⟩,⟨(R u121 Z2119 121),Z6794,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3337,(R Z7502 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u71 Z320 71),Z4688,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1276 121),(R Z5590 u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2347 u125 125),(R Z6891 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3546,Z7654,Z3546,Z3546⟩⟩,⟨⟨Z519,(R (R Z4871 u76 76) u107 107),Z519,Z519⟩,⟨(R Z1600 u93 93),(R Z5805 u107 107),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R Z2637 u52 52),Z7055,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3756,Z7784,Z3756,Z3756⟩⟩,⟨⟨(R u112 (R u80 Z788 80) 112),Z5046,(R u112 (R u80 Z788 80) 112),(R u112 (R u80 Z788 80) 112)⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z6546 u28 28),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u121 Z2957 121),Z7210,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4012 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4364,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1110,Z5272,Z1110,Z1110⟩,⟨Z2180,Z6814,Z2180,Z2180⟩,⟨Z3384,(R Z7530 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4753 u76 76) u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1375,Z5627,Z1375,Z1375⟩,⟨Z2413,Z6912,Z2413,Z2413⟩,⟨Z3594,Z7698,Z3594,Z3594⟩⟩,⟨⟨Z599,(R (R Z4912 u84 84) u107 107),Z599,Z599⟩,⟨(R u80 Z1646 80),Z5958,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),Z7101,(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩,⟨Z3830,Z7833,Z3830,Z3830⟩⟩,⟨⟨(R u65 Z851 65),(R Z5092 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u117 Z1911 117),Z6674,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u57 Z3032 57),Z7243,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4074 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4124 u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5137 u84 84) u100 100),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1992 7),Z6740,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),Z7279,(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),(R Z4554 u107 107),(R (R (R Z193 u76 76) u84 84) u100 100),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨(R u7 Z1149 7),Z5437,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2256,Z6849,Z2256,Z2256⟩,⟨Z3446,Z7582,Z3446,Z3446⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4801 u76 76) u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5682 u100 100),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u112 (R u80 Z2495 80) 112),Z6986,(R u112 (R u80 Z2495 80) 112),(R u112 (R u80 Z2495 80) 112)⟩,⟨Z3656,(R Z7737 u28 28),Z3656,Z3656⟩⟩,⟨⟨(R u80 Z679 80),Z4965,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u38 Z1723 38),(R Z6194 u28 28),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u120 (R u117 Z2852 117) 120),Z7141,(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4182 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z971,(R Z5178 u84 84),Z971,Z971⟩,⟨(R u38 Z2031 38),Z6758,(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R (R Z3259 u125 125) u128 128),Z7371,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4603 u107 107),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1193,(R Z5475 u107 107),Z1193,Z1193⟩,⟨(R Z2320 u61 61),Z6870,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3509,Z7613,Z3509,Z3509⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4843 u76 76) u100 100),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1560,Z5766,Z1560,Z1560⟩,⟨(R (R Z2584 u52 52) u58 58),Z7024,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3715,(R Z7760 u28 28),Z3715,Z3715⟩⟩,⟨⟨(R u7 Z723 7),Z5019,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1771,Z6430,Z1771,Z1771⟩,⟨(R u120 (R u116 Z2923 116) 120),Z7167,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩,(R Z3975 u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4248,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1083,Z5242,Z1083,Z1083⟩,⟨Z2136,Z6798,Z2136,Z2136⟩,⟨Z3352,(R Z7512 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4733 u76 76) u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R Z5597 u100 100),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨(R u62 Z2358 62),Z6895,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3564,Z7669,Z3564,Z3564⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4878 u76 76),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1604,(R Z5816 u107 107),Z1604,Z1604⟩,⟨(R u116 Z2644 116),Z7083,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3776,Z7798,Z3776,Z3776⟩⟩,⟨⟨(R u112 (R u80 Z804 80) 112),(R Z5058 u84 84),(R u112 (R u80 Z804 80) 112),(R u112 (R u80 Z804 80) 112)⟩,⟨Z1822,(R Z6566 u28 28),Z1822,Z1822⟩,⟨(R (R u121 Z2964 121) u125 125),Z7219,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,(R Z4020 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4432,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1119,(R Z5279 u107 107),Z1119,Z1119⟩,⟨Z2187,Z6823,Z2187,Z2187⟩,⟨Z3390,Z7535,Z3390,Z3390⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4759 u76 76) u84 84) u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1379,Z5642,Z1379,Z1379⟩,⟨(R Z2426 u48 48),Z6926,(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨Z3611,Z7706,Z3611,Z3611⟩⟩,⟨⟨(R u29 Z615 29),(R Z4919 u84 84),(R u29 Z615 29),(R u29 Z615 29)⟩,⟨(R u1 Z1663 1),Z5998,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u117 Z2764 117),Z7112,(R u117 Z2764 117),(R u117 Z2764 117)⟩,Z3839⟩,⟨⟨Z864,(R Z5097 u84 84),Z864,Z864⟩,⟨(R u38 Z1928 38),Z6718,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u121 Z3046 121),(R Z7250 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4083⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4142 u84 84) u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z926,(R Z5152 u84 84),Z926,Z926⟩,⟨(R u7 Z1997 7),Z6744,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),Z7325,(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4567,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1165 71),(R (R Z5445 u100 100) u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2264 u48 48),Z6853,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3456,(R Z7590 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R u65 Z428 65),(R Z4812 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),(R Z5696 u100 100),(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61)⟩,⟨(R u57 Z2509 57),(R Z6993 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3674,(R Z7743 u28 28),Z3674,Z3674⟩⟩,⟨⟨Z684,Z4989,Z684,Z684⟩,⟨Z1746,Z6214,Z1746,Z1746⟩,⟨(R u120 Z2856 120),Z7148,(R u120 Z2856 120),(R u120 Z2856 120)⟩,Z3880⟩⟩,⟨⟨⟨Z35,(R Z4206 u100 100),Z35,Z35⟩,⟨(R (R Z994 u28 28) u52 52),(R Z5186 u84 84),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z2083,Z6766,Z2083,Z2083⟩,⟨Z3318,Z7383,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z305 7),(R Z4620 u107 107),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1206 u56 56),Z5482,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2332,Z6878,Z2332,Z2332⟩,⟨Z3519,Z7619,Z3519,Z3519⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4859 u76 76) u107 107),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u29 Z1566 29),Z5781,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u116 Z2590 116),Z7040,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3725,Z7770,Z3725,Z3725⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z5024 u107 107),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1782,Z6462,Z1782,Z1782⟩,⟨(R u57 Z2945 57),Z7181,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z3982 u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4330,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1098 u30 30),(R Z5250 u100 100),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z2160 u58 58),Z6802,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3359,Z7517,Z3359,Z3359⟩⟩,⟨⟨(R u71 Z329 71),(R Z4741 u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1358,Z5615,Z1358,Z1358⟩,⟨(R u126 (R u112 Z2377 112) 126),Z6900,(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,⟨Z3570,Z7677,Z3570,Z3570⟩⟩,⟨⟨Z550,(R Z4893 u76 76),Z550,Z550⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z5830,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2649 116),Z7088,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3783,Z7808,Z3783,Z3783⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5064 u84 84) u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1829,Z6610,Z1829,Z1829⟩,⟨Z3018,Z7223,Z3018,Z3018⟩,(R Z4032 u76 76)⟩⟩,⟨⟨⟨Z158,Z4451,Z158,Z158⟩,⟨(R Z1127 u118 118),Z5286,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2198,Z6832,Z2198,Z2198⟩,⟨Z3422,Z7547,Z3422,Z3422⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R (R Z4766 u76 76) u84 84),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1386,(R (R Z5663 u100 100) u107 107),Z1386,Z1386⟩,⟨(R u112 Z2435 112),(R Z6949 u28 28),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3616,Z7714,Z3616,Z3616⟩⟩,⟨⟨(R Z646 u93 93),Z4927,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u65 Z1689 65),Z6014,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z7122,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩,Z3858⟩,⟨⟨(R u26 Z878 26),(R (R Z5118 u84 84) u107 107),(R u26 Z878 26),(R u26 Z878 26)⟩,⟨(R u38 Z1939 38),Z6723,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u121 Z3059 121),Z7258,(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4088 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4155 u84 84) u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z941,(R (R Z5159 u84 84) u107 107),Z941,Z941⟩,⟨(R u71 Z2013 71),Z6750,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7333 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4583,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1172 71),(R Z5453 u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),Z6859,(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,⟨Z3495,(R Z7594 u28 28),Z3495,Z3495⟩⟩,⟨⟨Z440,(R Z4830 u76 76),Z440,Z440⟩,⟨(R u126 Z1541 126),(R Z5707 u100 100),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u121 Z2541 121),(R Z6997 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3689,(R Z7749 u28 28),Z3689,Z3689⟩⟩,⟨⟨(R u80 Z692 80),(R Z4994 u100 100),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨(R (R Z1761 u100 100) u102 102),Z6270,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u117 Z2863 117),Z7154,(R u117 Z2863 117),(R u117 Z2863 117)⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4219 u107 107),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u117 Z1053 117),(R Z5213 u107 107),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u57 Z2095 57),Z6773,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3325,(R Z7491 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u7 Z315 7),Z4647,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u120 Z1223 120),Z5502,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R Z2342 u125 125),Z6887,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3527,(R Z7633 u28 28),Z3527,Z3527⟩⟩,⟨⟨Z500,(R Z4866 u76 76),Z500,Z500⟩,⟨Z1588,(R Z5791 u107 107),Z1588,Z1588⟩,⟨Z2626,Z7045,Z2626,Z2626⟩,⟨Z3737,Z7778,Z3737,Z3737⟩⟩,⟨⟨(R u71 Z746 71),Z5031,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1791,Z6518,Z1791,Z1791⟩,⟨(R u121 Z2952 121),Z7204,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R Z4002 u76 76) u100 100)⟩⟩,⟨⟨⟨Z88,Z4340,Z88,Z88⟩,⟨Z1104,(R Z5257 u100 100),Z1104,Z1104⟩,⟨Z2171,Z6810,Z2171,Z2171⟩,⟨Z3376,(R Z7524 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u71 Z333 71),(R Z4746 u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1369,(R Z5620 u107 107),Z1369,Z1369⟩,⟨(R u126 (R u112 Z2390 112) 126),Z6906,(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,⟨Z3579,(R Z7691 u28 28),Z3579,Z3579⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R Z4906 u84 84),(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨(R u80 Z1638 80),Z5856,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z7097 u28 28),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3822,Z7823,Z3822,Z3822⟩⟩,⟨⟨(R u65 Z843 65),(R Z5071 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1839 u52 52),Z6638,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u57 Z3022 57),Z7234,(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4055⟩⟩,⟨⟨⟨Z163,(R (R Z4480 u100 100) u107 107),Z163,Z163⟩,⟨(R u7 Z1135 7),Z5301,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2213,(R Z6840 u28 28),Z2213,Z2213⟩,⟨Z3428,Z7557,Z3428,Z3428⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z4774 u76 76),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1390,(R Z5670 u100 100),Z1390,Z1390⟩,⟨(R u112 Z2481 112),Z6955,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3642,Z7720,Z3642,Z3642⟩⟩,⟨⟨(R Z651 u93 93),Z4936,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u65 Z1698 65),(R Z6062 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u62 (R u38 Z2792 38) 62),(R Z7129 u28 28),(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩,Z3862⟩,⟨⟨Z887,(R Z5125 u84 84),Z887,Z887⟩,⟨(R u38 Z1948 38),Z6727,(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7265,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,Z4100⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4119,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z913 u84 84),(R (R Z5132 u84 84) u100 100),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u7 Z1986 7),Z6737,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u116 Z3117 116),Z7273,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R Z4506 u100 100),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u7 Z1145 7),(R Z5431 u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2250,(R Z6845 u28 28),Z2250,Z2250⟩,⟨Z3441,Z7574,Z3441,Z3441⟩⟩,⟨⟨(R u1 Z398 1),(R Z4782 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5678 u100 100) u107 107),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u112 (R u80 Z2489 80) 112),Z6976,(R u112 (R u80 Z2489 80) 112),(R u112 (R u80 Z2489 80) 112)⟩,⟨Z3651,(R Z7734 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R (R Z676 u16 16) u30 30),Z4960,(R (R Z676 u16 16) u30 30),(R (R Z676 u16 16) u30 30)⟩,⟨Z1712,Z6146,Z1712,Z1712⟩,⟨(R (R Z2849 u53 53) u56 56),(R Z7134 u28 28),(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4170 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z967 u84 84),(R Z5167 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2022 71),Z6755,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3256,(R Z7358 u28 28),Z3256,Z3256⟩⟩,⟨⟨Z290,(R Z4592 u107 107),Z290,Z290⟩,⟨Z1183,Z5471,Z1183,Z1183⟩,⟨(R Z2316 u61 61),Z6866,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3505,Z7605,Z3505,Z3505⟩⟩,⟨⟨Z462,(R (R Z4839 u76 76) u100 100),Z462,Z462⟩,⟨(R u29 Z1554 29),(R Z5760 u107 107),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2560,Z7018,Z2560,Z2560⟩,⟨Z3710,(R Z7756 u28 28),Z3710,Z3710⟩⟩,⟨⟨(R u7 Z719 7),Z5013,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1766,Z6418,Z1766,Z1766⟩,⟨(R u120 (R u116 Z2910 116) 120),Z7160,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩,(R Z3939 u107 107)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4232,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1079,(R Z5238 u107 107),Z1079,Z1079⟩,⟨(R u121 Z2126 121),Z6795,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3339,Z7505,Z3339,Z3339⟩⟩,⟨⟨(R u71 Z321 71),Z4703,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1277 121),(R Z5592 u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2348,Z6892,Z2348,Z2348⟩,⟨Z3547,Z7656,Z3547,Z3547⟩⟩,⟨⟨Z531,(R (R Z4874 u76 76) u107 107),Z531,Z531⟩,⟨(R Z1601 u93 93),(R Z5806 u107 107),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨(R u116 Z2640 116),Z7061,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3757,Z7786,Z3757,Z3757⟩⟩,⟨⟨(R u112 (R u80 Z794 80) 112),Z5049,(R u112 (R u80 Z794 80) 112),(R u112 (R u80 Z794 80) 112)⟩,⟨(R Z1817 u107 107),(R Z6550 u28 28),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u121 Z2961 121),Z7211,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4014 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4366,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1113,Z5275,Z1113,Z1113⟩,⟨Z2183,Z6815,Z2183,Z2183⟩,⟨Z3385,Z7531,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4755 u76 76) u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1376,Z5631,Z1376,Z1376⟩,⟨Z2415,Z6913,Z2415,Z2415⟩,⟨Z3595,Z7699,Z3595,Z3595⟩⟩,⟨⟨(R u29 Z602 29),(R Z4913 u84 84),(R u29 Z602 29),(R u29 Z602 29)⟩,⟨(R u80 Z1649 80),Z5974,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u117 Z2757 117),Z7102,(R u117 Z2757 117),(R u117 Z2757 117)⟩,⟨Z3833,Z7837,Z3833,Z3833⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5093 u84 84) u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u117 Z1914 117),Z6686,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u57 Z3033 57),Z7244,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4075 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4130 u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z917,(R (R Z5148 u84 84) u107 107),Z917,Z917⟩,⟨(R u7 Z1993 7),Z6741,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3205 126),Z7283,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z194,(R Z4556 u107 107),Z194,Z194⟩,⟨(R u71 Z1158 71),Z5438,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2257,Z6850,Z2257,Z2257⟩,⟨Z3447,Z7584,Z3447,Z3447⟩⟩,⟨⟨(R u65 Z422 65),(R Z4803 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5685 u100 100),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u112 (R u80 Z2498 80) 112),Z6987,(R u112 (R u80 Z2498 80) 112),(R u112 (R u80 Z2498 80) 112)⟩,⟨Z3663,(R Z7740 u28 28),Z3663,Z3663⟩⟩,⟨⟨(R u80 Z680 80),Z4981,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u38 Z1724 38),Z6202,(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R u120 (R u117 Z2853 117) 120),Z7145,(R u120 (R u117 Z2853 117) 120),(R u120 (R u117 Z2853 117) 120)⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4183 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z973,(R Z5181 u84 84),Z973,Z973⟩,⟨(R (R Z2055 u48 48) u56 56),Z6759,(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨(R (R Z3260 u125 125) u128 128),Z7377,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4614 u107 107),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1196,(R Z5476 u107 107),Z1196,Z1196⟩,⟨(R Z2321 u61 61),Z6871,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3510,Z7614,Z3510,Z3510⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4844 u76 76) u100 100),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1563,Z5774,Z1563,Z1563⟩,⟨(R Z2585 u58 58),Z7026,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3716,(R Z7762 u28 28),Z3716,Z3716⟩⟩,⟨⟨(R u7 Z725 7),Z5020,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1773,Z6434,Z1773,Z1773⟩,⟨(R (R u120 (R Z2928 u118 118) 120) u128 128),Z7174,(R (R u120 (R Z2928 u118 118) 120) u128 128),(R (R u120 (R Z2928 u118 118) 120) u128 128)⟩,(R Z3976 u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4251,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1086,Z5245,Z1086,Z1086⟩,⟨Z2151,Z6799,Z2151,Z2151⟩,⟨Z3353,Z7514,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z326 71),(R Z4734 u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R Z5608 u107 107),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58)⟩,⟨(R u62 (R u38 Z2365 38) 62),Z6896,(R u62 (R u38 Z2365 38) 62),(R u62 (R u38 Z2365 38) 62)⟩,⟨Z3566,Z7673,Z3566,Z3566⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z4882 u76 76),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R Z1605 u93 93),Z5823,(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R u116 Z2645 116),Z7084,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3778,Z7799,Z3778,Z3778⟩⟩,⟨⟨(R u80 (R Z805 u76 76) 80),(R Z5060 u84 84),(R u80 (R Z805 u76 76) 80),(R u80 (R Z805 u76 76) 80)⟩,⟨Z1823,Z6578,Z1823,Z1823⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7220,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4027 u76 76)⟩⟩,⟨⟨⟨Z141,(R Z4435 u107 107),Z141,Z141⟩,⟨(R Z1124 u118 118),(R Z5280 u107 107),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2188,Z6825,Z2188,Z2188⟩,⟨Z3412,Z7539,Z3412,Z3412⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R Z4760 u76 76) u84 84),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1381,Z5645,Z1381,Z1381⟩,⟨Z2427,Z6946,Z2427,Z2427⟩,⟨Z3613,Z7708,Z3613,Z3613⟩⟩,⟨⟨Z621,(R Z4920 u84 84),Z621,Z621⟩,⟨(R u1 Z1666 1),Z6002,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z7114,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩,Z3840⟩,⟨⟨(R u26 Z866 26),(R Z5101 u84 84),(R u26 Z866 26),(R u26 Z866 26)⟩,⟨(R u38 Z1930 38),Z6719,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u121 Z3048 121),(R Z7251 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4150 u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z935,(R Z5155 u84 84),Z935,Z935⟩,⟨(R u71 Z2007 71),Z6745,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3211,Z7326,Z3211,Z3211⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4568,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1167 71),(R Z5448 u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2266,Z6856,Z2266,Z2266⟩,⟨Z3458,(R Z7591 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4826 u76 76) u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),(R Z5697 u100 100),(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61)⟩,⟨(R u57 Z2521 57),(R Z6994 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3675,(R Z7744 u28 28),Z3675,Z3675⟩⟩,⟨⟨(R u80 Z689 80),Z4990,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1758,Z6218,Z1758,Z1758⟩,⟨(R u120 Z2859 120),Z7149,(R u120 Z2859 120),(R u120 Z2859 120)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4215,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5192 u84 84),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u57 Z2086 57),Z6770,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3319,Z7384,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z306 7),Z4627,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1207 u56 56),Z5497,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2334,Z6880,Z2334,Z2334⟩,⟨Z3521,Z7622,Z3521,Z3521⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4860 u76 76),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u29 Z1569 29),Z5782,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u116 Z2602 116),Z7041,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3729,Z7772,Z3729,Z3729⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z5027 u107 107),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1787,Z6490,Z1787,Z1787⟩,⟨(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),Z7182,(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61)⟩,(R Z3983 u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4332,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1101 u30 30),(R Z5252 u100 100),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z2161 u58 58),Z6803,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨Z3372,Z7518,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4742 u76 76) u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1363 u25 25) u28 28),Z5616,(R (R Z1363 u25 25) u28 28),(R (R Z1363 u25 25) u28 28)⟩,⟨(R u126 Z2380 126),Z6903,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3572,(R Z7688 u28 28),Z3572,Z3572⟩⟩,⟨⟨Z555,(R Z4896 u76 76),Z555,Z555⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z5831,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2651,Z7089,Z2651,Z2651⟩,⟨Z3784,Z7809,Z3784,Z3784⟩⟩,⟨⟨(R u1 Z823 1),(R Z5065 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1831,Z6614,Z1831,Z1831⟩,⟨(R u57 Z3019 57),Z7227,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4042 u76 76)⟩⟩,⟨⟨⟨Z159,Z4463,Z159,Z159⟩,⟨(R Z1128 u118 118),Z5287,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2207,Z6833,Z2207,Z2207⟩,⟨Z3424,Z7548,Z3424,Z3424⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4767 u76 76) u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1387,(R Z5664 u100 100),Z1387,Z1387⟩,⟨(R u112 Z2437 112),Z6950,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3619,Z7715,Z3619,Z3619⟩⟩,⟨⟨Z647,(R Z4928 u107 107),Z647,Z647⟩,⟨(R u65 Z1692 65),Z6018,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R u117 Z2771 117) u125 125),Z7123,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,Z3859⟩,⟨⟨(R u26 Z879 26),(R Z5119 u84 84),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R u38 Z1940 38),Z6724,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R Z3069 u107 107),Z7259,(R Z3069 u107 107),(R Z3069 u107 107)⟩,Z4091⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4159 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z942,(R (R Z5160 u84 84) u107 107),Z942,Z942⟩,⟨(R u71 Z2016 71),Z6751,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7337,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4584,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1174 71),(R Z5464 u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2295,Z6860,Z2295,Z2295⟩,⟨Z3498,(R Z7596 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u26 Z452 26),(R Z4832 u76 76),(R u26 Z452 26),(R u26 Z452 26)⟩,⟨(R u126 Z1542 126),(R Z5753 u107 107),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u121 Z2542 121),Z7001,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3691,(R Z7750 u28 28),Z3691,Z3691⟩⟩,⟨⟨(R u80 Z693 80),(R Z4996 u100 100),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R Z1762 u100 100),(R Z6362 u28 28),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u117 Z2864 117),Z7155,(R u117 Z2864 117),(R u117 Z2864 117)⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4220 u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u117 Z1056 117),Z5216,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u57 Z2100 57),Z6774,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3326,Z7494,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z317 7),Z4648,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u120 Z1224 120),Z5508,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z2344 u125 125),Z6888,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3530,Z7637,Z3530,Z3530⟩⟩,⟨⟨Z503,(R Z4867 u76 76),Z503,Z503⟩,⟨Z1589,(R Z5794 u107 107),Z1589,Z1589⟩,⟨Z2629,Z7046,Z2629,Z2629⟩,⟨Z3739,Z7779,Z3739,Z3739⟩⟩,⟨⟨(R u71 Z748 71),Z5034,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z6534 u28 28),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u121 Z2953 121),(R Z7205 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R Z4003 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4348,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1105,(R Z5268 u107 107),Z1105,Z1105⟩,⟨Z2173,Z6811,Z2173,Z2173⟩,⟨Z3378,(R Z7525 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z334,(R Z4749 u76 76),Z334,Z334⟩,⟨Z1372,(R Z5623 u107 107),Z1372,Z1372⟩,⟨(R u126 Z2393 126),Z6909,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3589,(R Z7692 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R Z570 u28 28),(R Z4908 u84 84),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R u80 Z1640 80),Z5862,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u116 Z2694 116),Z7098,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3823,Z7824,Z3823,Z3823⟩⟩,⟨⟨(R u65 Z845 65),(R Z5072 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1842 u52 52),Z6642,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u57 Z3029 57),(R Z7238 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4056⟩⟩,⟨⟨⟨Z164,(R Z4490 u100 100),Z164,Z164⟩,⟨(R u7 Z1137 7),Z5302,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2242,(R Z6841 u28 28),Z2242,Z2242⟩,⟨Z3430,Z7561,Z3430,Z3430⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4775 u76 76) u107 107),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1391,(R Z5671 u100 100),Z1391,Z1391⟩,⟨(R u112 Z2482 112),Z6958,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3644,Z7722,Z3644,Z3644⟩⟩,⟨⟨Z652,Z4953,Z652,Z652⟩,⟨(R u65 Z1700 65),Z6070,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2825,(R Z7130 u28 28),Z2825,Z2825⟩,Z3863⟩,⟨⟨Z897,(R Z5126 u84 84),Z897,Z897⟩,⟨(R u38 Z1949 38),Z6731,(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7266,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,Z4103⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32217 ok32217)
