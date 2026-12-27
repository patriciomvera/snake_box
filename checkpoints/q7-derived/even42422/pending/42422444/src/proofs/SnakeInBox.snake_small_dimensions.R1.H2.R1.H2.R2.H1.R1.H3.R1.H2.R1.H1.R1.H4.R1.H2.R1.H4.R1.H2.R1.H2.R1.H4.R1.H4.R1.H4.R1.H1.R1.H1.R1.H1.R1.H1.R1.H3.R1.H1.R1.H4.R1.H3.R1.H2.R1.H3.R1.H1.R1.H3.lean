import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def s39603 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3506557) (lf 792724797103849504) (lf 155653)) (node (lf 3288653861) (lf 954857686116761644) (lf 3288653861) (lf 3288653861)) (node (lf 7315529803) (lf 1130494776001740822) (lf 7315529803) (lf 7315529803)) (node (lf 69826438324303) (lf 936859778536783880) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 80999653353768227677749252) (lf 954863185621057590) (lf 828759099599880230) (lf 80999653353768227677749252)) (node (lf 12819243183) (lf 9372062982216054931510) (lf 12819243183) (lf 12819243183)) (node (lf 117112149942421) (lf 1130496976098770982) (lf 117112149942421) (lf 117112149942421)) (node (lf 206716307161176) (lf 7305703363693911605260) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 116558702747780) (lf 126450683035659) (lf 1071967774337515594) (lf 116558702747780)) (node (lf 16644571321) (lf 1117009263874228308) (lf 16644571321) (lf 16644571321)) (node (lf 12765570287405265141786) (lf 1130517868967493702) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3440925) (lf 7969741118750436147220) (lf 3440925) (lf 3440925))) (node (node (lf 4228128799) (lf 7822320292945868685340) (lf 4228128799) (lf 4228128799)) (node (lf 4899512325) (lf 137999849668616) (lf 4899512325) (lf 4899512325)) (node (lf 13134568224772871192612) (lf 999883785980035080) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3391829) (lf 7305703369191469744150) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1335443) (lf 900805696441352220) (lf 909831583300042784) (lf 1335443)) (node (lf 783720904639398026) (lf 9371972904725949218860) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6376005711) (lf 1130493676758532122) (lf 6376005711) (lf 6376005711)) (node (lf 1958065) (lf 828743704692031500) (lf 1958065) (lf 1958065))) (node (node (lf 1433739) (lf 105562176700480) (lf 7969885243834116915238) (lf 1433739)) (node (lf 11879702701) (lf 105560230543424) (lf 11879702701) (lf 11879702701)) (node (lf 7986733127) (lf 1103478677137915946) (lf 7986733127) (lf 7986733127)) (node (lf 2007261) (lf 6124994653782087483412) (lf 2007261) (lf 2007261))) (node (node (lf 5972877321) (lf 123154631311456) (lf 7674737355146901635140) (lf 5972877321)) (node (lf 8523341871) (lf 9372062998708729348180) (lf 8523341871) (lf 8523341871)) (node (lf 6510338139) (lf 76967961526280) (lf 6510338139) (lf 6510338139)) (node (lf 3309867) (lf 999900282278887444) (lf 3309867) (lf 3309867))) (node (node (lf 4362346527) (lf 1026906483659063324) (lf 4362346527) (lf 4362346527)) (node (lf 6912811079) (lf 138002668584968) (lf 6912811079) (lf 6912811079)) (node (lf 15504007367) (lf 909817289648668680) (lf 15504007367) (lf 15504007367)) (node (lf 3162463) (lf 7969876227838769135638) (lf 3162463) (lf 3162463)))) (node (node (node (lf 11074117765) (lf 85771235967004) (lf 999917870841004064) (lf 11074117765)) (node (lf 103915728511147) (lf 8265042165009354391606) (lf 103915728511147) (lf 103915728511147)) (node (lf 16040714439) (lf 137999849668640) (lf 16040714439) (lf 16040714439)) (node (lf 2023651) (lf 6493947545257412608012) (lf 2023651) (lf 2023651))) (node (node (lf 3288604689) (lf 1008916277022687304) (lf 8191327239711350259754) (lf 3288604689)) (node (lf 65425170161687) (lf 954873078205808712) (lf 65425170161687) (lf 65425170161687)) (node (lf 729161) (lf 1130512369932877872) (lf 729161) (lf 729161)) (node (lf 140204310257855) (lf 7231817312605183361044) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 711654513434574986) (lf 1117019160754192486) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 35738356162593) (lf 8486529217773582450784) (lf 35738356162593) (lf 35738356162593)) (node (lf 1843297) (lf 101165002031112) (lf 1843297) (lf 1843297)) (node (lf 3424567) (lf 8191327227616722354196) (lf 3424567) (lf 3424567))) (node (node (lf 11476983971) (lf 9371981903129110954012) (lf 11476983971) (lf 11476983971)) (node (lf 48933166964745) (lf 134702523580428) (lf 48933166964745) (lf 48933166964745)) (node (lf 2040037) (lf 999892582073188360) (lf 2040037) (lf 2040037)) (node (lf 3457383) (lf 747682203089240090) (lf 3457383) (lf 3457383)))) (node (node (node (lf 598025) (lf 94567328858156) (lf 891813892295540772) (lf 598025)) (node (lf 8707709976289488486540) (lf 1116992771199811638) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 745555) (lf 1103475378200330276) (lf 745555) (lf 745555)) (node (lf 991351) (lf 909804095509102604) (lf 991351) (lf 991351))) (node (node (lf 14161207443) (lf 1026937269984591883) (lf 972881985465417790) (lf 14161207443)) (node (lf 105015642742935) (lf 9150593976835685220424) (lf 105015642742935) (lf 105015642742935)) (node (lf 1117015867454554312) (lf 134704671424600) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3383707) (lf 972858889278324756) (lf 3383707) (lf 3383707))) (node (node (lf 86322065875085) (lf 8412490002516081475612) (lf 86322065875085) (lf 86322065875085)) (node (lf 5033746499) (lf 1144040757645885542) (lf 5033746499) (lf 5033746499)) (node (lf 123709958062288) (lf 882787994900283400) (lf 123709958062288) (lf 123709958062288)) (node (lf 3547567) (lf 972859988789952534) (lf 3547567) (lf 3547567))) (node (node (lf 1026915284114751620) (lf 8265006130714777223212) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14564270277) (lf 1130496974890811412) (lf 14564270277) (lf 14564270277)) (node (lf 13355929156955920744490) (lf 891817184522125320) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3539315) (lf 891813891624452122) (lf 3539315) (lf 3539315))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408255) (lf 999890383049900064) (lf 77978150488493595035746308)) (node (lf 162730942447652) (lf 1035922479141044268) (lf 162730942447652) (lf 162730942447652)) (node (lf 6241738765) (lf 138001058545686) (lf 6241738765) (lf 6241738765)) (node (lf 13503584176538181550126) (lf 972891874627551240) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 702640716170477700) (lf 1008906378532012043) (lf 882806693175001126) (lf 702640716170477700)) (node (lf 16040452267) (lf 8486403099391829803072) (lf 16040452267) (lf 16040452267)) (node (lf 121510330671253) (lf 138001058676774) (lf 121510330671253) (lf 121510330671253)) (node (lf 16712130777) (lf 891813890684928012) (lf 16712130777) (lf 16712130777))) (node (node (lf 450583) (lf 136348502523994) (lf 1071975470918910040) (lf 450583)) (node (lf 172627486654490) (lf 1008922871877861460) (lf 172627486654490) (lf 172627486654490)) (node (lf 761947) (lf 1130517869235929162) (lf 761947) (lf 761947)) (node (lf 3211553) (lf 7453250299084138692628) (lf 3211553) (lf 3211553))) (node (node (lf 6375596059) (lf 8486403079600620503068) (lf 6375596059) (lf 6375596059)) (node (lf 125908377215173) (lf 138000520839176) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906676933) (lf 12348293128) (lf 15906676933) (lf 15906676933)) (node (lf 3539285) (lf 8781442895090918227990) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1089541) (lf 954848892238331932) (lf 972885277557686304) (lf 1089541)) (node (lf 1417261) (lf 1116987273641803820) (lf 1417261) (lf 1417261)) (node (lf 7449731147) (lf 138001058578458) (lf 7449731147) (lf 7449731147)) (node (lf 15906513073) (lf 7453151215494289850380) (lf 15906513073) (lf 15906513073))) (node (node (lf 1695879) (lf 1026926277217255488) (lf 828759099868315690) (lf 1695879)) (node (lf 11879686289) (lf 1008911876761583680) (lf 11879686289) (lf 11879686289)) (node (lf 12618104422856315781142) (lf 1130511270018580522) (lf 12618104422856315781142) (lf 12618104422856315781142)) (node (lf 1810621) (lf 7010438369321756573716) (lf 1810621) (lf 1810621))) (node (node (lf 5972959241) (lf 1144037459110920203) (lf 8191327254005001420868) (lf 5972959241)) (node (lf 140200686117047) (lf 1117015860944044122) (lf 140200686117047) (lf 140200686117047)) (node (lf 8523620447) (lf 792710503452475400) (lf 8523620447) (lf 8523620447)) (node (lf 3506477) (lf 7305793440084505690132) (lf 3506477) (lf 3506477))) (node (node (lf 4362346513) (lf 1144000075715526684) (lf 4362346513) (lf 4362346513)) (node (lf 127007486189767) (lf 138003608223752) (lf 127007486189767) (lf 127007486189767)) (node (lf 16577781959) (lf 765703198936973320) (lf 16577781959) (lf 16577781959)) (node (lf 3408225) (lf 7969885235038023893014) (lf 3408225) (lf 3408225)))) (node (node (node (lf 13221798021) (lf 1116978478823964700) (lf 7969741127546529169444) (lf 13221798021)) (node (lf 95119232770189) (lf 9150485880549023481910) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436465225) (lf 16845832224) (lf 5436465225) (lf 5436465225)) (node (lf 2056403) (lf 7305604284502109274124) (lf 2056403) (lf 2056403))) (node (node (lf 14026940557) (lf 1035937872303685643) (lf 891813893100847152) (lf 14026940557)) (node (lf 105015777091763) (lf 954873079279550536) (lf 105015777091763) (lf 105015777091763)) (node (lf 6510288981) (lf 1103500667773452336) (lf 6510288981) (lf 6510288981)) (node (lf 1148555360443547838) (lf 7969687075554907602964) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 86871821664394) (lf 136348502524010) (lf 86871821664394) (lf 86871821664394)) (node (lf 106115691421881) (lf 1035951066711900256) (lf 106115691421881) (lf 106115691421881)) (node (lf 53332689952801) (lf 909808493555515400) (lf 53332689952801) (lf 53332689952801)) (node (lf 3440955) (lf 828747003898052630) (lf 3440955) (lf 3440955))) (node (node (lf 15235113123) (lf 7084369473998944649260) (lf 15235113123) (lf 15235113123)) (node (lf 48933703852041) (lf 1130514566540247052) (lf 48933703852041) (lf 48933703852041)) (node (lf 136354878750920) (lf 909823886718533640) (lf 136354878750920) (lf 136354878750920)) (node (lf 3457387) (lf 882790193923620890) (lf 3457387) (lf 3457387)))) (node (node (node (lf 352267) (lf 1026915282100977708) (lf 999900283352629284) (lf 352267)) (node (lf 3288719403) (lf 1008906379203444790) (lf 3288719403) (lf 3288719403)) (node (lf 116562394103954) (lf 134702523777060) (lf 116562394103954) (lf 116562394103954)) (node (lf 8523800631) (lf 6493992581253686394892) (lf 8523800631) (lf 8523800631))) (node (node (lf 172051) (lf 116557561544788) (lf 909834889216999492) (lf 172051)) (node (lf 7010591510958326464662) (lf 9150611991234194735176) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 136354476007624) (lf 1130512370872401982) (lf 136354476007624) (lf 136354476007624)) (node (lf 3293453) (lf 828752501322055700) (lf 3293453) (lf 3293453))) (node (node (lf 121506572230797) (lf 7822239228152575868956) (lf 121506572230797) (lf 121506572230797)) (node (lf 13624713411) (lf 137998104625160) (lf 13624713411) (lf 13624713411)) (node (lf 7181475939) (lf 972859988789870600) (lf 7181475939) (lf 7181475939)) (node (lf 3408201) (lf 828752501456273430) (lf 3408201) (lf 3408201))) (node (node (lf 1368103) (lf 9150449846254446313516) (lf 1368103) (lf 1368103)) (node (lf 6107553867) (lf 1130507970007253012) (lf 6107553867) (lf 6107553867)) (node (lf 893035) (lf 999903577189629960) (lf 893035) (lf 893035)) (node (lf 3424633) (lf 7453340374375221149722) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1335429) (lf 3539327) (lf 909823886718533664) (lf 1335429)) (node (lf 1400875) (lf 8412724198492798189612) (lf 1400875) (lf 1400875)) (node (lf 12249124504285802479684) (lf 1130512368188047382) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 17114718415) (lf 1071978764487606280) (lf 17114718415) (lf 17114718415))) (node (node (lf 385055) (lf 1035927976698888203) (lf 972878685722574886) (lf 385055)) (node (lf 8781505959783715651750) (lf 8265096213702441074752) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 9003002017000365523092) (lf 1130514568285077542) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1121531563521802424) (lf 7674728317161321299980) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 100065692762246) (lf 139646433181707) (lf 7969885257028256448574) (lf 100065692762246)) (node (lf 12684992669) (lf 1026937270387376212) (lf 12684992669) (lf 12684992669)) (node (lf 6510321693) (lf 1130525566220091472) (lf 6510321693) (lf 6510321693)) (node (lf 3211559) (lf 7453277320681902964756) (lf 3211559) (lf 3211559))) (node (node (lf 10671579287) (lf 954848888949997596) (lf 10671579287) (lf 10671579287)) (node (lf 954873085387358340) (lf 138001460477960) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 9003074083391570215076) (lf 114354578259976) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3473751) (lf 936849887629803542) (lf 3473751) (lf 3473751)))) (node (node (node (lf 4630585349) (lf 1008892087498440732) (lf 972886377069330464) (lf 4630585349)) (node (lf 24741897609229) (lf 864791190053584950) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027448523) (lf 1103492969715548186) (lf 14027448523) (lf 14027448523)) (node (lf 974931) (lf 8781316788803793485836) (lf 974931) (lf 974931))) (node (node (lf 7600842271574581133446) (lf 1116998269764829248) (lf 855785095679164458) (lf 7600842271574581133446)) (node (lf 12282388627) (lf 9150611986836148224064) (lf 12282388627) (lf 12282388627)) (node (lf 6510288981) (lf 1130522265135022122) (lf 6510288981) (lf 6510288981)) (node (lf 69826975227967) (lf 7969669061156398088212) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 1269787) (lf 125351439925259) (lf 7969930297422576746566) (lf 1269787)) (node (lf 140200551833759) (lf 1117018059967332442) (lf 140200551833759) (lf 140200551833759)) (node (lf 140202833862863) (lf 972854491231649800) (lf 140202833862863) (lf 140202833862863)) (node (lf 3375413) (lf 7453376399873705295892) (lf 3375413) (lf 3375413))) (node (node (lf 2617548835) (lf 9150593952646429409308) (lf 2617548835) (lf 2617548835)) (node (lf 1035941177416278150) (lf 137998104789004) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 135805189808295) (lf 909818389160312840) (lf 135805189808295) (lf 135805189808295)) (node (lf 3375461) (lf 7969903249436533407766) (lf 3375461) (lf 3375461)))) (node (node (node (lf 188423) (lf 819749699509993516) (lf 7969759141945038684196) (lf 188423)) (node (lf 97318390243469) (lf 8412670160794827784246) (lf 97318390243469) (lf 97318390243469)) (node (lf 15101206735) (lf 138002265882656) (lf 15101206735) (lf 15101206735)) (node (lf 1728691) (lf 8781343810401557757964) (lf 1728691) (lf 1728691))) (node (node (lf 1812111379) (lf 1117002667811340360) (lf 7453340386469849055280) (lf 1812111379)) (node (lf 105015777091735) (lf 1026930672914874440) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526963769417) (lf 134702926594110) (lf 66526963769417) (lf 66526963769417)) (node (lf 3219847) (lf 765693303332274196) (lf 3219847) (lf 3219847))) (node (node (lf 51129505521691) (lf 139646433312779) (lf 51129505521691) (lf 51129505521691)) (node (lf 869299194305118384) (lf 1144037459111002208) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 12986944727638820388896) (lf 1071938082556772360) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3277119) (lf 738672804677025814) (lf 3277119) (lf 3277119))) (node (node (lf 6778363941) (lf 8264961094718503436332) (lf 6778363941) (lf 6778363941)) (node (lf 114912455614661) (lf 1103464382010146836) (lf 114912455614661) (lf 114912455614661)) (node (lf 59930564976683) (lf 107764488110088) (lf 59930564976683) (lf 59930564976683)) (node (lf 3309935) (lf 6272631660065350516762) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1400971) (lf 94565113888779) (lf 7969876235535350530084) (lf 1400971)) (node (lf 3154468903) (lf 1026920777712959542) (lf 3154468903) (lf 3154468903)) (node (lf 12544182333624451366932) (lf 1130512369127571492) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 17114800375) (lf 828753600296828940) (lf 17114800375) (lf 17114800375))) (node (node (lf 5704491029) (lf 1144030862645379156) (lf 909835988728627270) (lf 5704491029)) (node (lf 9076653869361651826838) (lf 9371981927318366765128) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 51133398212635) (lf 1130522266477199422) (lf 51133398212635) (lf 51133398212635)) (node (lf 3260687) (lf 7674584206371291693076) (lf 3260687) (lf 3260687))) (node (node (lf 990878240020267148) (lf 819740901202378780) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 14161600707) (lf 137998775795720) (lf 14161600707) (lf 14161600707)) (node (lf 15369789603) (lf 747682203089190920) (lf 15369789603) (lf 15369789603)) (node (lf 3293515) (lf 828753600967917590) (lf 3293515) (lf 3293515))) (node (node (lf 88859811120685952352403462) (lf 8265042159511796252716) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 58829979639883) (lf 1103500665894404116) (lf 58829979639883) (lf 58829979639883)) (node (lf 892973) (lf 972885277557686280) (lf 892973) (lf 892973)) (node (lf 3539321) (lf 7674755346455666966554) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1597575) (lf 774704907143184412) (lf 111063023042592) (lf 1597575)) (node (lf 7181017131) (lf 9371954890327439704108) (lf 7181017131) (lf 7181017131)) (node (lf 12249124504285802430476) (lf 1130522263792844822) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 1144045712428351662) (lf 6051198665889813790732) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1302673) (lf 1144014369970962486) (lf 7305793449980110340134) (lf 1302673)) (node (lf 3288702993) (lf 9150539929242110165056) (lf 3288702993) (lf 3288702993)) (node (lf 6376071191) (lf 1130522264866586662) (lf 6376071191) (lf 6376071191)) (node (lf 2056429) (lf 8781559983183671934988) (lf 2056429) (lf 2056429))) (node (node (lf 1543675913) (lf 1035951068658057312) (lf 8191264200311683235902) (lf 1543675913)) (node (lf 8523358271) (lf 9150621005030519259220) (lf 8523358271) (lf 8523358271)) (node (lf 15101305045) (lf 1130534363252768862) (lf 15101305045) (lf 15101305045)) (node (lf 3424553) (lf 891813891221798932) (lf 3424553) (lf 3424553))) (node (node (lf 14966579351) (lf 954848890023739420) (lf 14966579351) (lf 14966579351)) (node (lf 1026937276696404100) (lf 138001997414408) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 61029808136231) (lf 792723697592205320) (lf 61029808136231) (lf 61029808136231)) (node (lf 3440987) (lf 7453340372176197894166) (lf 3440987) (lf 3440987)))) (node (node (node (lf 2483200005) (lf 1035913685262712860) (lf 972888576092618784) (lf 2483200005)) (node (lf 11068532859376786292772) (lf 9150449851752004452406) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 13893198023) (lf 1130525562596212762) (lf 13893198023) (lf 13893198023)) (node (lf 2056437) (lf 7453160222693544607756) (lf 2056437) (lf 2056437))) (node (node (lf 3288473613) (lf 109960223211592) (lf 7674728333653995716650) (lf 3288473613)) (node (lf 20669825044) (lf 9371981922920320254016) (lf 20669825044) (lf 20669825044)) (node (lf 6510288969) (lf 138001058758704) (lf 6510288969) (lf 6510288969)) (node (lf 1720444884563640382) (lf 6272586620770541846548) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 6107160603) (lf 1144039658738401380) (lf 8781650087062056714310) (lf 6107160603)) (node (lf 1144019871287591070) (lf 1144040757645852762) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 139653010940062) (lf 738671705165299720) (lf 139653010940062) (lf 139653010940062)) (node (lf 3506485) (lf 7674755343157132083220) (lf 3506485) (lf 3506485))) (node (node (lf 11208532131) (lf 9150611967044938924060) (lf 11208532131) (lf 11208532131)) (node (lf 48933166964805) (lf 1103475376589717516) (lf 48933166964805) (lf 48933166964805)) (node (lf 15504023753) (lf 101166478606344) (lf 15504023753) (lf 15504023753)) (node (lf 3506533) (lf 8191327228716233981974) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1368199) (lf 954857684640038923) (lf 7674638258362913259556) (lf 1368199)) (node (lf 130303739076749) (lf 9371900852629469298742) (lf 130303739076749) (lf 130303739076749)) (node (lf 1008921229322158224) (lf 138003608223776) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2007253) (lf 101164465258508) (lf 2007253) (lf 2007253))) (node (node (lf 12013707411) (lf 116554273030155) (lf 8781541988576371720240) (lf 12013707411)) (node (lf 135802102669463) (lf 1144024264971337800) (lf 135802102669463) (lf 135802102669463)) (node (lf 123709622493385) (lf 134703731900490) (lf 123709622493385) (lf 123709622493385)) (node (lf 3350935) (lf 882786895388737556) (lf 3350935) (lf 3350935))) (node (node (lf 51129505521677) (lf 7379472334386467536924) (lf 51129505521677) (lf 51129505521677)) (node (lf 106115490054320) (lf 1117018059967381604) (lf 106115490054320) (lf 106115490054320)) (node (lf 123709890961617) (lf 747680004065902600) (lf 123709890961617) (lf 123709890961617)) (node (lf 3408193) (lf 101165136347158) (lf 3408193) (lf 3408193))) (node (node (lf 125905692565667) (lf 9150404810258172526636) (lf 125905692565667) (lf 125905692565667)) (node (lf 14027399367) (lf 137998641659924) (lf 14027399367) (lf 14027399367)) (node (lf 58830516477995) (lf 118759604551688) (lf 58830516477995) (lf 58830516477995)) (node (lf 3391859) (lf 7453232287984164061210) (lf 3391859) (lf 3391859)))) (node (node (node (lf 3020038157) (lf 1144008871808172043) (lf 7969930278730879074340) (lf 3020038157)) (node (lf 7449468967) (lf 9150620988537844842550) (lf 7449468967) (lf 7449468967)) (node (lf 119311307530437) (lf 1103500666968145956) (lf 119311307530437) (lf 119311307530437)) (node (lf 17114783927) (lf 7305676342096147333132) (lf 17114783927) (lf 17114783927))) (node (node (lf 954848892909928580) (lf 125353386082394) (lf 1071965575314260038) (lf 954848892909928580)) (node (lf 136352328261814) (lf 1008922871206723668) (lf 136352328261814) (lf 136352328261814)) (node (lf 12765570287955625001034) (lf 1103496271069052996) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3490073) (lf 6494001592850987663380) (lf 3490073) (lf 3490073))) (node (node (lf 990895282651824268) (lf 8412580074508629049372) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 8338874188302428700867) (lf 16844587016) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1876069) (lf 891797393312530440) (lf 1876069) (lf 1876069)) (node (lf 3178833) (lf 8191102048734865047574) (lf 3178833) (lf 3178833))) (node (node (lf 1035923583015338118) (lf 9150485875051465343020) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13624688778) (lf 137998775877654) (lf 13624688778) (lf 13624688778)) (node (lf 1957999) (lf 936857579513495560) (lf 1957999) (lf 1957999)) (node (lf 3391869) (lf 747687700647411744) (lf 3391869) (lf 3391869)))))) (node (node (node (node (node (lf 286739) (lf 3539325) (lf 101166210138144) (lf 286739)) (node (lf 2617548809) (lf 9150539918246993887276) (lf 2617548809) (lf 2617548809)) (node (lf 5436432397) (lf 1130496975025029142) (lf 5436432397) (lf 5436432397)) (node (lf 69826438291535) (lf 972888576092618760) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 95118293082253) (lf 954863185889493046) (lf 7305703377987562766374) (lf 95118293082253)) (node (lf 16040468655) (lf 7822320312737077985344) (lf 16040468655) (lf 16040468655)) (node (lf 121510599237829) (lf 1103478676869480486) (lf 121510599237829) (lf 121510599237829)) (node (lf 25233924214) (lf 7453277316283856453644) (lf 25233924214) (lf 25233924214))) (node (node (lf 1237015) (lf 9060565082) (lf 972891881070067792) (lf 1237015)) (node (lf 4228210715) (lf 1144030862041104468) (lf 4228210715) (lf 4228210715)) (node (lf 1810525) (lf 1103500669249847366) (lf 1810525) (lf 1810525)) (node (lf 3490077) (lf 8191102047635353419796) (lf 3490077) (lf 3490077))) (node (node (lf 6375612447) (lf 900805693421453340) (lf 6375612447) (lf 6375612447)) (node (lf 55531042054213) (lf 134701583253512) (lf 55531042054213) (lf 55531042054213)) (node (lf 1603340847750348836) (lf 90162369658888) (lf 1603340847750348836) (lf 1603340847750348836)) (node (lf 3424597) (lf 7453277321781414592534) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1597587) (lf 900805696709787676) (lf 972881979022753824) (lf 1597587)) (node (lf 95669055742090) (lf 1035922479409578028) (lf 95669055742090) (lf 95669055742090)) (node (lf 7449747535) (lf 1130494776270176282) (lf 7449747535) (lf 7449747535)) (node (lf 16040730801) (lf 7010429357724455305228) (lf 16040730801) (lf 16040730801))) (node (node (lf 1695883) (lf 105559156588555) (lf 8191246172719034187814) (lf 1695883)) (node (lf 12953460911) (lf 1116998268757950528) (lf 12953460911) (lf 12953460911)) (node (lf 6375923735) (lf 1130500274902138922) (lf 6375923735) (lf 6375923735)) (node (lf 2007229) (lf 6272568606372032331796) (lf 2007229) (lf 2007229))) (node (node (lf 2214764553) (lf 1117015861950873696) (lf 7969885260326791331908) (lf 2214764553)) (node (lf 96114251527134608588390430) (lf 1026943867054456922) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 53332690034767) (lf 738667307118723080) (lf 53332690034767) (lf 53332690034767)) (node (lf 3326251) (lf 7453340371076686266388) (lf 3326251) (lf 3326251))) (node (node (lf 4362346525) (lf 1035913683048022044) (lf 4362346525) (lf 4362346525)) (node (lf 6912794691) (lf 134704670638088) (lf 6912794691) (lf 6912794691)) (node (lf 15504007335) (lf 936838887815544840) (lf 15504007335) (lf 15504007335)) (node (lf 3277151) (lf 8191237156723686408214) (lf 3277151) (lf 3277151)))) (node (node (node (lf 13221601413) (lf 1116978477548142599) (lf 1071975465952673824) (lf 13221601413)) (node (lf 97318390292621) (lf 8412616117599299239990) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040845519) (lf 138000118136864) (lf 16040845519) (lf 16040845519)) (node (lf 2023635) (lf 828747003226963980) (lf 2023635) (lf 2023635))) (node (node (lf 5436088337) (lf 1026930675263766600) (lf 8781623050071129653290) (lf 5436088337)) (node (lf 1396180759832092710) (lf 8265096218100487585864) (lf 1396180759832092710) (lf 1396180759832092710)) (node (lf 991321) (lf 1130514568956166192) (lf 991321) (lf 991321)) (node (lf 140203773386943) (lf 7305604288900155785236) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 711654513434574986) (lf 1144040758250029158) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 175926223028272) (lf 1026943867457142880) (lf 175926223028272) (lf 175926223028272)) (node (lf 53332690051153) (lf 855765297221763080) (lf 53332690051153) (lf 53332690051153)) (node (lf 3522871) (lf 8781623037976501747732) (lf 3522871) (lf 3522871))) (node (node (lf 12013854883) (lf 1116978477548781596) (lf 12013854883) (lf 12013854883)) (node (lf 48933703852101) (lf 1130507969470382092) (lf 48933703852101) (lf 48933703852101)) (node (lf 1876169) (lf 101166881308680) (lf 1876169) (lf 1876169)) (node (lf 3359083) (lf 765696601867157530) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1138699) (lf 1008900883591462956) (lf 909828290805055524) (lf 1138699)) (node (lf 8707709974640019669132) (lf 1144014369366687798) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 680003) (lf 1130496975964553252) (lf 680003) (lf 680003)) (node (lf 8121147447) (lf 972854491231813644) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013756563) (lf 1035944471588290644) (lf 999903583229689918) (lf 12013756563)) (node (lf 135802505322663) (lf 9371954905720602493000) (lf 135802505322663) (lf 135802505322663)) (node (lf 123159866671304) (lf 138003608961118) (lf 123159866671304) (lf 123159866671304)) (node (lf 3178765) (lf 999880487445200916) (lf 3178765) (lf 3178765))) (node (node (lf 103914386186389) (lf 774704904928591900) (lf 103914386186389) (lf 103914386186389)) (node (lf 5570650179) (lf 9372063008604333998182) (lf 5570650179) (lf 5570650179)) (node (lf 123709823844560) (lf 891795194289242120) (lf 123709823844560) (lf 123709823844560)) (node (lf 3211591) (lf 999881586956828694) (lf 3211591) (lf 3211591))) (node (node (lf 125355399856260) (lf 8412580083304722071596) (lf 125355399856260) (lf 125355399856260)) (node (lf 14564335817) (lf 1130500273425743892) (lf 14564335817) (lf 14564335817)) (node (lf 13355938164155175485482) (lf 909831583300042760) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3252619) (lf 909828290133966874) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1106053) (lf 3441023) (lf 101166478606368) (lf 1106053)) (node (lf 162730271342600) (lf 94565114265644) (lf 162730271342600) (lf 162730271342600)) (node (lf 7315480589) (lf 1130507970141470742) (lf 7315480589) (lf 7315480589)) (node (lf 17114718439) (lf 999913472794427400) (lf 17114718439) (lf 17114718439))) (node (node (lf 774698310208405636) (lf 1008906381418037302) (lf 891813892429758502) (lf 774698310208405636)) (node (lf 12819226791) (lf 900825485704495168) (lf 12819226791) (lf 12819226791)) (node (lf 9003002018649834406084) (lf 1130507971215212582) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16712130745) (lf 909828289194442764) (lf 16712130745) (lf 16712130745))) (node (node (lf 100615985488019) (lf 136347495645195) (lf 1071978769453793374) (lf 100615985488019)) (node (lf 21072527386) (lf 9150593983432754987092) (lf 21072527386) (lf 21072527386)) (node (lf 6241869853) (lf 1130525565817438282) (lf 6241869853) (lf 6241869853)) (node (lf 3244321) (lf 7674611227969055965204) (lf 3244321) (lf 3244321))) (node (node (lf 4228112407) (lf 900805694495195164) (lf 4228112407) (lf 4228112407)) (node (lf 117111478853765) (lf 16443179016) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906676901) (lf 107756703186952) (lf 15906676901) (lf 15906676901)) (node (lf 3359063) (lf 855785094336987158) (lf 3359063) (lf 3359063)))) (node (node (node (lf 872488965) (lf 85770967400476) (lf 999906875724562464) (lf 872488965)) (node (lf 26941055131685) (lf 1144008871808679980) (lf 26941055131685) (lf 26941055131685)) (node (lf 6375989319) (lf 1130507970409906202) (lf 6375989319) (lf 6375989319)) (node (lf 1712305) (lf 7674512144379207122956) (lf 1712305) (lf 1712305))) (node (node (lf 1433759) (lf 1035933476472012864) (lf 7305703380186586021930) (lf 1433759)) (node (lf 12953460881) (lf 9150593972437638709312) (lf 12953460881) (lf 12953460881)) (node (lf 12618104419557378146326) (lf 1130512369530224682) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 1126034063100707004) (lf 7305586274501646270484) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 1261056276323024916) (lf 1144037459983581280) (lf 8781623064364780814404) (lf 1261056276323024916)) (node (lf 140200686117039) (lf 1144037459110920282) (lf 140200686117039) (lf 140200686117039)) (node (lf 6376087631) (lf 891789696731021320) (lf 6376087631) (lf 6376087631)) (node (lf 3522861) (lf 7453367392674450538516) (lf 3522861) (lf 3522861))) (node (node (lf 6510092321) (lf 8412724189696705167388) (lf 6510092321) (lf 6510092321)) (node (lf 927851487757353094) (lf 138004682096648) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 15503777959) (lf 101166210138120) (lf 15503777959) (lf 15503777959)) (node (lf 3440993) (lf 8191246163922941165590) (lf 3440993) (lf 3440993)))) (node (node (node (lf 882795696851353733) (lf 1144000076319801372) (lf 8191102056431446442020) (lf 882795696851353733)) (node (lf 103915460059277) (lf 9371846809433940754486) (lf 103915460059277) (lf 103915460059277)) (node (lf 6510223433) (lf 138001460477984) (lf 6510223433) (lf 6510223433)) (node (lf 2056371) (lf 7453178237092054122508) (lf 2056371) (lf 2056371))) (node (node (lf 14027202705) (lf 109960223342664) (lf 909828291610361904) (lf 14027202705)) (node (lf 101717107957927) (lf 9150539933640156676168) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526426865737) (lf 1103503966308384816) (lf 66526426865737) (lf 66526426865737)) (node (lf 1148555359906676926) (lf 8191048004439824875540) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 1286173) (lf 136347495776267) (lf 1286173) (lf 1286173)) (node (lf 106115691421873) (lf 9150621011627589025888) (lf 106115691421873) (lf 106115691421873)) (node (lf 12986944728738600517712) (lf 936830091722391560) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3473723) (lf 7305604289999667413014) (lf 3473723) (lf 3473723))) (node (node (lf 8338730055520019054755) (lf 7379517379178834346028) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12101460473106039095364) (lf 1103496267310956556) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 61030211084363) (lf 936845484885409800) (lf 61030211084363) (lf 61030211084363)) (node (lf 3506539) (lf 891797393312579610) (lf 3506539) (lf 3506539)))) (node (node (node (lf 614411) (lf 1026915279751708683) (lf 1071957877390688292) (lf 614411)) (node (lf 3288719399) (lf 9150593966940080570422) (lf 3288719399) (lf 3288719399)) (node (lf 1744981) (lf 1130507971080994852) (lf 1744981) (lf 1744981)) (node (lf 974951) (lf 7231862344203410636812) (lf 974951) (lf 974951))) (node (node (lf 237589) (lf 1117009264881107028) (lf 936856486981271620) (lf 237589)) (node (lf 9076653869361651925158) (lf 9371972920119112007752) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1117015867454554312) (lf 1130514569895690302) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3162383) (lf 7231862348601457147924) (lf 3162383) (lf 3162383))) (node (node (lf 103914386137229) (lf 819740900128636956) (lf 103914386137229) (lf 103914386137229)) (node (lf 14161584323) (lf 134700106678280) (lf 14161584323) (lf 14161584323)) (node (lf 7181492323) (lf 999881586956746760) (lf 7181492323) (lf 7181492323)) (node (lf 3457353) (lf 7453223278585886048278) (lf 3457353) (lf 3457353))) (node (node (lf 6912532515) (lf 9371810775139363586092) (lf 6912532515) (lf 6912532515)) (node (lf 6107521091) (lf 1130512368053829652) (lf 6107521091) (lf 6107521091)) (node (lf 7315742765) (lf 891820483057057800) (lf 7315742765) (lf 7315742765)) (node (lf 3449251) (lf 7674728324857902694426) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1597573) (lf 9328869383) (lf 972874282441244704) (lf 1597573)) (node (lf 25841543503907) (lf 8486511174787770613804) (lf 25841543503907) (lf 25841543503907)) (node (lf 12249052440094292082700) (lf 1130514567211335702) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 17114718383) (lf 5534689831825006821388) (lf 17114718383) (lf 17114718383))) (node (node (lf 81605370723245044590002182) (lf 100064618692662) (lf 999900283486847014) (lf 81605370723245044590002182)) (node (lf 1450033) (lf 8412670166292385923136) (lf 1450033) (lf 1450033)) (node (lf 9003002018649834291348) (lf 1103496269055787046) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2089211) (lf 7969876222341210996748) (lf 2089211) (lf 2089211))) (node (node (lf 100066162565254) (lf 139647305891930) (lf 8191246185913173721150) (lf 100066162565254)) (node (lf 105565801250972) (lf 9150611997831264501844) (lf 105565801250972) (lf 105565801250972)) (node (lf 761941) (lf 1130534362313244752) (lf 761941) (lf 761941)) (node (lf 3227943) (lf 7969786154746709934100) (lf 3227943) (lf 3227943))) (node (node (lf 12819095707) (lf 8265096193911231774748) (lf 12819095707) (lf 12819095707)) (node (lf 1026930679425286276) (lf 134703328296968) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1892455) (lf 118753161641992) (lf 1892455) (lf 1892455)) (node (lf 3490135) (lf 972878684648833046) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1409392645) (lf 1008892084880637963) (lf 999907975236206624) (lf 1409392645)) (node (lf 59926403964941) (lf 8412580088802280210486) (lf 59926403964941) (lf 59926403964941)) (node (lf 14027448519) (lf 1130514567479771162) (lf 14027448519) (lf 14027448519)) (node (lf 811091) (lf 5682272791614206427148) (lf 811091) (lf 811091))) (node (node (lf 1187857) (lf 1144019867529101376) (lf 891813892698193962) (lf 1187857)) (node (lf 100067571941522) (lf 9371972915721065496640) (lf 100067571941522) (lf 100067571941522)) (node (lf 5973385289) (lf 1130525563669954602) (lf 5973385289) (lf 5973385289)) (node (lf 69826975096895) (lf 8191029990041315360788) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 1946378259) (lf 1117018060974129252) (lf 8191291226307494019142) (lf 1946378259)) (node (lf 864796144030826654) (lf 1144039658134208602) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 140202833862815) (lf 675621309442588680) (lf 140202833862815) (lf 140202833862815)) (node (lf 3391797) (lf 7674737328758622568468) (lf 3391797) (lf 3391797))) (node (node (lf 2885984291) (lf 9371954881531346681884) (lf 2885984291) (lf 2885984291)) (node (lf 1035941177349128326) (lf 1103472078054785036) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 9076870067985174806694) (lf 936839987327189000) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3391845) (lf 8191264178321450680342) (lf 3391845) (lf 3391845)))) (node (node (node (lf 319495) (lf 864785690750451723) (lf 828759099465662500) (lf 319495)) (node (lf 103915728511117) (lf 8486457137089800208438) (lf 103915728511117) (lf 103915728511117)) (node (lf 15101206729) (lf 138002668584992) (lf 15101206729) (lf 15101206729)) (node (lf 9224480056518695862450) (lf 738667307118886924) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1812127763) (lf 1117002668079775816) (lf 7305793455477668479024) (lf 1812127763)) (node (lf 135802505339063) (lf 1035937872303833160) (lf 135802505339063) (lf 135802505339063)) (node (lf 6510288969) (lf 138001461477438) (lf 6510288969) (lf 6510288969)) (node (lf 3227907) (lf 792714901499150356) (lf 3227907) (lf 3227907))) (node (node (lf 15944730714125) (lf 1144050653854679160) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115624304824) (lf 9372063005305799114848) (lf 106115624304824) (lf 106115624304824)) (node (lf 123710025212121) (lf 693636807732150280) (lf 123710025212121) (lf 123710025212121)) (node (lf 3309887) (lf 747680004065984534) (lf 3309887) (lf 3309887))) (node (node (lf 827429) (lf 8412535047308448284716) (lf 827429) (lf 827429)) (node (lf 119310502125765) (lf 1130485979774369812) (lf 119310502125765) (lf 119310502125765)) (node (lf 61030076801099) (lf 108863999754248) (lf 61030076801099) (lf 61030076801099)) (node (lf 3342703) (lf 6493992588950267789338) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1663115) (lf 94567328989228) (lf 7674737337554715590692) (lf 1663115)) (node (lf 4228243499) (lf 9150611981338590085174) (lf 4228243499) (lf 4228243499)) (node (lf 12544200348022960848916) (lf 1130514568150859812) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16712130791) (lf 7453232280287582666764) (lf 16712130791) (lf 16712130791))) (node (node (lf 117108525670547) (lf 1144030862041055243) (lf 936857586492899398) (lf 117108525670547)) (node (lf 9076653868811560468630) (lf 1117002666804592712) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 52232909905995) (lf 1130525565012131902) (lf 52232909905995) (lf 52232909905995)) (node (lf 3293455) (lf 7969732111551181389844) (lf 3293455) (lf 3293455))) (node (node (lf 990895282651873428) (lf 7379562406379015110684) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 15235342531) (lf 134700509380616) (lf 15235342531) (lf 15235342531)) (node (lf 15504007363) (lf 765696601867108360) (lf 15504007363) (lf 15504007363)) (node (lf 3440973) (lf 7305658333195195957270) (lf 3440973) (lf 3440973))) (node (node (lf 100617059360931) (lf 8412616112101741101100) (lf 100617059360931) (lf 100617059360931)) (node (lf 99740291233317385788735498) (lf 1130525562193559572) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1941733) (lf 999906875724562440) (lf 1941733) (lf 1941733)) (node (lf 3187075) (lf 7969903251635556663322) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1204363) (lf 819740903148535836) (lf 114361557975072) (lf 1204363)) (node (lf 7181033515) (lf 8486529189186280128556) (lf 7181033515) (lf 7181033515)) (node (lf 1695823) (lf 1130525562327777302) (lf 1695823) (lf 1695823)) (node (lf 1958125) (lf 6124985642184786214924) (lf 1958125) (lf 1958125))) (node (node (lf 1433745) (lf 900825487650652224) (lf 7674728331454972461094) (lf 1433745)) (node (lf 4362477585) (lf 1008911876090445888) (lf 4362477585) (lf 4362477585)) (node (lf 5973270551) (lf 1103503965637296166) (lf 5973270551) (lf 5973270551)) (node (lf 2056413) (lf 5682272796012252938260) (lf 2056413) (lf 2056413))) (node (node (lf 5972877333) (lf 1035951066443415563) (lf 7969930293024530235454) (lf 5972877333)) (node (lf 69823350956087) (lf 9371981933915436531796) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101304989) (lf 666609712007053320) (lf 15101304989) (lf 15101304989)) (node (lf 3457321) (lf 909828289731313684) (lf 3457321) (lf 3457321))) (node (node (lf 14966841503) (lf 9150539909450900865052) (lf 14966841503) (lf 14966841503)) (node (lf 1630279) (lf 134703730999304) (lf 1630279) (lf 1630279)) (node (lf 13208400242012121219142) (lf 101166075904008) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3473755) (lf 7969849206241004863510) (lf 3473755) (lf 3473755)))) (node (node (node (lf 4630683653) (lf 1035913683047514123) (lf 999910174259494944) (lf 4630683653)) (node (lf 11068532857727317475340) (lf 9371810780636921724982) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14966972619) (lf 1130534358689366042) (lf 14966972619) (lf 14966972619)) (node (lf 2007267) (lf 6051225687487578062860) (lf 2007267) (lf 2007267))) (node (node (lf 2214731785) (lf 109957203165195) (lf 7674755355251759988778) (lf 2214731785)) (node (lf 20669825044) (lf 1116998268758081600) (lf 20669825044) (lf 20669825044)) (node (lf 8120967257) (lf 1130507971886301232) (lf 8120967257) (lf 8120967257)) (node (lf 1720444884563509310) (lf 6493947549655459119124) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 6107127827) (lf 126450951569419) (lf 8191327260602071187536) (lf 6107127827)) (node (lf 9371810785588483047582) (lf 136347495776346) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1144037465621381278) (lf 747678904554258440) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3522869) (lf 7969903248337021779988) (lf 3522869) (lf 3522869))) (node (node (lf 11476967587) (lf 9371972895929856196636) (lf 11476967587) (lf 11476967587)) (node (lf 40136939708425) (lf 1130496974353940492) (lf 40136939708425) (lf 40136939708425)) (node (lf 2040039) (lf 882798990016725000) (lf 2040039) (lf 2040039)) (node (lf 3539301) (lf 8781623039076013375510) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1630343) (lf 954857688331354156) (lf 7969786163542802956324) (lf 1630343)) (node (lf 6936768500368374268044) (lf 1008906378532306998) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1728595) (lf 138004682096672) (lf 1728595) (lf 1728595)) (node (lf 2023543) (lf 855760899175350284) (lf 2023543) (lf 2023543))) (node (node (lf 14161191059) (lf 116557561413716) (lf 8191327243009885143088) (lf 14161191059)) (node (lf 105015642841255) (lf 8412724213885960978504) (lf 105015642841255) (lf 105015642841255)) (node (lf 136904298930389) (lf 138002266783818) (lf 136904298930389) (lf 136904298930389)) (node (lf 3449251) (lf 891794094777696276) (lf 3449251) (lf 3449251))) (node (node (lf 10478164982626875818004) (lf 7822194192156302082076) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1597507) (lf 1144039658134257764) (lf 1597507) (lf 1597507)) (node (lf 1013431976714764496) (lf 792716001010696200) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3440961) (lf 891795194289324054) (lf 3440961) (lf 3440961))) (node (node (lf 125905692565637) (lf 9371765739143089799212) (lf 125905692565637) (lf 125905692565637)) (node (lf 14564270279) (lf 1103472078591655956) (lf 14564270279) (lf 14564270279)) (node (lf 13355938164705535475786) (lf 122058139484168) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3424627) (lf 7453250302382673575962) (lf 3424627) (lf 3424627)))) (node (node (node (lf 24740957888517) (lf 1144008872681259052) (lf 8191327236412815376420) (lf 24740957888517)) (node (lf 7449600047) (lf 9371981917422762115126) (lf 7449600047) (lf 7449600047)) (node (lf 119311307530389) (lf 1103503965503078436) (lf 119311307530389) (lf 119311307530389)) (node (lf 16577781943) (lf 7453250294686092181516) (lf 16577781943) (lf 16577781943))) (node (node (lf 116558702747794) (lf 125351037190155) (lf 936859785516154954) (lf 116558702747794)) (node (lf 136352328261814) (lf 1026937269984641108) (lf 136352328261814) (lf 136352328261814)) (node (lf 12765570287955625000986) (lf 1103500669115629636) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3162395) (lf 828753600833699860) (lf 3162395) (lf 3162395))) (node (node (lf 1302559) (lf 8486367050803601473564) (lf 1302559) (lf 1302559)) (node (lf 1613893) (lf 134701180551176) (lf 1613893) (lf 1613893)) (node (lf 1603340847750594628) (lf 909811792090447880) (lf 1603340847750594628) (lf 1603340847750594628)) (node (lf 3244369) (lf 828755799991205910) (lf 3244369) (lf 3244369))) (node (node (lf 1035927981061849222) (lf 9371846803936382615596) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 113263322349706) (lf 1103472078725873686) (lf 113263322349706) (lf 113263322349706)) (node (lf 69826438324327) (lf 972886377069330440) (lf 69826438324327) (lf 69826438324327)) (node (lf 3416479) (lf 792723697592205344) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 548883) (lf 3359103) (lf 909818389160312864) (lf 548883)) (node (lf 3288653833) (lf 1008900880974168108) (lf 3288653833) (lf 3288653833)) (node (lf 7315480645) (lf 1130500273559961622) (lf 7315480645) (lf 7315480645)) (node (lf 13503516619794991923246) (lf 999910174259494920) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 95118293049477) (lf 100064618561590) (lf 7969786164642314584102) (lf 95118293049477)) (node (lf 11745452199) (lf 8265042170506912530496) (lf 11745452199) (lf 11745452199)) (node (lf 121510599237781) (lf 1130500274633703462) (lf 121510599237781) (lf 121510599237781)) (node (lf 206716307161176) (lf 7969786150348663422988) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 188435) (lf 7114276875) (lf 999913478834339920) (lf 188435)) (node (lf 21072691242) (lf 8412724220483030745172) (lf 21072691242) (lf 21072691242)) (node (lf 6510321755) (lf 1130525565549002822) (lf 6510321755) (lf 6510321755)) (node (lf 3522845) (lf 6494019607249497178132) (lf 3522845) (lf 3522845))) (node (node (lf 2080595991) (lf 8265042150715703230492) (lf 2080595991) (lf 2080595991)) (node (lf 6778691653) (lf 138000118136840) (lf 6778691653) (lf 6778691653)) (node (lf 15369789637) (lf 91262015504392) (lf 15369789637) (lf 15369789637)) (node (lf 3473749) (lf 7969786155846221561878) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1597603) (lf 954848891969896476) (lf 891820483057057824) (lf 1597603)) (node (lf 94569476931722) (lf 9150620983040286703660) (lf 94569476931722) (lf 94569476931722)) (node (lf 5302214727) (lf 1130496975293464602) (lf 5302214727) (lf 5302214727)) (node (lf 1941713) (lf 7231790286609372577804) (lf 1941713) (lf 1941713))) (node (node (lf 1302663) (lf 105562445135936) (lf 7969930279830390702118) (lf 1302663)) (node (lf 106114751766673) (lf 1144019866924826688) (lf 106114751766673) (lf 106114751766673)) (node (lf 7986536471) (lf 138001058709546) (lf 7986536471) (lf 7986536471)) (node (lf 1941725) (lf 6493929535256949604372) (lf 1941725) (lf 1941725))) (node (node (lf 5972959253) (lf 1117015860944044043) (lf 7969903274725300846660) (lf 5972959253)) (node (lf 106115691372719) (lf 1035951066443415642) (lf 106115691372719) (lf 106115691372719)) (node (lf 69825498701915) (lf 747674506507681800) (lf 69825498701915) (lf 69825498701915)) (node (lf 3375405) (lf 7969849205141493235732) (lf 3375405) (lf 3375405))) (node (node (lf 6509830173) (lf 85769021243420) (lf 6509830173) (lf 6509830173)) (node (lf 6912860231) (lf 138003205521416) (lf 6912860231) (lf 6912860231)) (node (lf 16040911047) (lf 972867685371379720) (lf 16040911047) (lf 16040911047)) (node (lf 3318163) (lf 8781532967083465801750) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074183301) (lf 1116978478555529244) (lf 828753601907441700) (lf 11074183301)) (node (lf 130304007577771) (lf 8486403093894271664182) (lf 130304007577771) (lf 130304007577771)) (node (lf 8781650092566125297862) (lf 138000520839200) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2023603) (lf 7010456379322219577356) (lf 2023603) (lf 2023603))) (node (node (lf 5436219409) (lf 1026930675532202056) (lf 855785096081817648) (lf 5436219409)) (node (lf 1396180759832092694) (lf 8412670170690432434248) (lf 1396180759832092694) (lf 1396180759832092694)) (node (lf 53332287332425) (lf 1103496269726875696) (lf 53332287332425) (lf 53332287332425)) (node (lf 1148555360443678942) (lf 7453178241490100633620) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 86871888846986) (lf 1144040757645852683) (lf 86871888846986) (lf 86871888846986)) (node (lf 175926223028256) (lf 9150612004428334268512) (lf 175926223028256) (lf 175926223028256)) (node (lf 53332690018385) (lf 882786895388639240) (lf 53332690018385) (lf 53332690018385)) (node (lf 3359035) (lf 693636808134836246) (lf 3359035) (lf 3359035))) (node (node (lf 15235080355) (lf 1144000075715657756) (lf 15235080355) (lf 15235080355)) (node (lf 44535120437257) (lf 1103489670241091596) (lf 44535120437257) (lf 44535120437257)) (node (lf 16711983305) (lf 882802288551657480) (lf 16711983305) (lf 16711983305)) (node (lf 3391851) (lf 101165404782618) (lf 3391851) (lf 3391851)))) (node (node (node (lf 106507) (lf 1008900880973791243) (lf 936849888569327652) (lf 106507)) (node (lf 8707709976289488437388) (lf 8412724203990356328502) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14295916739) (lf 1103478676735262756) (lf 14295916739) (lf 14295916739)) (node (lf 8523800679) (lf 6125057699778824273932) (lf 8523800679) (lf 8523800679))) (node (node (lf 14161240211) (lf 1035944469373550603) (lf 1071961177267748926) (lf 14161240211)) (node (lf 135802505322647) (lf 8486529204579442917448) (lf 135802505322647) (lf 135802505322647)) (node (lf 136354476007636) (lf 138004682702958) (lf 136354476007636) (lf 136354476007636)) (node (lf 3195149) (lf 6125057704176870785044) (lf 3195149) (lf 3195149))) (node (node (lf 121506572230805) (lf 9150359765465805717532) (lf 121506572230805) (lf 121506572230805)) (node (lf 6644392003) (lf 1144050653250650218) (lf 6644392003) (lf 6644392003)) (node (lf 1859683) (lf 909809593067159560) (lf 1859683) (lf 1859683)) (node (lf 3227975) (lf 6125057705276382412822) (lf 3227975) (lf 3227975))) (node (node (lf 1026915284114751620) (lf 8486367059599694495788) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 972891882211819716) (lf 134702523645972) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1941613) (lf 936853181466918920) (lf 1941613) (lf 1941613)) (node (lf 3375481) (lf 936849887898239002) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1138821) (lf 3473791) (lf 909820588183601184) (lf 1138821)) (node (lf 162730942447624) (lf 1116987273641672748) (lf 162730942447624) (lf 162730942447624)) (node (lf 7315529797) (lf 1103489670912180246) (lf 7315529797) (lf 7315529797)) (node (lf 16040911055) (lf 999917870841004040) (lf 16040911055) (lf 16040911055))) (node (node (lf 774704907479523466) (lf 1026920779659116598) (lf 909828290939273254) (lf 774704907479523466)) (node (lf 16040452263) (lf 9150485886046581620800) (lf 16040452263) (lf 16040452263)) (node (lf 9003002018649834406036) (lf 1103490771497566246) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 136905775325369) (lf 936849886958714892) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 819742003734659206) (lf 136348770959450) (lf 7305793463174249873470) (lf 819742003734659206)) (node (lf 12953559213) (lf 9371954912317672259668) (lf 12953559213) (lf 12953559213)) (node (lf 6510321749) (lf 1130534361910591562) (lf 6510321749) (lf 6510321749)) (node (lf 3277089) (lf 7969759133148945661972) (lf 3277089) (lf 3277089))) (node (node (lf 6375596055) (lf 9150485866255372320796) (lf 6375596055) (lf 6375596055)) (node (lf 125908377182341) (lf 16845832200) (lf 125908377182341) (lf 125908377182341)) (node (lf 15369543845) (lf 108856349032456) (lf 15369543845) (lf 15369543845)) (node (lf 3408215) (lf 891813891356016662) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1409359877) (lf 85767946993675) (lf 909835981346619424) (lf 1409359877)) (node (lf 26941055131661) (lf 9372062976718496792620) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449731143) (lf 1130511268944838682) (lf 7449731143) (lf 7449731143)) (node (lf 130857723101360) (lf 7969660049559096819724) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 1695903) (lf 1035933474257109003) (lf 7453277332776530870314) (lf 1695903)) (node (lf 864788446912544912) (lf 8486529200181396406336) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12618104422856315682838) (lf 1130514568553513002) (lf 12618104422856315682838) (lf 12618104422856315682838)) (node (lf 2089087) (lf 7453160227091591118868) (lf 2089087) (lf 2089087))) (node (node (lf 1261056275651919880) (lf 1035953267681312868) (lf 7969903275824812474438) (lf 1261056275651919880)) (node (lf 140200686117023) (lf 1035953265466703962) (lf 140200686117023) (lf 140200686117023)) (node (lf 8523604059) (lf 909804095508938760) (lf 8523604059) (lf 8523604059)) (node (lf 3211569) (lf 7674728321559367811092) (lf 3211569) (lf 3211569))) (node (node (lf 87046201075363972919820304) (lf 8486511165991677591580) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 8486430125394151096454) (lf 1130485979237498892) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 127008828350631) (lf 882796790993436680) (lf 127008828350631) (lf 127008828350631)) (node (lf 3490145) (lf 8781541974282720559126) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1105927) (lf 1144000076588236828) (lf 7231889378995314442276) (lf 1105927)) (node (lf 130303739125901) (lf 954863182601158710) (lf 130303739125901) (lf 130303739125901)) (node (lf 12396644407632502259728) (lf 138001997414432) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1859795) (lf 7969687071156861091852) (lf 1859795) (lf 1859795))) (node (node (lf 114361021636748) (lf 109958276907019) (lf 972878686393663536) (lf 114361021636748)) (node (lf 101717107957911) (lf 9371900862525073948744) (lf 101717107957911) (lf 101717107957911)) (node (lf 5973385289) (lf 1130525564072607792) (lf 5973385289) (lf 5973385289)) (node (lf 3187075) (lf 738671705165398036) (lf 3187075) (lf 3187075))) (node (node (lf 18143888236565) (lf 136348770959466) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691389105) (lf 9371981940512506298464) (lf 106115691389105) (lf 106115691389105)) (node (lf 12986944728738600517664) (lf 972858889278226440) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3506491) (lf 7453178242589612261398) (lf 3506491) (lf 3506491))) (node (node (lf 1351717) (lf 7822239236948668891180) (lf 1351717) (lf 1351717)) (node (lf 12101460469257547055112) (lf 1130517865075179532) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 61030211084331) (lf 972874282441244680) (lf 61030211084331) (lf 61030211084331)) (node (lf 3539307) (lf 909811792090497050) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1155211) (lf 1035922479140667403) (lf 7969849213937586257956) (lf 1155211)) (node (lf 4228259887) (lf 9371954895824997842998) (lf 4228259887) (lf 4228259887)) (node (lf 12544200349672429731908) (lf 1103489671851704356) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 7986798647) (lf 7453223273088327909388) (lf 7986798647) (lf 7986798647))) (node (node (lf 5704491029) (lf 1117009263874179083) (lf 972885284000301124) (lf 5704491029)) (node (lf 9076653869361651925142) (lf 1035937872572366920) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 52233044189259) (lf 1130517868430622782) (lf 52233044189259) (lf 52233044189259)) (node (lf 3211535) (lf 7305649324896429572116) (lf 3211535) (lf 3211535))) (node (node (lf 121506572181645) (lf 8264961085922410414108) (lf 121506572181645) (lf 121506572181645)) (node (lf 15235326147) (lf 137998641561608) (lf 15235326147) (lf 15235326147)) (node (lf 15504023779) (lf 1071939182068416520) (lf 15504023779) (lf 15504023779)) (node (lf 3490121) (lf 7969732112650693017622) (lf 3490121) (lf 3490121))) (node (node (lf 6912598055) (lf 7822320301741961707564) (lf 6912598055) (lf 6912598055)) (node (lf 7181262915) (lf 1130514567077117972) (lf 7181262915) (lf 7181262915)) (node (lf 893029) (lf 909834881834975240) (lf 893029) (lf 893029)) (node (lf 3473785) (lf 7453376403172240179226) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 1204359) (lf 136348502523915) (lf 107764488110112) (lf 1204359)) (node (lf 3154485291) (lf 1008900881645305900) (lf 3154485291) (lf 3154485291)) (node (lf 12249124504285802479628) (lf 1130517865746268182) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 140203773452495) (lf 5682263784414951669772) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1187979) (lf 100064887128118) (lf 1071957877524906022) (lf 1187979)) (node (lf 3288719405) (lf 8486457142587358347328) (lf 3288719405) (lf 3288719405)) (node (lf 5973368903) (lf 1130517866820010022) (lf 5973368903) (lf 5973368903)) (node (lf 893021) (lf 7453376395475658784780) (lf 893021) (lf 893021))) (node (node (lf 819742003734659206) (lf 1026943869403299936) (lf 8781541996272953114686) (lf 819742003734659206)) (node (lf 1564735) (lf 9371972926716181774420) (lf 1564735) (lf 1564735)) (node (lf 6241820701) (lf 1103503968992739416) (lf 6241820701) (lf 6241820701)) (node (lf 3309863) (lf 8191147083631627206676) (lf 3309863) (lf 3309863))) (node (node (lf 14966579355) (lf 8412670146501176623132) (lf 14966579355) (lf 14966579355)) (node (lf 8412670170696942895236) (lf 138001863180296) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 61029808365639) (lf 122052099178504) (lf 61029808365639) (lf 61029808365639)) (node (lf 3359067) (lf 999900282413105174) (lf 3359067) (lf 3359067)))) (node (node (node (lf 2483134469) (lf 1008892087766876188) (lf 1071965570347876384) (lf 2483134469)) (node (lf 26941055082509) (lf 8486367065097252634678) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966989007) (lf 1130517866014703642) (lf 14966989007) (lf 14966989007)) (node (lf 203417570787410) (lf 675616912067182604) (lf 203417570787410) (lf 203417570787410))) (node (node (lf 1140957193) (lf 954873081225707592) (lf 909828291207708714) (lf 1140957193)) (node (lf 2523172) (lf 1035933474525855808) (lf 2523172) (lf 2523172)) (node (lf 8120901717) (lf 1130534359763107882) (lf 8120901717) (lf 8120901717)) (node (lf 69826438225983) (lf 6051225691885624573972) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 50029725442067) (lf 1117018059967332363) (lf 8191327255104513048646) (lf 50029725442067)) (node (lf 1144019871287656622) (lf 126450951569498) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 139653010940110) (lf 693635708220506120) (lf 139653010940110) (lf 139653010940110)) (node (lf 3424565) (lf 7969885233938512265236) (lf 3424565) (lf 3424565))) (node (node (lf 2886000675) (lf 8486529180390187106332) (lf 2886000675) (lf 2886000675)) (node (lf 1646665) (lf 1130493675819008012) (lf 1646665) (lf 1646665)) (node (lf 1892581) (lf 972868784883023880) (lf 1892581) (lf 1892581)) (node (lf 3424613) (lf 8781559988681230073878) (lf 3424613) (lf 3424613)))) (node (node (node (lf 581639) (lf 900814492534374444) (lf 7305703376888051138596) (lf 581639)) (node (lf 130304007577741) (lf 954863183674900534) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027399313) (lf 134704670638112) (lf 14027399313) (lf 14027399313)) (node (lf 2040053) (lf 747674506507845644) (lf 2040053) (lf 2040053))) (node (node (lf 10134659219) (lf 1144024265575612488) (lf 7969876242132420296752) (lf 10134659219)) (node (lf 101717107859607) (lf 109958277054536) (lf 101717107859607) (lf 101717107859607)) (node (lf 8120967257) (lf 134703329247300) (lf 8120967257) (lf 8120967257)) (node (lf 3252619) (lf 101165002129428) (lf 3252619) (lf 3252619))) (node (node (lf 51129237069837) (lf 1144050653250650123) (lf 51129237069837) (lf 51129237069837)) (node (lf 106115624304816) (lf 9150621013826612281444) (lf 106115624304816) (lf 106115624304816)) (node (lf 123710025212113) (lf 82465519747080) (lf 123710025212113) (lf 123710025212113)) (node (lf 3350935) (lf 765694402843901974) (lf 3350935) (lf 3350935))) (node (node (lf 3020201989) (lf 8486322023603420708908) (lf 3020201989) (lf 3020201989)) (node (lf 13490512069) (lf 1130488178797658132) (lf 13490512069) (lf 13490512069)) (node (lf 61030076801067) (lf 111063023042568) (lf 61030076801067) (lf 61030076801067)) (node (lf 3482023) (lf 7969732114849716273178) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1155085) (lf 1116987274916986924) (lf 7969885242734605287460) (lf 1155085)) (node (lf 7449468971) (lf 9371972910223507357750) (lf 7449468971) (lf 7449468971)) (node (lf 12544200349672429617172) (lf 1103496268921569316) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 16712130743) (lf 7674593209172499939340) (lf 16712130743) (lf 16712130743))) (node (node (lf 117108525670533) (lf 123151745499147) (lf 972886383511928902) (lf 117108525670533)) (node (lf 136902151184567) (lf 1144024264971468872) (lf 136902151184567) (lf 136902151184567)) (node (lf 52232909840411) (lf 1130534361105285182) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326223) (lf 8191093040436098662420) (lf 3326223) (lf 3326223))) (node (node (lf 990895282651873420) (lf 7822284264148849655836) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 14161633475) (lf 137999044263944) (lf 14161633475) (lf 14161633475)) (node (lf 15504007331) (lf 101165404733448) (lf 15504007331) (lf 15504007331)) (node (lf 3457357) (lf 7453232285785140805654) (lf 3457357) (lf 3457357))) (node (node (lf 127005875298467) (lf 8486403088396713525292) (lf 127005875298467) (lf 127005875298467)) (node (lf 113263322349706) (lf 1130534358286712852) (lf 113263322349706) (lf 113263322349706)) (node (lf 1941677) (lf 1071964470836232200) (lf 1941677) (lf 1941677)) (node (lf 3219847) (lf 8191264180520473935898) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1335435) (lf 819740903416971292) (lf 118759604551712) (lf 1335435)) (node (lf 90068884478223274941366282) (lf 1026915280154820652) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5436465227) (lf 1130534358420930582) (lf 5436465227) (lf 5436465227)) (node (lf 16040960177) (lf 6272559594774731063308) (lf 16040960177) (lf 16040960177))) (node (node (lf 1695889) (lf 954868683179196480) (lf 7969876236634862157862) (lf 1695889)) (node (lf 11215908654132681342992) (lf 1026926274868363328) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6376022087) (lf 1130525563401519142) (lf 6376022087) (lf 6376022087)) (node (lf 2056381) (lf 675621310113693716) (lf 2056381) (lf 2056381))) (node (node (lf 2214780937) (lf 123154362876000) (lf 8191327250706466537534) (lf 2214780937)) (node (lf 4228309039) (lf 1117009263874359380) (lf 4228309039) (lf 4228309039)) (node (lf 14832803997) (lf 675616911396012040) (lf 14832803997) (lf 14832803997)) (node (lf 3195179) (lf 936849887495585812) (lf 3195179) (lf 3195179))) (node (node (lf 999903581552459926) (lf 9371900838335818137628) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4899528771) (lf 138002265882632) (lf 4899528771) (lf 4899528771)) (node (lf 13208400242012121219110) (lf 882795691481792520) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3490139) (lf 7305793441184017317910) (lf 3490139) (lf 3490139)))) (node (node (node (lf 4630814725) (lf 1035913685531148316) (lf 1071967769371164704) (lf 4630814725)) (node (lf 11068532859376786243596) (lf 7822320307239519846454) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 16040714443) (lf 134701180551200) (lf 16040714443) (lf 16040714443)) (node (lf 2007219) (lf 6125012663782550487052) (lf 2007219) (lf 2007219))) (node (node (lf 3288473609) (lf 109960491647048) (lf 7969903260431649685546) (lf 3288473609)) (node (lf 1499191) (lf 1144019866924957760) (lf 1499191) (lf 1499191)) (node (lf 794713) (lf 1103489672657010736) (lf 794713) (lf 794713)) (node (lf 1720444884026638398) (lf 828747003763834900) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 85232590831888008332066826) (lf 1117019160485757030) (lf 8781623070961850581072) (lf 85232590831888008332066826)) (node (lf 1144019320927797406) (lf 139646433312858) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1144037465621381278) (lf 765693303332175880) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3359031) (lf 8191264177221939052564) (lf 3359031) (lf 3359031))) (node (node (lf 12013838499) (lf 1035913683316555804) (lf 12013838499) (lf 12013838499)) (node (lf 48933703852103) (lf 1103478675124649996) (lf 48933703852103) (lf 48933703852103)) (node (lf 1892553) (lf 909820588183601160) (lf 1892553) (lf 1892553)) (node (lf 3408231) (lf 8781650060673777647638) (lf 3408231) (lf 3408231)))) (node (node (node (lf 73733) (lf 94564040146951) (lf 855785095276511268) (lf 73733)) (node (lf 8707709976289488486564) (lf 1026920777310224438) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 696403) (lf 1103473179177041956) (lf 696403) (lf 696403)) (node (lf 8523817079) (lf 882782497342226444) (lf 8523817079) (lf 8523817079))) (node (node (lf 10403111059) (lf 1008922873824018516) (lf 8781623053369664536624) (lf 10403111059)) (node (lf 105015642841239) (lf 8486511190180933402696) (lf 105015642841239) (lf 105015642841239)) (node (lf 136903762026697) (lf 134704134553680) (lf 136903762026697) (lf 136903762026697)) (node (lf 3514795) (lf 909808493555613716) (lf 3514795) (lf 3514795))) (node (node (lf 10478164982626875817996) (lf 774704903854850076) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 4765294659) (lf 9372063007504822370404) (lf 4765294659) (lf 4765294659)) (node (lf 123709958095064) (lf 101165136265224) (lf 123709958095064) (lf 123709958095064)) (node (lf 3506497) (lf 909809593067241494) (lf 3506497) (lf 3506497))) (node (node (lf 94569074278532) (lf 7379562415175108132908) (lf 94569074278532) (lf 94569074278532)) (node (lf 119311039013061) (lf 1130493676355878932) (lf 119311039013061) (lf 119311039013061)) (node (lf 13355938164705535475754) (lf 130854232637448) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3473779) (lf 7453277323980437848090) (lf 3473779) (lf 3473779)))) (node (node (node (lf 3020005381) (lf 864791193073483830) (lf 828755801064947750) (lf 3020005381)) (node (lf 11879702699) (lf 1116992771199942710) (lf 11879702699) (lf 11879702699)) (node (lf 121510330785989) (lf 1130525563267301412) (lf 121510330785989) (lf 121510330785989)) (node (lf 1144050661371723958) (lf 7969759128750899150860) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 116558232961156) (lf 125353654517850) (lf 972888582535184458) (lf 116558232961156)) (node (lf 16644513974) (lf 1035944469373599828) (lf 16644513974) (lf 16644513974)) (node (lf 12765570287955624935450) (lf 1130514570432561222) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3195163) (lf 7453232284685629177876) (lf 3195163) (lf 3195163))) (node (node (lf 2214846491) (lf 864776897476165660) (lf 2214846491) (lf 2214846491)) (node (lf 5704851525) (lf 137999715434504) (lf 5704851525) (lf 5704851525)) (node (lf 1603340847750594596) (lf 936833390257324040) (lf 1603340847750594596) (lf 1603340847750594596)) (node (lf 3342673) (lf 7453250300183650320406) (lf 3342673) (lf 3342673))) (node (node (lf 1035927981531652230) (lf 954857685043019820) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 5436432453) (lf 1130493676490096662) (lf 5436432453) (lf 5436432453)) (node (lf 61030076833871) (lf 999907975236206600) (lf 61030076833871) (lf 61030076833871)) (node (lf 3441021) (lf 909817289648668704) (lf 3441021) (lf 3441021)))))) (node (node (node (node (node (lf 548899) (lf 3383707) (lf 972868784883023904) (lf 548899)) (node (lf 3288637449) (lf 1026915279752085548) (lf 3288637449) (lf 3288637449)) (node (lf 5033730061) (lf 134702523662358) (lf 5033730061) (lf 5033730061)) (node (lf 13503584176538449985582) (lf 1071967769371164680) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 6346382602072256233604) (lf 100064886997046) (lf 855785095410728998) (lf 6346382602072256233604)) (node (lf 12819226795) (lf 8412616123096857378880) (lf 12819226795) (lf 12819226795)) (node (lf 119311307415701) (lf 134702523793446) (lf 119311307415701) (lf 119311307415701)) (node (lf 25233924184) (lf 882806691430170636) (lf 25233924184) (lf 25233924184))) (node (node (lf 253975) (lf 9329000538) (lf 999917876880851032) (lf 253975)) (node (lf 21072691226) (lf 8486511196778003169364) (lf 21072691226) (lf 21072691226)) (node (lf 6241869909) (lf 1130534361642156102) (lf 6241869909) (lf 6241869909)) (node (lf 3178785) (lf 7010528441314304147476) (lf 3178785) (lf 3178785))) (node (node (lf 4228112411) (lf 8412616103305648078876) (lf 4228112411) (lf 4228112411)) (node (lf 125908377182403) (lf 134701985955848) (lf 125908377182403) (lf 125908377182403)) (node (lf 15369789605) (lf 96760244731912) (lf 15369789605) (lf 15369789605)) (node (lf 3490133) (lf 8191147084731138834454) (lf 3490133) (lf 3490133)))) (node (node (node (lf 7158066364012550996100) (lf 954848888546885643) (lf 936856480001851424) (lf 7158066364012550996100)) (node (lf 95668988559498) (lf 9371981911925203976236) (lf 95668988559498) (lf 95668988559498)) (node (lf 6375989323) (lf 1130500273828397082) (lf 6375989323) (lf 6375989323)) (node (lf 1941681) (lf 7305577262904345001996) (lf 1941681) (lf 1941681))) (node (node (lf 1433735) (lf 1008911876090232843) (lf 8191327237512327004198) (lf 1433735)) (node (lf 12953460909) (lf 8412724209487914467392) (lf 12953460909) (lf 12953460909)) (node (lf 12618104422856315781190) (lf 1130507971483648042) (lf 12618104422856315781190) (lf 12618104422856315781190)) (node (lf 1941693) (lf 828744804740546580) (lf 1941693) (lf 1941693))) (node (node (lf 5972860937) (lf 1144037459715145824) (lf 7969930296323065118788) (lf 5972860937)) (node (lf 106115691372703) (lf 123152416637018) (lf 106115691372703) (lf 106115691372703)) (node (lf 6510338127) (lf 765688905285599240) (lf 6510338127) (lf 6510338127)) (node (lf 3457325) (lf 8191210134026410508308) (lf 3457325) (lf 3457325))) (node (node (lf 53330676293661) (lf 1116978477548650524) (lf 53330676293661) (lf 53330676293661)) (node (lf 98531217785703672605851654) (lf 134705073340424) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040911015) (lf 999889283538255880) (lf 16040911015) (lf 16040911015)) (node (lf 3375457) (lf 7674737329858134196246) (lf 3375457) (lf 3375457)))) (node (node (node (lf 13221666949) (lf 1116978477548142603) (lf 7305658340891777351716) (lf 13221666949)) (node (lf 103915460059301) (lf 900819988146356278) (lf 103915460059301) (lf 103915460059301)) (node (lf 1712209) (lf 16443179040) (lf 1712209) (lf 1712209)) (node (lf 2056419) (lf 7231817308207136849932) (lf 2056419) (lf 2056419))) (node (node (lf 11879456909) (lf 1035937874518523976) (lf 882806693846089776) (lf 11879456909)) (node (lf 1396180759362191382) (lf 8486457146985404858440) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 66526963769429) (lf 1130517867491098672) (lf 66526963769429) (lf 66526963769429)) (node (lf 1148555360443678910) (lf 7674539170375017906196) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 85772310036618) (lf 136347495776263) (lf 85772310036618) (lf 85772310036618)) (node (lf 175926222913568) (lf 9371972933313251541088) (lf 175926222913568) (lf 175926222913568)) (node (lf 53332690018337) (lf 891794094777597960) (lf 53332690018337) (lf 53332690018337)) (node (lf 3391803) (lf 6125012669280108625942) (lf 3391803) (lf 3391803))) (node (node (lf 12013887651) (lf 9372062967922403770396) (lf 12013887651) (lf 12013887651)) (node (lf 48933166948361) (lf 1130512367516958732) (lf 48933166948361) (lf 48933166948361)) (node (lf 2040009) (lf 891809487940616200) (lf 2040009) (lf 2040009)) (node (lf 3441003) (lf 855768595756744730) (lf 3441003) (lf 3441003)))) (node (node (node (lf 221195) (lf 1008900883859898412) (lf 972878685588357156) (lf 221195)) (node (lf 1433647) (lf 8486511180285328752694) (lf 1433647) (lf 1433647)) (node (lf 14295916691) (lf 1130500274499485732) (lf 14295916691) (lf 14295916691)) (node (lf 1040503) (lf 6272631652368769122316) (lf 1040503) (lf 1040503))) (node (node (lf 1220629) (lf 116555346771979) (lf 891820490707484740) (lf 1220629)) (node (lf 135801968320663) (lf 1026930673317609544) (lf 135801968320663) (lf 135801968320663)) (node (lf 136354006204616) (lf 1130511271360757822) (lf 136354006204616) (lf 136354006204616)) (node (lf 3260685) (lf 6493992585651732906004) (lf 3260685) (lf 3260685))) (node (node (lf 103914386186381) (lf 7379517370382741323804) (lf 103914386186381) (lf 103914386186381)) (node (lf 13356277955) (lf 134699569741832) (lf 13356277955) (lf 13356277955)) (node (lf 6913040483) (lf 936831191234035720) (lf 6913040483) (lf 6913040483)) (node (lf 3342663) (lf 6493992586751244533782) (lf 3342663) (lf 3342663))) (node (node (lf 125355869642884) (lf 864785693569187884) (lf 125355869642884) (lf 125355869642884)) (node (lf 1663051) (lf 138001058529300) (lf 1663051) (lf 1663051)) (node (lf 7315742821) (lf 972881979022753800) (lf 7315742821) (lf 7315742821)) (node (lf 3408249) (lf 999900282681540634) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1204357) (lf 3506559) (lf 972870983906312224) (lf 1204357)) (node (lf 162730942431240) (lf 1144008871808548908) (lf 162730942431240) (lf 162730942431240)) (node (lf 5436383245) (lf 1130511268676403222) (lf 5436383245) (lf 5436383245)) (node (lf 16040911023) (lf 1071975465952673800) (lf 16040911023) (lf 16040911023))) (node (node (lf 774704907278172292) (lf 1035927978913873974) (lf 936849888703545382) (lf 774704907278172292)) (node (lf 16040583343) (lf 9371846814931498893376) (lf 16040583343) (lf 16040583343)) (node (lf 9002984002601856041108) (lf 1130512369261789222) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16711884985) (lf 972878683977744396) (lf 16711884985) (lf 16711884985))) (node (node (lf 86871553228934) (lf 139647037456474) (lf 7969876249829001691198) (lf 86871553228934)) (node (lf 12953559197) (lf 8486529211176512684116) (lf 12953559197) (lf 12953559197)) (node (lf 794717) (lf 1103500669920936016) (lf 794717) (lf 794717)) (node (lf 3293473) (lf 828759098391920660) (lf 3293473) (lf 3293473))) (node (node (lf 6375858207) (lf 9371846795140289593372) (lf 6375858207) (lf 6375858207)) (node (lf 1026937276696404162) (lf 134702925594632) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 130307497435301) (lf 111055640723464) (lf 130307497435301) (lf 130307497435301)) (node (lf 3424599) (lf 909828289865531414) (lf 3424599) (lf 3424599)))) (node (node (node (lf 2483101701) (lf 85771235835932) (lf 936857579513495584) (lf 2483101701)) (node (lf 59926672416811) (lf 7379562420672666271798) (lf 59926672416811) (lf 59926672416811)) (node (lf 7449862223) (lf 1130512368456482842) (lf 7449862223) (lf 7449862223)) (node (lf 974947) (lf 8191020978444014092300) (lf 974947) (lf 974947))) (node (node (lf 1695919) (lf 105562176831552) (lf 7969786166841337839658) (lf 1695919)) (node (lf 12282388643) (lf 1026926275271098432) (lf 12282388643) (lf 12282388643)) (node (lf 1777753) (lf 1130517867088445482) (lf 1777753) (lf 1777753)) (node (lf 69826975227999) (lf 7674521155976508391444) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 1261056276323008520) (lf 1035953265466703883) (lf 8781560015069509140550) (lf 1261056276323008520)) (node (lf 140200551833775) (lf 125351439925338) (lf 140200551833775) (lf 140200551833775)) (node (lf 105785658228184424664121374) (lf 936825693675814920) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3309873) (lf 7969876226739257507860) (lf 3309873) (lf 3309873))) (node (node (lf 1335331) (lf 1008892085552283676) (lf 1335331) (lf 1335331)) (node (lf 1035937878814244998) (lf 1130488178260787212) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 131407143297191) (lf 891803990382395400) (lf 131407143297191) (lf 131407143297191)) (node (lf 3514795) (lf 7674755344256643710998) (lf 3514795) (lf 3514795)))) (node (node (node (lf 73735) (lf 819749699241558060) (lf 7453250307880231714852) (lf 73735)) (node (lf 103915728511141) (lf 8265096208204882935862) (lf 103915728511141) (lf 103915728511141)) (node (lf 14027448521) (lf 134703730999328) (lf 14027448521) (lf 14027448521)) (node (lf 1859763) (lf 8191048000041778364428) (lf 1859763) (lf 1859763))) (node (node (lf 1204243) (lf 109960491778120) (lf 1071957878195994672) (lf 1204243)) (node (lf 105015777091751) (lf 1008916274136957000) (lf 105015777091751) (lf 105015777091751)) (node (lf 8120901717) (lf 1130534360165761072) (lf 8120901717) (lf 8120901717)) (node (lf 3195139) (lf 747678904554356756) (lf 3195139) (lf 3195139))) (node (node (lf 18143888236557) (lf 139647037456490) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115557171377) (lf 1117015860944126048) (lf 106115557171377) (lf 106115557171377)) (node (lf 12986944728738332016672) (lf 999880487445102600) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3522875) (lf 7969687076654419230742) (lf 3522875) (lf 3522875))) (node (node (lf 368677) (lf 819749696221659180) (lf 368677) (lf 368677)) (node (lf 12101460473106039095304) (lf 1130525561656688652) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 59930565173291) (lf 104465953177608) (lf 59930565173291) (lf 59930565173291)) (node (lf 3285391) (lf 972862187813208090) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1269899) (lf 1035922481624170540) (lf 7305793448880598712356) (lf 1269899)) (node (lf 7449485359) (lf 8486529194683838267446) (lf 7449485359) (lf 7449485359)) (node (lf 12544200349672429731860) (lf 1103490771363348516) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 974903) (lf 7969732107153134878732) (lf 974903) (lf 974903))) (node (node (lf 696341) (lf 1117009265149542484) (lf 999906881764573252) (lf 696341)) (node (lf 9076626847213796245654) (lf 9150620998433449492552) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 52233044189211) (lf 1103500668712976446) (lf 52233044189211) (lf 52233044189211)) (node (lf 3244303) (lf 7453223277486374420500) (lf 3244303) (lf 3244303))) (node (node (lf 846763051944411276) (lf 8486322014807327686684) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 13624729795) (lf 134700240912392) (lf 13624729795) (lf 13624729795)) (node (lf 15369789635) (lf 84664543035400) (lf 15369789635) (lf 15369789635)) (node (lf 3195211) (lf 6494001593950499291158) (lf 3195211) (lf 3195211))) (node (node (lf 6912663591) (lf 900814489514475564) (lf 6912663591) (lf 6912663591)) (node (lf 7181393995) (lf 1130517865612050452) (lf 7181393995) (lf 7181393995)) (node (lf 7315693613) (lf 936856480001851400) (lf 7315693613) (lf 7315693613)) (node (lf 3506553) (lf 7969885237237047148570) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1335431) (lf 774704906874748956) (lf 108863999754272) (lf 1335431)) (node (lf 3020251171) (lf 9150593961442522431532) (lf 3020251171) (lf 3020251171)) (node (lf 12249124504285399777292) (lf 1103500666028621846) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 140203773452463) (lf 666609712812425228) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1187975) (lf 1116992772206690358) (lf 7453340380972290916390) (lf 1187975)) (node (lf 4362477613) (lf 954868681233039424) (lf 4362477613) (lf 4362477613)) (node (lf 6376071239) (lf 1103500667102363686) (lf 6376071239) (lf 6376071239)) (node (lf 25502253148) (lf 7969885229540465754124) (lf 25502253148) (lf 25502253148))) (node (node (lf 2214780949) (lf 1026943867054456843) (lf 7674755366246876266558) (lf 2214780949)) (node (lf 4362592311) (lf 1035944469642133588) (lf 4362592311) (lf 4362592311)) (node (lf 761885) (lf 1103512765085892696) (lf 761885) (lf 761885)) (node (lf 3408169) (lf 882806691967041556) (lf 3408169) (lf 3408169))) (node (node (lf 12819095703) (lf 8486457122796149047324) (lf 12819095703) (lf 12819095703)) (node (lf 1026937276495052932) (lf 134703462531080) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 56631493189671) (lf 765702099425329160) (lf 56631493189671) (lf 56631493189671)) (node (lf 3391835) (lf 1071957876451164182) (lf 3391835) (lf 3391835)))) (node (node (node (lf 4630618117) (lf 1026906486276390940) (lf 936859778536783904) (lf 4630618117)) (node (lf 59926403915789) (lf 864791191127326774) (lf 59926403915789) (lf 59926403915789)) (node (lf 16040730831) (lf 1130522264061280282) (lf 16040730831) (lf 16040730831)) (node (lf 2023669) (lf 6272568601973985820684) (lf 2023669) (lf 2023669))) (node (node (lf 2214731789) (lf 954873081494143048) (lf 972878685991010346) (lf 2214731789)) (node (lf 2523156) (lf 9150620994035402981440) (lf 2523156) (lf 2523156)) (node (lf 729173) (lf 134702523875376) (lf 729173) (lf 729173)) (node (lf 1720444884563640414) (lf 6125012668180596998164) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 6107144219) (lf 1117018061242564708) (lf 8781623065464292442182) (lf 6107144219)) (node (lf 1144019871287656606) (lf 1117019159478976602) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 123160269275294) (lf 81366008102920) (lf 123160269275294) (lf 123160269275294)) (node (lf 3473717) (lf 8191246162823429537812) (lf 3473717) (lf 3473717))) (node (node (lf 6644097059) (lf 1026906484061798428) (lf 6644097059) (lf 6644097059)) (node (lf 44535120453701) (lf 1130494775330652172) (lf 44535120453701) (lf 44535120453701)) (node (lf 16711999717) (lf 792726996127137800) (lf 16711999717) (lf 16711999717)) (node (lf 3457381) (lf 7969930271034297679894) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1237127) (lf 900814492802809900) (lf 7453277329477995986980) (lf 1237127)) (node (lf 103915460010125) (lf 9150539923744552026166) (lf 103915460010125) (lf 103915460010125)) (node (lf 15101206673) (lf 138003205521440) (lf 15101206673) (lf 15101206673)) (node (lf 2007269) (lf 765688905285763084) (lf 2007269) (lf 2007269))) (node (node (lf 10403094675) (lf 116557292978260) (lf 7969885249331675054128) (lf 10403094675)) (node (lf 135802102669479) (lf 1117002666804461640) (lf 135802102669479) (lf 135802102669479)) (node (lf 8120901705) (lf 138001998348358) (lf 8120901705) (lf 8120901705)) (node (lf 3318163) (lf 855765297221861396) (lf 3318163) (lf 3318163))) (node (node (lf 18143888187405) (lf 6715389547731715719196) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115624272048) (lf 9371981942711529554020) (lf 106115624272048) (lf 106115624272048)) (node (lf 123710025179345) (lf 738672804676943880) (lf 123710025179345) (lf 123710025179345)) (node (lf 3375425) (lf 792716001010778134) (lf 3375425) (lf 3375425))) (node (node (lf 6778363941) (lf 819749697295401004) (lf 6778363941) (lf 6778363941)) (node (lf 119311039013063) (lf 134700106776596) (lf 119311039013063) (lf 119311039013063)) (node (lf 61030076604459) (lf 114361557975048) (lf 61030076604459) (lf 61030076604459)) (node (lf 3359091) (lf 828753601236353050) (lf 3359091) (lf 3359091)))) (node (node (node (lf 24740957921293) (lf 1144008872412823596) (lf 8191246171619522560036) (lf 24740957921293)) (node (lf 4228243495) (lf 1035927976967716918) (lf 4228243495) (lf 4228243495)) (node (lf 121510599237843) (lf 1130517866685792292) (lf 121510599237843) (lf 121510599237843)) (node (lf 17114783975) (lf 828755799320117260) (lf 17114783975) (lf 17114783975))) (node (node (lf 85771907383428) (lf 123154631229530) (lf 999907981276201030) (lf 85771907383428)) (node (lf 12886417590) (lf 9372062992111659581512) (lf 12886417590) (lf 12886417590)) (node (lf 50033349713947) (lf 1103490773510832196) (lf 50033349713947) (lf 50033349713947)) (node (lf 3408153) (lf 8781388850795878055956) (lf 3408153) (lf 3408153))) (node (node (lf 8117414155484147122316) (lf 864776896402423836) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 15235375299) (lf 16441933832) (lf 15235375299) (lf 15235375299)) (node (lf 1035953273856082082) (lf 855768595756695560) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3490125) (lf 7969741119849947774998) (lf 3490125) (lf 3490125))) (node (node (lf 819750800901554310) (lf 900814490588217388) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 13826089098) (lf 1130488178931875862) (lf 13826089098) (lf 13826089098)) (node (lf 15906676909) (lf 909835981346619400) (lf 15906676909) (lf 15906676909)) (node (lf 3375485) (lf 8781559990880253329434) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 1597579) (lf 864776894657298443) (lf 122058139484192) (lf 1597579)) (node (lf 783720904639398026) (lf 9150611975841031946284) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5436465223) (lf 137999044313114) (lf 5436465223) (lf 5436465223)) (node (lf 1958097) (lf 6493920523659648335884) (lf 1958097) (lf 1958097))) (node (node (lf 1302667) (lf 954868679756480523) (lf 7674737338654227218470) (lf 1302667)) (node (lf 106114751783085) (lf 1035933474257322048) (lf 106114751783085) (lf 106114751783085)) (node (lf 5570617367) (lf 1130534359494672422) (lf 5570617367) (lf 5570617367)) (node (lf 2007277) (lf 6051207677487115059220) (lf 2007277) (lf 2007277))) (node (node (lf 5972959255) (lf 123152416636939) (lf 8781623061066245931070) (lf 5972959255)) (node (lf 8523341879) (lf 1144030862041235540) (lf 8523341879) (lf 8523341879)) (node (lf 1826911) (lf 693631310173929480) (lf 1826911) (lf 1826911)) (node (lf 3244331) (lf 972878684514615316) (lf 3244331) (lf 3244331))) (node (node (lf 2214846493) (lf 1008892084881145884) (lf 2214846493) (lf 2214846493)) (node (lf 5302198343) (lf 134704133701640) (lf 5302198343) (lf 5302198343)) (node (lf 13208400238163494748198) (lf 891802890870751240) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3539291) (lf 7674728322658879438870) (lf 3539291) (lf 3539291)))) (node (node (node (lf 10000375941) (lf 85769020735495) (lf 972891874627551264) (lf 10000375941)) (node (lf 97318390292645) (lf 900819987072614454) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966972615) (lf 137999715434528) (lf 14966972615) (lf 14966972615)) (node (lf 2056439) (lf 6272586616372495335436) (lf 2056439) (lf 2056439))) (node (node (lf 5435957257) (lf 1008916276754251848) (lf 8191264189316566958122) (lf 5435957257)) (node (lf 34638307581975) (lf 9372062987713613070400) (lf 34638307581975) (lf 34638307581975)) (node (lf 8120901705) (lf 1103490772168654896) (lf 8120901705) (lf 8120901705)) (node (lf 140204310388959) (lf 7010456383720266088468) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 87421711769747) (lf 1117019159478976523) (lf 87421711769747) (lf 87421711769747)) (node (lf 1581121) (lf 1144050653250650202) (lf 1581121) (lf 1581121)) (node (lf 139652943691934) (lf 792714901499052040) (lf 139652943691934) (lf 139652943691934)) (node (lf 3408183) (lf 7969930269934786052116) (lf 3408183) (lf 3408183))) (node (node (lf 15235063971) (lf 9150620974244193681436) (lf 15235063971) (lf 15235063971)) (node (lf 44535120453641) (lf 1130500272888872972) (lf 44535120453641) (lf 44535120453641)) (node (lf 16711999689) (lf 972870983906312200) (lf 16711999689) (lf 16711999689)) (node (lf 3424615) (lf 738675003700281370) (lf 3424615) (lf 3424615)))) (node (node (node (lf 139273) (lf 94564040146955) (lf 882806693040783396) (lf 139273)) (node (lf 8707655931444491223180) (lf 100062672404534) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6107603027) (lf 1130494776941264932) (lf 6107603027) (lf 6107603027)) (node (lf 8121147495) (lf 891789696731185164) (lf 8121147495) (lf 8121147495))) (node (node (lf 12013723795) (lf 1008922874092453972) (lf 891817192172601406) (lf 12013723795)) (node (lf 100617327796375) (lf 1008916274808094792) (lf 100617327796375) (lf 100617327796375)) (node (lf 136904298930377) (lf 138002669437008) (lf 136904298930377) (lf 136904298930377)) (node (lf 3547567) (lf 936830091722489876) (lf 3547567) (lf 3547567))) (node (node (lf 10478164980977407000588) (lf 8264916049926136627228) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 5033730115) (lf 1117019159479009382) (lf 5033730115) (lf 5033730115)) (node (lf 123709958095056) (lf 855766396733407240) (lf 123709958095056) (lf 123709958095056)) (node (lf 3522881) (lf 936831191234117654) (lf 3522881) (lf 3522881))) (node (node (lf 125355869642914) (lf 864785692495446060) (lf 125355869642914) (lf 125355869642914)) (node (lf 14027399365) (lf 1130494775867523092) (lf 14027399365) (lf 14027399365)) (node (lf 13355938164705535279146) (lf 882809985133166600) (lf 13355938164705535279146) (lf 13355938164705535279146)) (node (lf 3506547) (lf 882806692369694746) (lf 3506547) (lf 3506547)))) (node (node (node (lf 3020136461) (lf 900819990092513334) (lf 7453250308979743342630) (lf 3020136461)) (node (lf 11879702695) (lf 1144014369366818870) (lf 11879702695) (lf 11879702695)) (node (lf 121510330785941) (lf 1130534359360454692) (lf 121510330785941) (lf 121510330785941)) (node (lf 2039929) (lf 8191120057635816423436) (lf 2039929) (lf 2039929))) (node (node (lf 954848892909928580) (lf 126452897726554) (lf 999910180299456586) (lf 954848892909928580)) (node (lf 136352328261814) (lf 116555346821204) (lf 136352328261814) (lf 136352328261814)) (node (lf 12765561280206010400794) (lf 1103496271203270726) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3375389) (lf 7674593213570546450452) (lf 3375389) (lf 3375389))) (node (node (lf 2214846487) (lf 9150449837458353291292) (lf 2214846487) (lf 2214846487)) (node (lf 6778593349) (lf 134701314785288) (lf 6778593349) (lf 6778593349)) (node (lf 1603336999258325028) (lf 972862187813158920) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3375445) (lf 8191120063133374562326) (lf 3375445) (lf 3375445))) (node (node (lf 8486322024707295297670) (lf 8412670155297269645356) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6241787979) (lf 1103473178237517846) (lf 6241787979) (lf 6241787979)) (node (lf 61030076833839) (lf 1071965570347876360) (lf 61030076833839) (lf 61030076833839)) (node (lf 3473789) (lf 972867685371379744) (lf 3473789) (lf 3473789)))))))
set_option maxRecDepth 524288 in
private def p39603 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3274366853b0e0e15040d6526780c6019c0348c231902064c93352a3817a2e02950d249253f3004620811d17014a762eb8c90a53710a42169299992246546475297856a473c1835295900e1d1292dc0bd0172496c9368b68a52702b419e529180e60fda947c0c1017a2de2946c2b52517479c341528980da022a943c17f030a307a942cc910b3233f2372c7f50dc94a0e6118c330b32465461751698c6a1a5c8b487d68dc31b8435d52819a0249e4688527f8afa48a631a92290f6149f602080868e231c4493dc7f50e3949e621f9268a4db10c49365277885210b467e47678ece1b6604986d90de949d63778092a4e71f8c3b2527180a60154647526f835e089a936c06d07ed49ae34e86930c9618fc1778359066949a6349853ea4cf47fc1438021044d4996214842d24c7330c8ca8cc0a4ab175c1b084f507e549368ca8d04a4933394924924d24c9494e93184231741494620d872ea49b48ec911828b00b21a7434d8693059e0cf40fb809f015a05ec0cd8193004a06bc0dc817507f649349288c45184e2efc6338ca3199a330c0a784f504622572928c05124aa494c928822b045a2ed2929c05124a631ca92ac69d0d3605d45dd8c63184a310c6568cb3046a053c27a895ca49b065c04f9223249a300a924c28b00b249240dc925524cb49940cb8c09171a0474624526585161a743499208a4c709bc92d872f81261bcc14e86d78dae1cba930c1850312306a92fc5d71825497603380691849496e06280bd1741493e0dc804103b94926145869d0d26492419c833d059e0d62924d249051601640cb925b03ee0b3c927525b97fa30fc08e8b7ca4b30fdc62852578516016492ac2cf03ed494e103822b173a494613a80690852175c505821d0e3a1b4437680930182307c27a8c58a49f32e41038b8ca49b00849168025015a066c0cb83fb180a2ff45fb8c13183608ac2eb84f51415492634e8699051601b4922825d2491492e34e869301324822924c01100da1a64923c62d0192022a922c1c1044d490e349834d059e0cd2920c33f057a0cd291fc06d011148f63fa86fca4771a7434c923984c209940388287246948de13292358376089a919c43b0a7d48ae3fa86ec99cb48ac672521f8126487c383522f80de051290bc64b0c7e015c02c82ef242d48ae91580a7245d48c604c82aca45748ac917cc5b175648c40cb922ea4631a4c19e82d1245f047460e522d832647fa915c0ab2456316c5d58123023a2fd460e80d5021948ae1688c1d18b604745d55229900e1f5a911c0712445460603991808e2b1b5c38a47c590121fec3e2522785a20432912c71501261b5c3795223850e088a0efc1df0022079a910c06f01ba052290fc7f30dd5487601f8086a43710ac21392199a0e465468652178d260294053833ca42b1a4c909c09901360cf2908c0590516483e0dc81f6a41b121c07e520b80b20a2c0dc81f8a4130d6419c52078cba1ae48acd1590d01481602d8367075d480e009802503b9480633286b90dc3201437087f78fee1a5a8ffc06f0291456e21f853e866f19748ad4335866e02ac19a51fd8d260a3c30c91fb815a0ce23a1c60b0d8d1b7e36f8742a3f30c1c3a286e10fca1a0a8e7d1cf0e8947de0e181c50ca547d60f78f76a3e711bc3c386850dbb1b743f751cb8a1e472a8f8c511034a15328f7c65f0d0147b609b815aa3d7197435d51b7a36e1d128f4c2b723cf1f9c399c7fb0e651b6e36d87e90d0147963f486db0eb60d0a8f1c7e50d09478633583a1094d477e33a865505ea1a428eec1bd004d1d5e3708756a3b719a435d51d983560d128ebc7570e7b201c39e51d58a961e043fd87a8a3a7069c1a247358e6a0d1436d875aa3a320148e7c8070e61473615b91858d2e461439a51cb8896152a8e4c1090589471e0f782c28fb71f6c31a47838fd61e0a3cac795100e1bfa8e2c6930ce21b1a8e1c739025e1be636e86f8a38301842608d68a37f0d3431686a50d1e158a8dec79d0f5e1d328ddc77f2373201c3ca51b7900e1f928dac6db0e820b123c5c8070f151c0638091b38fd61cd28d8c2ab054602c28d7c61b0d5515de01080230aed46b633784bd021212a28d5c30f0d5546a61428220a34f1a048d2c54b23471fa43f587aaa34319a418d82c2a33f12cc8cec45d08d9466e0078023072146660238398843f06ec123821ea32f036407b519580e610e41b783faa327035407b519181ee00840f1518f8132027429b518d8d26462e18686aaa313016c1d545a98b4216a432951878d2e1ed48c2c7eb0ff906f60de81bf0ca5460e02d84390755460621d83faa2ff19c429a517d888602c28bdc0db08d11e863f987a0a2f319543388690a2ef1fcc3bc51758aaa1aaa29ccb9d09ea2ea21fac07306d20fd229ac539015a14d21fac43107e945ce34b83430ff21fec3ac51718cc61354342516f86221aaa8b6c50907de17a427c916b8d2e1e548b4c8070fed459e1448222a2cb17a41f785dea2c71a0c2be91618fce1ece3fd87b2a2bf14242f882390d2e1c9c3ea87fea2bb14241f784fea2b71a0c35c91598fca455e4038804a2ab19842618684828703940a1515389a21a1a8a8c6630d09453e2328467004d453618b8304a297070414281fea2931414290914788c213e28a2c4b9089644fa8a1c4bb097e2a128a0caab09722a3289fc3a10795) (ReplayFast.packedGroup 6 0x14949758c1c97bb1a74966831523420d524a7d2210d3a4b3418a835517fa073c15389d6827f488434e92cd062a0d544a78693063e2f7409f8c0123f24c045fe413fa4422f749848099063e01bc34e92cd062a0d5434d813f028e05e4983806f0d3a4b3418a835500824c2e128808a827f02649108bd300de1a4c007813f260e27140ab8bad04a2021a984d22117ba1a74966831506aa253c8ff8021260a30048d0930797fa080c5b8530584fe07da96cc683258f1a5c3f387fb0ff12f7691082bf258e1a74966831506aa253c8fc930525b2073c5ee5305854e4b32981c7370e371f5438d5301839e0a9c51552ef986e307c5ec922125de2fe297fc179028d30de31c894f259a0c543498c3700de488496780d7028e47fc0a580ab02f6065497f9301023a31640848a7f14be1ad429292eb18b54c0634e92cd062a0d5434c8b6926020afc5c091f9248a2df45c2826304624b62980cba9259a0c543498a7f14be1ad42928bab25d74bac53452ff975a2fe460d8b7100ca02dc02792dd0d264bfc53f852d14bd4bfe349831d063e2cf4290852b243f487c0d652fd8f9e1bc297dd2fb17f204a45b852fb8242047c5bc4c199832315c08e8ba4929f1a4c4a7831f112530de97c8bf716ea04846148c370d1e0bf297cc05701aa0442975c69d0d360d54311855ea5cb117c267850723e51b7636e8786a3f309fc9074757a34615323a2c693069a0cd231cc639039a4a5a31cc7450d261d5c31c92e523f2064c19e8287146e0d3434e869904ba275c0e79296a3f328dc1a692eb05160a3c8fc86cca5d7297c3498a7f067a066c2968c38a5cb1d1497592e518911d1666992f50c721a4c53f83070e8a201c39887e5056e494c53e868f023633c2929c65d0d0547e69298c26a34301bc0a481450d3a1a6c010800f01ae077412881788d9b1b34642479790121d063fd87968c7318e433491a1060e1d143a4874f100e1fac3b087310e82204415a82c303a607bc8fc92fd0d7547e68ed91f90b6e14b459a51f98a5a2cba8d0c66923f118e6349863916ca198c8fc46398d260c1c3a288070e6218e46698c2903260cf4145828119124c0465c46398d3618e43498649056e039c0778b1f0d1e12323abc69325f20c1c3a2874f100e1d8439887e510224bec97f8757056a074c2e08b5a8eaf0c1c3a487eb0e821d1440387310eae4684980c20105694bfe3498b6523b64bf63498b650a5a2cea97dc6630d054be6349833f066a30ac03792f525f233cc0ca814901ae2fa408b8c4aa5f3297c349852d14fd1fa63f587e8a5ef1bcc04952f59856488460552f388a6158a978d1e725c54bbe08c8b78a5db14fc21a8562a5d73024974d22118514b9e40487fb0e8e0c1a3c0c7fb0f014b9608b8c2925722f9a971c117056d4b861fd8ceaa5bf089c65352dd867e4b3296dc69314560c644f352d98d2628ac18f89d6a59b1a4c9668317063e2af2966c69314fe0c6451b4757a59a0d0c3ab8744a5af199c29486baa5ab33ac2148cf4a5a301bc96852d383260cf2968c2250446008405591fea443064491052cf80de035c0b08146a59b0c7c18352cb823a04645ec4805900e20148f55209984a175c61941e78526482492481e7191208145c6526b8a722dd2904d26b0d260a3c0f3869d05264822935c28f03ce0a4c34980ad032e066c30c926b0b5e335c67184a318114aee21b80b0a54709a41358c80a53f32cc2518caa83cf0a4c0f386cd051e4b1494f81e705261b3495d828f258a4a1c911925d0d260cd419e833f015a066c30c85a7180232049518c9d00a209a439792998856109c94c52c98a5a306a963c11717bd4b16349819705a20cf295dc2930d9a0a3c3498193245a0cf4010800f059e2e040ee8c5f840e317a94fc2cf253d4ae606b922ca43b026404f921c97bb2f7408b8bfc83cf079c0079227040a4a945bc8b71008a4abe08b8b6c83cf4ae40f3922780ae065c91341e7a4464ae4916925d255e0a3c94792bb04d6014c10292a516f22dc408f8ba50d1e079c180833f0b6a4b0e3499251a4a21862960d2b118854ae601092b8a5774abc147869302f60cf416892baa57f0fec95ec4310c594abe368817b255e4aee94391ff0042003c95cc1dd25494a1e9438bf702fa2fe2957c6d102f61a4c1689221067a02bc929818902fa14fc62c5253840a2dd2923c17b188605f40bf8c252442300a368c2930da1490610e809324561c7236ac19b0a7d1b4667286cd040a1b44214842d107d1b4667286cd255e0814060805304de4ae45c2806901261bb437786d10daa1c74389924124a608b45b4806d248d494e0298ce504de01a404986ef0daa1c4c37686d10e3a06d4349821d0bae20fc2cc81f1057a1cbc19f8334a48f4a9434c8041248d49060da806900a609bc3498229247608742eb8b9d107e49b42cc9253248207c295cc071050e088c91d824925494ade08e8bf6a56b047460952b3995a465465552b1823a300a957c6cd040a2de2956c1b50b3207c2955c7e30e254aa66018be102322e12953c0bd01722da2952c201040a2df2950c19724cf0b44089c057022520fe5ce919517311b36672826f24921a4c95192672542015c0cb82d1066a0cf419f80a1015e0a1c640810d2442308c620817d25361a7434d8693004603541fd8bdf02e632440a685d7107e269404984f50dd6)) (q (ReplayFast.packedGroup 6 0x322c96f8ceb09ea175c10e8b3d07e61abc0a8534d8606312a62bcbd9032e0fb405580bb017a02d460f8c4b26fa31125eccc570156027c6008bd91806089c0dd820317f92f6662b8c0117b23074102862118092f6662b8c0104e24d8c60d934d26ea0fb45fb806702f6013c3498bd9182613d42eb8b3d0d5e2fe405d80930dda1fd437e871d0ede08741f981518be200141b1836522d2054409e536398ae0fb40cd819918162fdc6008205040630145fe931926c54dd6055809f035e06d41138c02a6c70c0c6014c57823a4d8c9ba8c56a6fb2ec4996937b8606310a9bac3ed26ea307a62cc5d7194d315e08e934118b2315c9b153418336312a62bc2051892311424c8c570d1e4d029bcc7fb0fb218d29bbc30319654dd61028203188a0c0c9aa4bd3862e2f4a518c69314620c7c5525373808a03da9b8c2a706a94dbe1818c80a6d702b405586930b76186296fc0ab013e06bc0da92dea6d3155c29a4089829a053c5f48bc3007e0222985c02b26154d462c98618a617053c0405245996a4c6463f4bd9815a027c1fb43ed87da4d449b19351015a02ac04f8693263e4da462d921b17b1316e034806b09464aca5ecd31f26a22f6408e8c4297b34d440c9922102f6027c0278c5b26160474625936b17b209cc01580d70126051c375814b0fe61b8c04082290462491461f4c5b81764a3c05a8c5b18894db6139826919754dae5d892cf17b1316e0988523017602fc6298bb124da316c6285245837249140ee5369a6a206549a55367815a02ac34984250852341468c93658b5e18629b1c11d1881486e213842f0856486c30c85af07ee33f29b0c27b1969316e2eb862318b54d7e08e8c50a41f02ac052920ea6bb0eec1d3535b8b2607e29acc54908994d4691083ed18024c7c60181310a4602b404f934f183a175c1fb8c12a69f02b4055869314db169c30c43ed8262148c0ca8193244205ec055809f009e29b45fc8c0b183602ec13b934d26b24d3c9a88093175a1bac376802b0fe61fd437186cf04062ff498c8c03036a0fb40a3814b043202029acd22114da0814602535381764a3c6224a6d94da081408e8c44a697047462c4c77885e486a536c1310a46064c101935314da04749894bd38d260c645314a6d84064d2c0988523015a06545e992210326192c31f81e905e629b40da8069013e175c63b83f71a1531de13b8bd302f6013c21780930dde1f8c38981f10b3204746289195189929b634d869326aa4d6434d869318fa18843158c7f14da31da9acd319196618843158cb5195e29b62af86b50a9229b29abc7cf0ea14d566219319187d4d2e05d80bf0c56314a5e9d34b17a54d4e6359319194e02b404f862119ea175c1fb8cea97a7064c9108bd3040a4d225e9d221032a306c9a68193181609dc5fc80bb0262148c0bd80ad0156027c027934f01261bac3f986e326a22eb4015930b17a6035c0a3814b010208a41fb92d11826300c20185d7182a188c60e43eda44202b404f8023019e0fec00483ed18254d469108bf9259e048c5e9534f80d20194601932d17594d36213842b18264654608534b83260afc08e8c4aa69332ec15f8c04a68f1a4c14092d2a4570024049922b0d9d4d163d287208223192c31f8123023a2f9c60480d500ae043c088819705d5319e6338ca3246b01c491a534385a21d129a0cc4b069a0c0299fcbe119664cf606a9338a63306ec98c533b80ae044299cc0570332043a99bc30319694cd60dd8260a66709f464053318c423212997c0d5244d4cb6036824304454cae1f084e6a653494c8f3d1e705694c9e020824903760772992c6ed012545de049844d22ee1baa991cca326430c0c65d531f80e230da98ed2ef068d4c6e06382aca63301c411f8224a61704649855317869a0bca97dc1b924ad306697d8c18a62b19fc17e410d80ae065c086530f8a0a118429084faa61b14845a352ff8d26064c1408338828b01bc34e869b04fe0ab404c80c7028a4ade8ff80d702f1496614b8346a48b01bc34e869b001e011402092fe92a30c641a14523809e18e4910806f027e0af4325863f0d264adc19f930d015602b40bd8193032a0bcc922805f261e2cf44a89259024604745e992f51836300c06b8273028e0c8c0a587530f4a1bcc38780930a4606b292cc04f00de312c62c8c4304e60c8c3a987a50de6024c2139258a61f1a740c98355032a4c3c6258c590d6a4c4e3108c5aa61f488434e819306aa065408e92f518361ad43108c1ca61b4b2c31c47478ff61d1a965d1ff01ae48849658bd32617048c5fc52b78c72488409f864b0c7e1a4c95b82ed05de064c1458338a56f18e491092fb2622306231cc13f0c72309c60f8b75040a30a461182d5256d18e65ba863926192f5615b873b0ec21fc492946398c722f5406a869d0d364c3c61182031842011407b817500da031c98553118d1e0c02987c13f05aa30a2986cbf7023a307a1d5c05b08660d9c1d553098e421e943745307818e0944156530187b20ec293ec06d018e094493e52ef8fd21d6a36cc6d90ef94bae18c92968c7318e45ba51f9859e0d5261bc1c1050a089a5eec7e724a518e60918c1e827f4bbc09f8c3717aa048c5ba413f8c724bbc61b813f17ba4b2c5b64bdd8c7230dc9778117027d253e2a08534827f1a4c09f8a7f14be48849668315129e2f740ca8c1b0d6a) (q (ReplayFast.packedGroup 6 0x5ec0568099011204f4002934f060633a467a919526c633aa9a7c6f10f9e1e8c6538cab188632cc65a86b50a5e15042a48547195e32c41eb8458811305ec04c809f02964d3c181808918954d3e6538c43196632d435a81a50a5d1bd637a8092a697306c27a8c12a6834d04139827519d24cc467a5341a63e329c655933126b5486e90d92b1249f066c28f8303249d4ac60a8931f2562310a985ccab060633a292ad35b2681486e90d9255256b4d2c60d5255a43613d492a9195256a314292ac19d243b313408e8c10a43705440ce931f0efa065c1818c0e984302b40558c2118ee34149b3927698434cc43118d0508423402607cce919e6465427a8cea8efb4acc27a8cb2833b0fb40a8931f24ba05ec02792990efa067461d8c25271209d4049419d9842486c9c3877d25320fb40a8931f24ba05ec0278c0f24aa024c9a7819d243a339292ad21b270e2f641f68151263e49740bd86ed0fea1bf409e80d32616302a607d21b270e1df494c83ed02a24c7c92e817b009e303c0499255269f066c9a0cca704ea33d292ac151263e0fb40ce8ce504ea4b02607d387181e147c0cd924fa49e4d02607d21b17b205441f6819d2486312408e921b0efa054405680ab014a027c60d84f518260fec9a78369181d486e9c3877d25320fb40a8931f24ba05ec0278103032e486c6538cf504ea024c37687f50ede4e4492a8ceaa7230fb40a8931f24ba1df40bd804f270e4a6467a8ca704ea024c05680ab014a027c93ec3fb269e0da46734c218266308290ec27527193086610819717b205449218c09989204746044c2182964e1c3be929917b20fb40a8931f24ba05ec0278ca719ea312c13a814d029e024c5f48bc30dda49f490e87f518d608a4367871d18414e1e3be929907da054498f925d02f6013c9ad8093270e4e229c7c303271b300c2518cb2a7131df494c815107da02b405580a5013e4e041fd934f06d230b29c3d38707da054498f925d0efa05ec027929926b6024c37887cf0f460c0c65a8caf18864e249588cb30d6a1524297538b890e13aa9c4c151263e02b404f8c43256232cc27a83f719594e1e3158bd8a707128c609538182a24c7c1f6936f8a464d969048c3aa6c7175c1f952b182a24c7c0cc92b0a6c31a4c35a84f513514d6e1399360a69f1bbc3f1876506b6009402783bb26b60e9a3bed29902a24c7c1f6842d187632d4672830319e91dee3bd877d0fc61d543b286f5074e024c1ad836104e60fec65651778a9245da4a7c94f08994cfe9218ce2a617490c6044bd982a22f649858cbb269e4922998c69326c94c2e1f68bd9184e054498f830319452f660a8934f17b14b869488cfc97b30fb40a88bd924924c7c6258c430606307a160c2c122d149de8ca8d0a9843054498f8ca707da4974056809f009e00bc0d98009043a0d6c2eb92e097b30fb40a8931f24ba05ec05580a5009e1a7434c8c212532492431683550db22f64114825d04c206e493681f90b5631f43978341249f047490d4c7da4ee341c2128d0c97b30fb40a8931f24ba05ec027811d0246486c9858c7d249e08ac5ec530ba67e300a927c22d18f9486e6798199181531f6349834106064b6c39789eb0c0230ea631c6eb01252f660a88c63033231f45ec8ce2a41f49b46754c63823a2eb49278bfc9843054405680ab013e1a4c90d851f07da054498f925d02f602ac052804f253249240ce86d9040e483c1a0872f04524c2c610830318c54c2e0dc81f90b6a077a907d20f18d54a669a78150a41f334c5ecc2d5241d1b669b6826d194d05461f6817b0156027c027936317b2065c98586d9184631046458c9d2532019c05d8151190a0d04397822904464dba0a8c62102a11b6636c815126c608143108ccca627169466046d982a217e410293130c4202ec30f86d90842331a36cc3ed02a24e0403385f926264c2c0bd804f0db24cc29c0c621184d4c4e9898c44a66302b434980ab02a2186431085a50c3e33046638549077e1132985c15117b2065c985827704d6188465d530b82a22f640cb8c8b04da4cc20a8cbd9032e054496fd2df04f209ec64552df993e09dc67a415197b2065c055809f02a2327c67a92df196a089c0dd820318fd4b7e1f68303187505465ec819726c60fb40a88c9d19e630e496f9376a49b493468552df8156027c1138c578376080c63e415198ae2f640cb817b009e1a74349842f26160d540a8938100ce024c37787e30eca4b7c9c38c411916324464286b527054e1e0558205270b080c6335383868213d4552538187da4d720a8d30b07da05449aecc23040a309a985c42f18ae0fb40bd80ad013e013c985852318464e0492e8c252412024c2eb919507f61bbc9418c2f06b60da43f18c2d0eca4d729c0c3ed26fb4c641018c20a61705449858c4104064d52985c42f18ae05ec027806701261bbc3f1876502a24b7c37887cf0f461bac3f986e317b2065c055809f27021ad49be84f5195a088c996822926162f229c0c0670156027c6538223265a08a49858bc2a6fb05ec297854926fa4dfe3158caea6fb0fb4055869d0d361a4c9968175034a26a296fc0ad0156027c02783e707f600941ad8369044e32a464092df256505462178c5702f6013c03380930dda1fd43b7871d0dfa2f640cb80ad013e0fdc0a852df8b324d720a8c067085e05ec349934d0606) (ReplayFast.packedGroup 6 0xc0c5df5233886a110c6894bbf833a48cc5df43f780e610ec1fb52338d2602249194bbf833a02246869393270e09ec0c3819d00ce0224027869301261bac3f98779177e4c7c9d593a1a63e1a4c9d093a9811249a29d0c435195e0efc4a74bbfa70e09ec0c3819d276604d45df819d2742456e044869322b6323a9d0c0890d26456c9d44bbf84f6061c9d0806701121a4c5df8c8518e602bc29f4c7380e2089c0dd8c5e977f013c04986ef0fc61d9404486930b324e6429f8435176b0814663413580e2019c0278093033a022413e9319189a088c1138229035e04d493c8cfd0dda1fd436786eb0fe61b8c033804f18e22f1c0178bbe826b019c02780930dda1fd436786eb0fe61b8c5da802f040632445db836102692ed637687f50d9e1bac3f986e300ce013c6398bb506c200ac09ac13501014ece13d8067030e013c04986ef0fc61d940448693195a32049cf93aba2b632aa9cfc0890d2616649cc8caf272f10d429f5387833a34349c35393a4f231f29c3ccb500e230dc64f9245040a333a922ccb500e230dc64f820324894cfe9968cfd083a187c680532d884a107c30f8d08a56b09b413b8c84a53f1a4c14485a50c3134363498089179f110c29f419da56a06745e7830319e6303e6078d0c979f06745e78cb300e630dc64e8bd900e609f462b4bcf833a2f3c05e8ccd017e18ac6884c4d84fa4cb25e7d2b5033a342c5e78cf3189a343664e933f249131360ce8c0f97b202243498281272e0ce25e7c19d179e4c7c9bb4bcf833a4ddc0ce8c9d256a34642148067030e013c13d8093179e2f661028ccc979f01c437687f50d9e1bac3f986e3033a019c027827d265a088c1138bcf045206bc0158bbf81020fac09ac1350011067695a80891a1a06745df8303181e02ec05a80bf17b20a2c9c99248981f067495a8d0d177e0c0c67a827500e631dc0c48067009e024c37587f30ef231349248c0f269a4ec46764c4da56a31dc0ce8d0d177e0c0c6268cf4991301cc94f4c4d811209fc9808067031209d409b8c4d19da490c66f4c4d84fe013c04986eb0fe61c1c8ca80891912313294fd29f27352efe686935f1a1a02249c380bb017a02fc5df9393a602314a9c3c19d256a4e4c67a82751a1a46540398c770312019c02780930dde1f8c389939f275e4e1c9d593b188620fda9c3cc7700ce062467a82751913013c04986eb0fe61de49c346cd8d9a32229d7cc8f27530814660539fa56a31dc0338189033a4e4c67a8275009e024c37787e30e2634348ca808926024ea4296939ea7474d64620539f80ce062413a804f012604dc9cf93a2a75b33a419c834d19ad4ea69d58d00a73f1bac3f9870701124e7c626d3a90a9231329d1c0890d26322c9d18338a73f1bcc3d287d104ea4e7a980c07326014eae13a8089009e1a4c64a8ced036a166419e82bd03e14ea63498ce906720cfc0d68c4ca7270c0c0ce53018862032c9c983faa53f0d6c1fc419d81121a4c0ce929f263e329c145833d05c24b0294fc19d253e4c04143827d274b322c1028cbaa6034a7c9808d0ca7470d34644530180e64c0267acce519e94a7e0ce8d0d232a329c94f8d0d26bf01cc9af529fa53e300c9628ca4833b3434039819d26bf02bc1fb4bbf977e49b4663477d8d3218b20cecd0d256a06743be9285a63e31dc0338189009e4d6c04986f30f4a1f4465a86b50c12164c02c8073250a07e20cec073011202cc05e80b5017e06741138017016210c4663932d17991df695a8d0d00e64d7c98086b5256a31dc0338189062a4b7c02780930de61e943e8877d19024e7e2cc8608a6bf01cc65a9301844e4a1601283f89a1b13d49af93a309ea4e9495a8c7700ce06249af8267009e13d413e8cc3017a028461b8d0d050e33ac35a80af014e4e7c9d3859326024a129d3c0930de61e943e88608a74b0c0c656539fa56a13d49af939f195a0c0c9d1cceb05160a049d0cc91040a330a9cfc69904fa18b29afc4f501121a4c1f68cad273e0c0c675833d05c24d7a9cfc0890d2632441818ceb273a0ce21f6c07107d94e761028cdb069a330a1f6cc3707d94e6620e804f06c24e629cdc04f27330efc1d35397869a338a62bcc3718ad2efe05e80b5177d4e568d8834d242d4e060388227002e1a7434c80710446089c05881bb27014e1e21080bf269b0efc290844ca56b4d349c392b4a72700640585387a5324e1a9c8c22b03cd4e1e27a934d26bf4d7c9a5534da69a4e1c679828f258a338a9c4c403179d4e1e1818cb300e230dc1448c57844e315c64e534d89ea4d3494c8ceb051e4b1466d5381819209929b3c0710512089c012843d07f54d3618184f525324ac66568071186e0a241f6529980e610f41fb43ed844e32440dd8151840631ca044c3ed011202f405a80bf02a2309c5d78c3524da188c9c0524f8b560ec290dd3311982188c680520f9a32128c60e4bd999e633b45e184f5241d06766598bbb195e13d49368cac82a3022405e80bb02a231140ce92431891067604480bb02a24c7c9a68c42811305441f680ad015606740448c2f232a4cc49c0408997b2493c0444bd9a56202260a8931f01124a6405580ad033a4d04672827517b230869218ca481134a640a88bd9033a308490d83ed263e49740bd804f01260224921819718114d3e98f8ca481131bc43e787a30dda1fd43b786fd24ba)))) (q (q (ReplayFast.packedGroup 6 0x13c34980930dda1fd43b78c0b194e33a467a9195087e33ac67983ff8bae4e3c59e836306ca1abc1ff840122d1302e088931f0c424954033804f01261bc43e787a3129e04d45fe8c0b060632cc21f8caa98174c7c5e3c6b50a5e0c0c2a48c42929f04440448bc7030e06144a78c0a978f044498f862124aa04d4033804f01262f1c37687f50ede31246798cf5087633ac1b0938e9893044498f862124aa019c0278093178e0c0c5f7d31f19661bac3f9877927412f1e310811101122f1c5f7894f929e334a5f7c4a318152f1e223839b0a3e1114181811104fe4a124a7c05905aa4c1401081148643061c0c48cf28437111c34d85490abe1a4c5958b2704360c84653419d8dde1f8c3b293992736067467543ed8c46337a0a8c0890d260a0419c834d18910446044869302a20a0419c834d022231221d4c07118b2241a0a8c151075218ac67643a9826a022434983a9083614fc1f6476388364a4463e43ed8836188463b8d19085a10a493b8d0487530ea40a893a9026a191c31f8693014602bc21a843f088610ec91993ab192a34242d98599166a2ce42eb831927662a7c15382228753054409a80890d260ea431083ed193a325464f86b50196243c48980b106064cca1f6c151075218843b18bfd060646541cd805b0112253c5e392b304fa0fb24a7cd111966032c4a74bc780b604d404486930d6a244c5e380b104fa4dfa5e3c1310d3a1a6c06580c7179a314c0ba8bb7829e4d823b1c1350112191c31f86930b6634145fe859911fe2ce418186b5274632ca1d4c18702a2019c02780a3015e188496f80930dd61fcc37183a9178e10cc1818caf179a089c111802b00220084114808101d6052c07b8bee875304d4323863f0d260e6c2d983a9193a325464f83e38d6a2ce424b83a119320f8c56c43a9830e019c02780930dde1f8c38980af014604d43498bfd0b322ce4181831f0d6a32cc93781f082a30ea40a8841b275105460a88c8b07520224349853f026a019c21f8443087633a467a8ceb0b320d849cc938f0ec62c963fa876e82a3054420f8423083a188490c41518752022434981510a7d253e038827d016105460c383a9026a019c027843f088610ec96f80930dda1fd43b78151191e324464f8361176d0546221843f08762c941818067030e013c04986ef0fc61d9492293b30b324c649cc8150875304d4033804f129e4d541d48cf3191633a40c4919519d6188496f8cf501261bb43fa876f18d64e3a9aac421083a49321d4c3a9129e04d4044862125be34148ca8067030e013c049935506061bc43e787a3030e04d49c49244a6ab0c0c8ca805b0de21f3c3d18187026a0224349924526aa1ad42978ad90a8a4e8c9598cb107a60ff46544d058d26341468386b5121e0c0c65593a384fa01c41118c71855202c21d4c94f026a019c027869308360ea46798ce9031246542208ceb25be33d404986ed0fea1c743b7938f000e0d8c1b28c71194e175c59e821d0d5e17c41ff9168a71f4d8c6538c71880631345e14c6ba32a33ac1ad835f19ce080c63583d50b1a2efe02483928753106c4a7813500ce013c0c38bbf25be024c37887cf0f462f1c8ca8c7107522ff41819389a6aa1ad4225852ea6ab342c6598c4d271131c60c3841b193a327c35a852f0a9231021d4d1950dda1fd43b781350d2631c45fe93550d6a2cf456c83a9167219ac2b585c30b8e17a45998b3f0406458a9aac41b015e028c09a806718ae342c9b18cb298e31bb43fa86fd0dd61fcc3bc8187083604d40338005027a080c1819355034a11325e3cc8f060632ac98c820318e12efe21e8441164b33f42018bc7189a0c0c655494f826a019c02786470c7e1a4c1cd841f077e188496f85b3129e33cc6458cf503122efa4a7c94f0c424b7c20f8067009e061c5928092976f4d8c2018c81189a2eda592c39b0c421bbc3f187650dda1fd437e86eb0fe61de40c3863f0c8e16cc5fe9291088e1a6c2af83bf083e2c949cd8599274632725fec30324892c9609a8067000a0d841d1813d18a20694592494f877e107c1cd813500ce013c323863f0d26253c6798c8b0312188467a92df0b662efe2cc809316721bac3f987790a5211324a7c39b088e02243108445129e02a4051810f1763008c1fc494f815e028c9c78c572632128c5fe8203180106761b08303256104d60448693033a2efc09a80b3017602f405a80bf189631145d88281067201b4629834d086a253a989c693051e18642d29313275b08146474135833a1a4c04481350a7d4e7e098869302fa4a1c625924785c20cf2610c07307f5253e90b80b0826b067434c8435088618b40448693015e2efc0ce843f275a067422184350d3218b40448693015e2efc0ce8435026a33b419c834d19bd04d620d8067177e06742218cf5026a09d4027813901261bac3f98779077e1a4c4a74135833a110c21a8699026a18b25ddc26f04f2321209acbbf026a4c7c6108ca6826b2efc0ce844319ea10ec20d80af0146019c044804f1776100c09a8c4d190209e49cf92470ecd04d609a817d17612eee3498cad19d6088c1538338826b2efc0ce844319ea10ec20d8bbb176e09e409a53ab886a10fc6804bbf977e02ec05a80bd188a0c0c6218c4d17612f365e68c4d195d4cc61469330a70f1a4c9c35393840a4c4a358c6b122d14e1e1468a6c977f) (q (ReplayFast.packedGroup 6 0x1824660926308661b3465185d707b2018456a46cd850e4e02304d249190a333c34e86470c7e1a641cd85990b662cd410186090422175c10c8cc3141249b4130460999460a1c6334321833a04446638067009e32ec0c386af199e09ec04986f30f4a1f441908cc10866016c65d8ccf04f64ea466683ed8d6a18241ec859307610c8608886af033a04d41f68cc7064210d49d443eda63e0fb2357c111033a187c66343ed87da328a0cec19d083e108c20e93551a1a48620cec44702221a640ce862c87ff0814366419d833a022434983ff051e0cf43579387059e3122357c1110d5e2eec98946af99821104998931287ff06741ff931f270e110498543ff833a0ffc2a283030d5d2f662cd93790f791abe088819d07fe2eec357929f275d2eee22093ac87ff04446608441253e4c8a0cec44702221a640ce862c86430e6c31f86470b661a4c65d8c85199e333410dc6b50b322ce20cec321077e04d434985f9033a0c5414786190b7a16ec56c833715ad0676190938701121a4c1ff821b033918061818545840a322a1f6c1112641067608883ed033a4ad41358c8a833b0fb41908067009e1a4c04986af26ce0a249a8819c87db044465d8ca326ce34341f68ccc8643111c08886990c5a180405780890d26110c2a28321248e49822a2c43d0886180498f80af02220224349854506720cf419f82cf05c24e345ec826917752f660888bbb19c6315c9c14bbb999a128c6024545887a110c1df811100ce013c5ec936d01261bac3f98779089a15141818cf28a8b0efc09a86930a8a0c0c6788ceb07fa2eec6734bd9887a110c300931f077e044409a8067009e1a4c6538cb3194632b413680930dd61fcc24b877919620ff42268ca9177714a41f08ad88c03111c08886990c0218b23bdd2df17763392300c111088618040c4877a8c03110c08886010ef72f6464e460182221dec1088601254609c464246018ef6022434980af0c020ce419f843d0222314462b939d1921315e033804f01261bbc3f187650dda1fd43b7813506c24e641f9859304324b0a628c0af1972128c9628c048ef702bc30080a30222019c3bd8227004206ec6288c5704d6317a62bc0a902220224251810f1809314605780a301121a4c19c833f0ef6088c114843d009e024c37787e30eca31449618593040a4e646484c51815e4e14642477b99461abe1028c808c03110c05780a30c0233cc62b93768c0310f4088821b274a0fb62fc83bf022204d4033804f0d264ad4958809306c21bac376819d0fe61fd425084970ef21dbc1f9856b0bd211342ee85290f862b6440385c70fca1a0459f421b82220c0c9d24111826a022434982930222016498f827f0436106c1f6877b2436314467a84290d5e032c05889130c02241a628cc7701124ddc5fed2790ec51dee1f6841b04fe0e6c21286af2602188c63e46afa52234221f6c41b083e108c20e921926624b8210dc11104fe0224357821b022209fc98f8059052604d409880890d3a1a6c34983ed0ef60cf41708c99243633949608bfd01964c04058806d120e05d42eb882f18a2053c5e44c9997fa10cc90e4bfd98a6047460a477b87da086c088827f263e016414981350112316490d877b17fa0c0c64c477b99da33d406593010ef602c264cc693196a329c65786b50196244c0584c5998120c0c676843319d1303e5e38d130866341a604ccaf086632aa5e3c437088234021f6c21b022202243498bc7248630241f68ce51932128c29f8c0e98132f1c08880890d2609fc19e82e104364c7c09a8067009e30246728c990946303c21a843b195e342413a8c5899332f1c08880890d2609fc19e82e104364c7c09a8067009e3054601930104ea304c62cc09318862c943764c09886e31ac5f7c4a318292f1e10d811104fe4c7c09a80670112013c5e3862124aa024c37687f50ede32646048067009e044498f862124aa31625e3c21b02224c7c033804f178e31ac92a809317de33b421a8cf297df1bb43fa876f0436044498f813500ce2fbc9bb8435087648cc6218d0898d7110c21b8d10978f086c088827f263e04d40338089009e2f1c92a80930dda1fd43b78c6b1933329c6768cf52602310c6754c6b80ce013c62cc09306061bc43e787a30436044413f931f026a02243499245195e1ad49808b3d0a5e128424e8cad1817174c2e5850f22d12f1e21b8ced060632ba10dc11104fe022410d86af830e4e7a1ffc53f0641086e10d8c0b02220224349827f06721abc09a9395054e241c10c886084371abc088808904360ffc5fe8cf324f233a23bdc3a919d50ffe033804f0d5e044413f821b2682024c37687f50ede4c7c09a86930c421dec6538cf519d246541ff8cea84371abc10d8bc6981304445fed31f01121a4c29f9376978f044498f93a926ee33ca10dc6af022209fc98f8059026a019c027821b24aa024c37687f50ede1dec6538cf5188633ac039927c8ef71bc43e787a302224c7c09a8bc717f9086e1df8111263e04d4033804f0ef6312c28f821b22ed1dee088827f0d5e1a4c30c8593263e147c1df8447026a019c027869b0abe4dec2a4935911ee1dea357c11104fe022434986af067a490c1708c089893110466b4c4386c24d8a605c11124864d3a4a7cb3d0a522c9a357c94f0d5e061c190843f19d11abe4a78111263e188492a813500ce) (ReplayFast.packedGroup 6 0x24c37687f50d9e111401684a1980204645ef402d80de02240a480d7019e013c0da8009005a08145f1444580de02240a480d724424aa2003c06f0112052400a92210d26186405885930166187c29f92b5000a04442a28425000e2ed464a43ff82a24e1c0c5835b800a4d720a8c18b0112028c220835b2442052406b8601031602bc051808906b6052401080a902a20ea62d381f882a3062c1ad92210c9618fc179869d02a21df21adc0050886044421b83a90882106c0278c27186630d461c8c2f04da01ac1df80930dd61fcc3bc9359183d062e0028089031630ac97a806f033b052406b811917d1062e310808903160d6c98f827f033a4a441f1435b83160014044835b07fe01cc8ca83fb185e008c0a443ff86b618840c580890c9618fc34983ff24420674179853f04fa488400285230d26111425092b3249a324460986b5057e086415089da894301bc044814901ae488400285230bae4aa2222c06f0112052406b92210d990ffe0028089185e0f8c02d93a286b7062c04486930a7e18fc3108647073616cc96f818b000a0224027869302220ffc1f3807307f6008c1ad836923fe30b461d8c3925060eec21686b5074e25143b287e30dde024c05a83a924da2eba1ffc63f0c42062c00285230112192c22284a124420674179827d07fe150c2eb8545a706342a2a1d221241d128631f8647073616cc00280890d2630d461d8c2318720f8c06586b50b3201c413e894301611116310800502224b7c0c585230112192c31f844500de48840a4819d05e6035c13e83ff0a861b34251925e888b02fc1cd8c7d000a30ec6118c330b32001a0cec69d0d3606721f1c00526dd062e0028523011202bc0c583e3263e11146078c090bae1d8c67e84331a1111160578621263e1514910808909420e6c22293010dfb2fbc68844458c5611122a2c0050a46022461a8c3b260248221f1c0050316128405780a30c4202241f186fd2442052401080d7044e15143b1d1952602340237ecc35086630ba250c0af014600142918089086a48cc21d8c351a1205242eb8021044e32ba1f1c18b015e001404483e3260230d4688922117dd0f8e31080af014602241f192210292008406b82270a890ffe31f8647073616cc65984a107fd0f8e00285231876308c9be92088317062c31080af014602241f192210292008406b82270a8a4654300cc1102322faa2a2c0050a464aa436685d70ba90f8e0028523185e30ec8ca9209186631342018bae831702bc05480a30c420014291808907c648840a4802101ae089c9ad83ed03f2164c2a2843b031618022a2c6210a8a0f8a1f6c0af014602240a48021044e035c91080050a46151421d83ed0317062c60e8c130db3175c60143eda6b60014291860109420fb42cc86cd983a1abe08c8bf48c0302fc20d80070bab304c08c8bec8a8b0e6c05180890292008c22383f90889150e60d811917e5128665a859919010ffe3498cb51902300c35a82bf14f50f8e05f841b000a148c0278c3b04f60f8c98f925d184a48242ea85cd0876044461c80930d6a1bac37887f30f9e1de43d1934d0a5e150c250849d22d10f8e0028c3b0a46308c1ff920908760f8a1ffc00526f90f8e0028c3b184616641cd863f0c8e16cc13d80bf088e106c02786930222111461c86b5128a024c37787e30eca32220cec06f245e052400a80d7033a02c21d4c0bb017e314a0a8c005088610f40a88c331a1648849c1419d818e05e20a8c00507de148a088c18b031e306c9108c38800f013c03587672731001600280bb017a3114003800501760542003c005017a02ec6228005017a02d405f862b198e33b41818bcc800b04440028007033a33949248135040a4a6a003c007060600140ce92d5232a1d8a0cec61f000a067404483a91a024654684842725010ea6002819d084a10ac68483f71a210c865e98a30800f00140888089000e31dc09a8321085a10a45fe924c864332d40388c37040a327a09ad265199d001e0028007026a4acc2138d0d196504d6215932d07ee32ca003c41b26ce4a7c99f400582220c84002800724920ffa003c005033a0224349828f067a1b3430f8c9505c24e1c60a8bc7094631aa002c321033a044409a8067009e1abc1f1931f0db2024c37687f50dfa1c743b785450c0229b41818ced19ea33a48ca8ceb0752175c9b18005000e04f410e814b045208b45e180c9011929b63008545033a1abc033804f064204441f1931f0db2024c37687f50ede04d45368ced19ea310c6758bbb80e64ec2536c3030c0306741f1931f195e32943008c591956182602c83d9249d180630083e3263e329c088813501121a74304877d97a60d545184609a63e1a4c16a853f271918061f1931f033a32bc6538545196a1abc033804f0642044436c80930de21f3c3d181350d2610d42189377195a1ad4250849d167a302c2974545833a0f8c349828d0c020c0c2a28cec8c030a3498f8693195e151621b8a6c87db4a7464f43e3864215141f1819d0d5e019c027860925be024c37987a50fa21b3464f8c8f22b6325402d843307da32721f1c3210c020c842a28135022218243be863f0c8e0e6c2d983210d261b3464f8c8117764ea41f18c9c977702bc63946cd840a0c82357c18702fa312a304c61f064206741028c948643067408881350112331c19086af199e))) (q (ReplayFast.packedGroup 6 0xc0c856414980b60eca0a2c68f09d104fe08e900c826b1e943a94093805a192c31f809324420d6a049c02d01261d1436640938d9a0af4016828100d61a4c1a6934306724a1c0cd8093027e0af409a802d05021a4c1a68339033602649a192870d5e01ac0028b8117522e142138271036a0ab4114821d0a861c7209ac093005a0a04349834d0672066c9a1928700d604d409fd319189a488c114800516ea2de49358b7d16d2034c01a814f016e020409e86e30fe61bea09ac0050289024e01682810d260d3419c819b015a02649a192870d5e0a4c035831518022fdc5fc937518364d2c21382ad045204d4601809304e22a8410e8b3d0e3e1c841a187e30f4a1d6438987710ff607c41f987d90cca0d8c1b28634826b00b49a182810d260d3419c819b17ee4d2c5fc8293062a1a7434d8c4d02ea2eb40a78977081610248b9409380d61a4c601815104e2188c30c8c150b26030c91281f0805b00b466d8093005a334a049c1350262192c31f9221005a0bb409f80930d3a0d4419040b980ca02e411a8035010100b60028b91000a2e740498149263e1a741aa8135244200145c48b7116f20d049578005170a2e2434e86930d324b3c06b8b6904c247fc11692db13be06544f585d10bb200b45d44149826a4884325863f05e61a74049835505ed024e10d8135012604c409f8639263e00145ce8145970a18842eb8baa812718e413f931f00b204d491080050d262e745bc8b71170a01ac0c0805104e618845d584290bae05140c58ba90d6a052455e86070fa21e9437981a9012505262148273000a48845b8805116f2060403581490126045c05b8b6d259e2da20c5c06f032a0fb20a2c005263e2e142eb842904e648845b8805116f20604035827f1742062c04986ed0fea1c740a48145045208740d98b7d08064c1c5b441498de21f3c3a886ed0fea1b3c139800524422dc40288b79030201ac15e806f067e0c8c35a8ba9032a49e40a491a11732033c06b8b7d06c22db40d9803900111b360028b8c8d6700141f78b9c8c7318e410d432187de0c8231cc1352442192c31f82f30c711ac60e991628d5f01440298c008c7304c409f922100de00143498b81173a2dc415f86211756175c5c2827d044e00848ff83ef032a298c35a8ba8826b04d422245d58372174e14683a980b20ea22e5c09907c7027429f4135843604d498f83e28a871fd437680930c56062a160c07122cd04d6222813504350676055853e826b0ffc35780ab013e1a740ce83550a8604d428f81990baa088c3008249058231046228201187d0b06114864b0c7e0bcc19084f109ee4ad40c380670d620d0406092cd07e21acc2e985cb0d9a300416086388d9b014c39746b3993e080463f46b18c9618fc179832109ee321466793490c7245b496e4639864213c427b86930d624b322eac64b0c7e0bcc34e835526464dec19084f109ee1a4c1a092cd02a24cdc2eb85d30b96320415f8a3b0cce45a209ac69d033a0d542a18639190a311409a8ccf199a014c2ea46af833a150c27986af0c711ac62e985cb0d6228ea357c6930a7e1a642a246398d3a06741aa8543000a1a4c5d58b7924d62ea41a086b515491806038869d0d3248dc11145d5a56a061c033869309ea1ad455281ab035214bc04992fd0f45151621a862c8a8706741f180710512089c0dd852389e600149528b8089e700145c444a18de2024a0cec19d088b00145ba419d800a2e440ce83ff800a2e720cec69d0d36192c31f819d05e60f8c6268175000a2e045b88b7916d20afc0a7897107de25aa0cec621033a0664002869d0d362eac5d48b7906062e146268175176e2da21f1c00506062e120cec19d043700145c8419d833a01c413e8227002e313410d83ff000a0f8c5ce43ff819610cc05843fb88c245b210dc19d00e209f41138017189a18840028b9d07c6086c1f6c0cb086a02c210dc63f0c8e16cc002869317022eac5cc926b04362ea21f1c0051742100c5b4402d8d6600b20cec0070c4206749b28638833b00141818b90831700145bc80c317410226058801b021d001e5c28005833a001c0c580890d260a2c19e82cf000a30a21add2ff268e0d34177418b8316067604492ca83170d6c00380050112192c31f869305020ce419e834d25d20bba003c005000e4bd4615806f01120672003c18b000e0f8c02c9299232a01cc00280890d320fb4617814900464afa1f6c07301120fec1f68bb102910fb600280890d262fdc1f684a30a7e30e21fdc08907da3084011810e87db1a6495e43e3800e4654039800501120f8c61792210292035c30043e38316001c1f1807301120d6c910814900460fec1f6843108761bf21f1c005011210f4610802323fe4d72003c007088a4c7c1f1806f0112052406b92210baa001c222931f07c601bc044814901ae48840028523263e0ffa222c18b06b601bc044814901ae4884222820509411116602811917c50ffe0a883ff0bae1aba1ffc11917c1054636c8c1c800f05449c3818b02a2001c1ad806f0112052400a802307fe323c2d283b287ff062c0a8800706b601bc91080890292005406b80230c024e4c1d9402d89e613b48b4400782a24e1c0a883ff244211140c5935300de02240a480d7000e0a2401685d4888b001404486930a7e0442016c361084a01ac95a806f0112052406b9221009e) (q (ReplayFast.packedGroup 6 0x1d843bc8061089930463ea81a9860606a23f5cc151826303c3f58c10983740dc210903a982b304c1a68c1098273c6c091901898230c0c79181232041303e6078f5d02463ab2607c119023a3b725d6d3451759302e7d784231f692ed67d784211f651f5e0148d7b1b1e1f5c5da8d7a84a7094c3554c098a3a1aaa5dacdd50606378c1a6932f1aca047c9888e028faf363c6a48117176a1f5a602c6790d892ea67ec8db1200a048c08e908d1dfa3dd49978ba898030b3416c837386e60dc43294bfd88660eb25fcc0fd17ef14740ba4bf584aa4a225f9c7b70f3213e25f7c2bd26752fb630886c497d7117c27c4be98eee1ce25f1c32104712f868c282b897bf1f045e9c02101ed2f361a786aa978f189c3554bc38b820c025dbc03f25112ed66b28bb11ba92eb65d682ac9763065c140834d05a20cca5d7c17d030a3d725d6c2290439061e0c3817d204118a631486aa975702bc22c4ba98606425a5d2c03f247d2dc6063804116e12e8618885f504c52e76140819b07d92dc6128928882a3066c5b84029805205448654b95821e008c8c44b8d887e05225b8c28f22f927ae21f83b082a32dc401481511baa048c08e8f1b1f1e065c3ea47ff86ce1fce21f9188805305440148b8c811700ac05a87f28053022c0a887ff04d62dc40148fdb1c9606d44f58ec5265e3d3408e8d7a93d703040ab8033172900a601489eb02460474784932f1ef92e6634b874f060927ae13581b513d600ac5cc49eb824638a4997811d1c7100a60148dbc87bb0ad401bd1cf060900a65d08b9d174200a40da817d00ce03041358053022e047c6968d491c0608b401b821d1bda49ec243932501fa006c011839107ba03344f58e00974306d41358b991a592e766968d6500664cbc6a44b998182053c5cac22d0fe5022e0a8808b171b37245c69010972310cc8c44b8d82460474788932f1f052e262d281488fbf10cc22c413f8c4a1aaa045c151011636f43ef8f09265e04fc7be4b7582d61aaa3efc1232019022e1ff81510ffe022c0648201040a36845cd804116e22dd45c2880102d61f7a12bc25904ae1aaa5c2c0c902da48fa12fc5c103bd022e3ff83ff02a2022c04c8201040a36845cd8d8f0082097c6a48801010605ac0b681df0b161aaa5c0c36723112df6012839281171ffc0da805304d201a40368151040208146d08d7b1c0201045b8817d018a27ac0454b798caa1aaa4f5c41b0842107c2118e051bee381c0cd805b13d5097e08b825e96eb352408b92a11ac9298e531833296e31ffc1028d8e96db005c0ee408ba5ee4d140454b69808248fa59ed0370846108481e86c32075022e045821c954b1b4c3984a6d8d860ce23efc7df0d55298e14786c484bf499c6b2425b84be1a9c12d4a31804207924f5c28f01611ffe0a887ff20091e4e3c9874493b746e427c483f832e044a403c0411007032491f48018f9e1bf407b858701b6194c169868b05f91ffe6d8908d02463bf4997811d1ee91ff62c681de8ff7032494447f986ce0e523fac03f011d1fce040930904391fae16882f68fc71a5c3f0c75f06890db61b6836b0ca51f7e12c92888fbb1cf439847db8a121d8a3ecc7650f5a152a3ebc3031bc51f5606a810e8fa71d448d982b485e30f6c1d84145876a05120c5c0d526e505460c5815121a1062e0c582f1040a36f2178c18b05e208146f142f1840a0c0c6bd42e985d21914178418b9fb2062c84b47d180aa4ab23e7c04523211f268a191408f87001493547c1808a07723dfc09b249514e60028538843b01a410e413d80ce04f21d3c055074d0206032808083e3014c0f843f380d60fca3dbc7eb0fb51ed63f587be8f1f1fac3c747198fd61c623d7c7eb0f691d8e3fd876280131f8c00447618fe6318a3afc7610ebd1d3e3b0874e8e771d8439d472b8ec21caa382c7610e091eb63d787ac8f3b1ebc3ce47938f5e1e4a3c3c7af0f0d1dde3d787768edb1ebc3b647038f5e1c0a3d2c7d50f911e8e3ea87c08eeb1f543ba476b8faa1daa3bec7d50f6d1b4e40386d28ee3201c3e147558eaa1f4a3b7c7a50fa11d9e3e787a28e1b1f3c38646cf8fea1b3a34bc8030d2d1d9640086968ec71fe434b47538ffe1a5a3a8c7fd0d2d18d63f086348e8b1f7c31a47438fba18d2369c7d70c69002636980088d9f1b3c0044727850e089a390d33f18f9182621986088e3f0164982471d8d261d0a389c07123511bf60229196843f01c410f408f80da023a0fbc05903ed0fe603983f883ff01640ff41fb80b207ea0fcc05903f107f602c81fc844f01c4113422180e20882111c0710445089603882248d971a4c36546c78d261b1a362c6930d891b2634986c8891b196424643ad80b60eb208ac0570229021e0368086811b01b4046410f80ae043a2c8c6570b21124e32c8492891f1964247448b8cb2122a248c65909211a4632a8690828701bc0a1414180de05020a3c06f028d0ebe02d83ae8763016c1d8409387ce024a088c18702211bee002883e8de70dbc8c146f180b2452a377c00517551bb60028ba88dd700145d246e3800a2e8236cc005173118e60028b948ba300145c04543800a2df21d9c00516f10d960028b7086c700145b6435b800a2da2190c73703671f543934171861a09720b7c1710d5205ba0a8c1511fb906a67cc811d2041022e03682290115062e181907e82a3) (ReplayFast.packedGroup 6 0x55c75c4e0792260c7c4434d19801a00740f14c1b98361772689c2c50dbe1a0a678c06d00de33b66768cf09a13198c6844ced99da3b5c0a98e5a9a231d1c39f4d0da36a202a678ccf11f8d342e36f82c49a130b1434286df8dbe1fc2683c5eb1129341629284fa9a03198c15b87dd058933f63db880a991332242364cf58d520d62679c50b0d2d33c675f81571c8933b60a6814f1c4533ae0a98e6299d30a140e081f899cf09fc66d4ce58bd617ec9004b998bd608645cc4ce3838e07243294cdf8e821ea42a64cdb837207e266bc7fb062248fa667c06b084e1d82666c0bd017e4162663c6650d71330e87683c52205330678e83c51e2d32ee22083b0900b20143f24cb9a2c21a0a65ac5690b0132c620183fd1c4932be9639150995738b40908e128f2f1e5c27d4ca985ee1a42653c04501f932963d687648c0f175c3034ca380e20a1c0584c9f851607da64ec5f52511326607191fe98ff012401344398322037408a436f88720dba639c25518d7031c9444c2da3661d6a4a2c281067924ee49d8358927f455c35b493b973a158a48dc1ef210d24062b3857c91cb1174258846e9193159c93f48ad8f5a203a448c5190d5520ee28c848a8203035c0a040fb8202003c07d477392761e7441d88c90ee6246c61692f2907722b441d477380ce22b43ce8773128a01ac629890090771c0c03288911076019c0ae815f11ca069448d48e5912220ec63f893f09b603c4472493b92761d94456cc73112322444648c7f0b8e24fa448c90118fe24fc3b9894500ce01ac63588ad061e326448d85050a4a314c3cc879d0f1e203c23092d7235a0c5444882f506a5326663f893f120212bc64c4c6b895e31fc49f8c6b1236326626d88e50a0e03bc6284c6b8ee62514257806700d614142928c530e821ea40d5854c86df0dbc1d648c998d6232264ac7af0f8d32462f986aa991f19541ccc3110bea1aaa1c7c38f00260e62614c049073124be021836907212326464892f11ca019c0358c43185132263c38764925f31fc49f8773128a019c03580651202322428185191236112c629879b0eea10542f6892e991324043b98945091a116c64487990f3a199c29687190f1e203c26084a90d76040c328864318fe24fc18a810911220bcc0f480610416074c497c5c1125d322e2f38c1499131dcc4a2806700d6116c638890086130c641844c7f98fe315c3f34c85839a0ad22efc5eb0fee1dc42ef4c818712124a63fc77324a6251263ec31b058931de3a987a50bc131ce28b883a98e314b42804c6b81ce319e61f8c638e9246cc15b4c5f8fd21a0a62cc4b523e5315e3a38c3e98a7149427e4c5180ce01ac5da845f0f321e0c2374c4f8cba1a12626c2870671312e2b8856f004d302e2888c0a989319042c84c45854231c23b9c77318871e7c620c74f187f019c034830a8ee7019c035877311ca30a64808bb58a0e2ed260ec6130c2202c422b855e97eb184c058486da5de0d123b9cc1d123630fc3b986c9062a30b42ae84db127e310461447738ce224fc33c8891183a246c61f8c2d0d2621b441d893b0abe114c5fa88c90ee612fc3f4915097eb01ac03284470a2e1052436c65900ca01a46208c430d5617942f985f517ea24bc609886c98870c3c6148317115931063a487e922a92fd62f28bf4987f019c035851f120230e62308500986f03c40af4c358e5608ea618c4b5181d30b6033806b0a0614646164c1d983a24ee2f4893a985b24045da88e48dff4a5437f4c1d983a1a4c033806500d230b428185110a1a20ec47286590d560c44436830b0e9606cc0e7823a985b019c0348c2b8fee4a541854c2980ce01a41844c278eea1e6a60fc2a70c5930762f2850f17ea306e3b887f6982b01ac0348bee98271f343958c1183a208ea607d2c70d09302e0338065034e0572600c43508ae02c25fac06b00d217cc497893b17df15a42f04bb588be13fa5d7c28725a52eb600781dc87a70d9c1e991889753010c91f4b85808a078a5bac65703c52dc628d8178967b1f5c86b83c721a51f5e1dd83c121a9062e74c85991d2902d60c880dd028100a601480b520fe36f480681230252047485a8f09217a3df406a8203209e01140c5868f16e20c0407e834f17ed061e0219288816b00a40c380b30fae02ec05f80b5206e398480c8b3d007e2e145fa8c4f000a2dd491f4b3d9f9a303c1818bb12041061e5d4827100a601a401487d7000a061c6188fcd024604a408e8fe31d8a3fcc7a680d5265e4ce47f48ff503022cf47f88bad1fda10ac97b871517de09c43e886231fed2eb61eb933b18022e4259ecfe302463b1408e8f4d265e3fa40c080d526723fd4138805300d230523f5c197021d061e0148ba90fae18ac0c341a9886a14f20c3c271036a014c0348187050206a404c817b032e066c59e811d1f1e2ed43f54b3d850201a460d90190fd74bdc1a68bac8353061c3f581a90faa09c40298069175e2cf408e8faf176a304c7d94b3d850240641a683390666188460241a98fd64cf40c3828104e2014c0348baf03524bdc3b78b3d023a3e3c1a683390d5a1b0c3038fb4967b09c4034805325ee1dbc1409019069a0ce435686c30c0e40f20d4c281035204747c78c0b069a29b20d4c281167a40641a68338830f1fac138805300d2061c60881a903320c0c88b9021223230562108c138a92))))) (q (q (q (ReplayFast.packedGroup 6 0x176a735d1650f371e943cd4e358ee21cc2703c0eb01de2652678d2f30725209607580ef1049022602b808897ef01640fc801d01612ede3f387b30af524ae27d87958f2a0572490c61b2389241e30588e98cee1b12437c5ed10dd237e1c188db08e218cc2c08ff3056d236e3c488c58e760ae2460c5690af5221e3188f449107146c2af48738cf20ca4364486f86fe15ea3e2c5db0f8a1ada433c6a70d4a05d4430cbb702e5216e3a98775083120f6021808e903b41f484685d72129204e731806280ef1e2c2544063906e3b1440e80631fc6204c03b885b0d2220f4439485b903201b400d800d00de136c07c885b01da3f0a41ec0a30142027c339867110de186419e887b0bf60c7c8724077906e3f8c76280771082086403881091ef501de41b90d1106e3b1403b883d0432241a03bc31511823f8c03b483d8142027c03883050e921e0c858833d0ce21a4426d88db106b14540768f989027018c7f1883d106e21d4424807f102608644a6481380da01c473b4063907a20dc039807100c621d448688e912991c762b591688a4f0c54099c6770e3901ee0e8858280f317a47c14063906e018c187807b0a3e01e433886c502661a4203dc063061e20dc40e80a3013e01ec33886910a6e1b14099cd070caa3b7428e91ae80f720dc76280a30142027c19e853d00e201bc7f390e3060604247bf4063903a20dc05180a1013e01bc29b80630ce20cf403c8fe721c60c7c7038137109901e603c88f70a52244a03cc5210a5a24aa03bc01b001a03dc67840638146027c29b881d106e3b1400f806f0d2201e426e918910a204247a48063106a14844174063831201cc036806300e204dc0998861102623dc29381a51eaa38d47ae8f5b042a085c03b807b06c248aa428c1091f2901e641b80a3013e14dc03780791052237c44388da80f33b1441b886711061a44257845d00f2214441a48c1814200740fb48678146027c29b806f10ce20644308887826e14847f348838036003400e85c503c203e47e381cf1dd1214646085150be20e761be8c8880f3028c04a806d00c6007c0068071003a01bc8c48459072201e4411807f0b8223140f0838503a239aa03cc37d08963fac7cf90b922423a440c280d300a2085410b839d073e01f403c922a903b2484443806d00de214440e830f17ee220a445cca50a99220e44585211106117c8b688949a0f171c2714851826e222c28288511a0e45ac9874921906e221c7f1881d026e42f4428483d906e3a8c41e89212042434c40e4c318cc230c2869c88721a304dc85ec06d00de01fc7215021906e3a8c41e8921204217c428b90b58d2e1cec7f85021905e408484bc6630a124b627eec5ef1fb31a5c39d907e8e8b1d143c3846c92433f8c039807111ee2484474c21907de42d241ecea31fb220f47ee88e8a0ff075c15a4fdd9fba20bc28291710fce1d8c810c5eb10813f76036806f061e1474810817691d320f4474850d0a0a236a474c54111d2131c83f48e99fba17ac474507fa2a21f9c2f88762907b150440e830f10793f6675185111fb2341c3fb91b9110e416609b930e9fb33f64751503d8a6e1b2a7ecc5110be23f6281bc5f9062a1b1a751cec510a240dc751503b9daa3af40a78e20a06f214441b8ec510c240dc28e8519103204dc81d503790c201bc81b8819026e04247a4503b903201bc43381a51f8940de036806f061e3f8c0bb88672043039c8f49170a0331ccc15b4ea380360034038806f10b603f40778ea2a0230adc39d87f10d093a662f488729caf01b40068071003a078c1314cf19cae33c41818e989fef01b4038826104b617dc68c4ff58afa3fce3be87369cc70c340368071054e398a7f8c0eb056d3f8e187806d00de3f8a41ecd07111620f415b873b0d2e1414443476f8ede4bda70ccecd029e38627f6c3e907d648aa719ce331c7a0afc7224e9980da01bc74c8cf09da317c46074e5b8e660ad241bc83705f9395e0388e5b1cae053c0a98ed09caf396c03680711c3a053472b4edd8142027c0398693067a00b2720c06d00e201bc09b807f1dba39041158e3e9fc7146c0ba4fdd9106237c7ecd2c722e120de41b830f17f13f4e1f785da9fa30fbc27c4fcd89923ed622f846e907b01b403780e701de05dc28e8882906f3b147e68fb501d6006c00680f7014200740fb881d1fa204247e985192382208c64085bf106e078c41e81d303de3d927e9c82f0146027c41a8537097a14847dc4fb58036003407b8ec500e201bc7da8ea310393f4641780a3013e137426d88230a6e20d403081090a4235aa7e1c1091f853ed67da8fcd0036003407b8ec500da01bc7e182b70e721c0c7e8850b110d3f467e98fd1034a047444584db1a993f4e08f8fd182b604dc4434fcd9f8e3ed440e8883056e1ce43c385151f313f1e07580ef10513ed600d800d01ee3ed27e1ce9b1c26053c74e4fb59d8a01c40378ea3856e1cc47d981091d460c0c74d4fb38e7a3ebe33791c89f33117425b846e9f1f0fbc8274f838ad208647a6c3ef0bc13d162378f1b856e3c4639d878897f301b400d800d00de2fe40b74edd80da01c40378e3b1fa208b47e94ed7801a00740ee4e999d320afc74d8f4502ae38ca762c09f0036045274cc06d00de3f0475b81571c793a565ba82629cc717d41304e618ea61df42bd4e5b80da01c40378e3f1f86) (q (ReplayFast.packedGroup 6 0x15c13cd14b1d6506de6a783b5036e40848d484e91a9906de02c8d3b00ae34cc054804d1a6e047c6a685571a96489420f83b701860e8424f84a5036e09e438a806b1dba352213cc0591a7609e41358d510c4234fa38ac17f25ee1c5495841b79a9a350434780591a7606c40db92af1a721ec43f2858d0afe1a0449952b1821207c2957c1b70da54ab634086d30fc945be6a683bd1a9524761bd85650b0a245448e85e70af5153e1da80a9012e1504225854f22de11646a5516f8a8245ba940c01500161aac18780f6a2df12e48b75255a4f21aaa8b7c44b0a9e4a041da9255002a002c00b8fe7173e368c7048ca7090a03dc0f187c10b1645ba954c4591c114a962b485e70af94a061da80a9012e153c22c9280a53f1db43f7528188964a0425c8e08a503112c6eb8b9f076a495481084eb090a4a046e592998c4e4a16355834f06014a0602c82011b6549e607b90d7861e0c022a7d0bd08960ed486b83c124f21a1c3f787ad0a9e02a404b845900ae04747db5279a1ae0f041dd92790896408402c8017250a24f49409299253b4a0c94dc58d17094a66893861f22554a1602c80170b6a2e14941d2830406081c852862b21094a0e8249079040a18ac82d528187820ed4054809700b2166422c90a4a1af12e4225805b00b244c4850862b040a435a93fc459226149f639982baa4f3112c1da80a9012e016c93c84591e6549e622583b507763f9c77fcf2d24f23bfc84a8ef09dff01641018efea4f7445c76f527980b23bfc2c682031de149de0bf8fc09f970eec8754e5f8b1a4252724ce491f96054c72f4e4982ae05347245025823a4092648c657192149be02d80571eb6046476d526b8cba1ada930c05900b636bc13c82771bfe1b0c6f051eb863247aa90cc05b00b2015c321864d0ca216cc179888ea41302a400c8c208d8301646da80571ad219e435f86770d8248649048de6a4ab02a405286930a761bb2923c1d3056947a68f486869a43348469b8d1b029e34d2690d2471a42054c6b7524782ae053468f51198032002c2c48392a17b0ed42749021a17a40843479119248e49541df83b71ba2121c8b352558d1e438a923c3b500b60064005924724c2374a923c3b50032002c1df83b7248d450e9078dd2a2334084347914300b2015c00a800b22ce039c92a82e901fa0c5426e889b2232499e39a82b6a4cb14342a6407b8bde01ea931c30d054e0d62930c3bf078a17041ca90e6a48f491c6e8522580b64894927c3bf078a3ca2912c05b242f351c1db8d44a2cf015c8b35143a44a015c810868f00b2493c1749217062a3fac25790bd0caa02a405284dd0a7a450c45f88d50cce4b5c40787ad23e22084187851d0d56179445c925d8a0a1b828a1d143077e376a927d0210d1e42f4912924f24aa0efc1e2805b00ae3e348738119090e3c6292ad021244a137434780a9014a015c43f81090a6e3e52927d021244a137492a924f10fd4956810868f00b6493c2dd888f0742374a927c10920421a3c02b8d5ca44b341c810520f877e0f148735209857e223a02ec05d245547060f1917d8bee1aaa810d17d2382002c00b900704064084904517da41e4704706917d244a364c2e39118a44b477c02c8db500ae35a40058017244a078c6d282011b9a0d346f382bf03a62232907d1c1217a0164005801724aa45f4907925d249e36d42e081e31b4a08046e6925f869a18848e2525da49e364c02d8dfb074249742dd8918a4bb06ac2dd88aaa4ab016c70683bf2269493e02d8057077e49367d4811d2061492e02c8057024204a47a952478b820e527b2c49b1ec949160e988a8a487016c02c8daf2107411c1039082a46f016c02c83bd079236ba919caa5056948962db85c521a1487610082031b99486e7f982b4a433016c70785991bf5483e05480a50a79482602b8f6d1b4a04747ff5201840a049c77351f39ab6046c69f51c18b8e46a2803c05900ae36d47bb811d200d46d602c8057236a35640938ea0a36b0164090811b1a7546a625e84c1117d238e47181ef1101468602b8d570402356a8cbc0571f6e047481f50bda17a461605480a50a6d42f685e918500ae3ee48c19191823a41028c2d0bd230a460c02b81291ec5461685e81212307016c02b8e0d1ad6126c6fe517d8152029434886710a7945de6ec811f1ab9459e75391671a82015c8b5c1171ab9459e02b8d891d4f459c08e81231d4d459e76a81191eb145966b381171a95458600a800b01f9456e08e901ea297046408e8ee2927f015c6b58d95022e353a3d3c93f0f4d450e02d90f6a2831d7c4085119917e06ac44d5117823a048c75750bd8d1e42f2872c5370d9121a60e781d310d142f62e380a9012e116485e50e380b6015c7c68dd3023a405a869c0591b5642041039044a0a708141019052a1a321fc0f788c6a17b015c7c88dd7023a406a85cc20521914256005801703c51e4e335879323c140862e081e29fd7016402b832905d13f9e054809708b13f0e07788e49d2b1a8c74a4f838c9a19440e54f7f81fa03dc7bdc51d09153d760098019003e00948a7848e9eab11041d64f498516491a76ec36918411dbe33c86c68e4747dc0fb460586ee194a14cc0550b3201ac2eb81b50532087439187550c090a6614c876f0c093b161c680450b213a8e43686869d230c440ba8b7101ae47fa73bc7530f4a) (ReplayFast.packedGroup 6 0x59c0a05033840641525b6c00b16d940ae0538097179a0ab2367c069036a1b3a7d3c019001614641c84eff80b606dc02b8d63022e36326f6c64d09210966340929f079906de1da80a9012e06dc22c80611dfe016c12c8dd31ba20edc6eb438180b6362c6c883b71b19096612c8145036f01840db838100b6374c02b84a31ab90e0681980611dfe09640db805b21ae452c81586d91a8e42f43538df51f4e0e046f650bd80b61b6428f813f0abd40ae12c81b70a3e3bfc030914b217a40aa8a5c0150016156428c851b01f2452a8b7c0571ac20edc6b3502b80c2096486b81b7225240ac355514ba44a352a894c05709460d9286bc0150016196407e8b6aa17b1a94312855ea13f015c1b28b6f1ac20edc6b38559027d40ae02b84a31a6640ac34790d6a06701840db805b00b2015c6d784a31ab140ae00a800b01ed409608e8eaa9f4f1a3c00a800b002e03f418087c1090a462a7cec7ed0d0d3bfe0308259076a002c00c8391090e3bfc0db8057094634ca0c6c057030606346aa4253814e025c5e6825305593cbe10c914c9dff09647ce8efe9be700640058483072135166a28dd3078e439a6a2c3c10772374212cd02b076a006400a800b04b2146c28c83911a8a03fc6f94f298cc21a126a2c015001603fc02d8d451a8e0f1c7944d4587820ee46a242599fce09626f9c05b1a9a3cd41dd8f2e8533069c2a84259836e016c00b90250532096484f8df322620f148a591229be7016c02b8fa68533125c02b8df3053140ae0db902b2066096414c851f076a156c8d4503380b6015c81990bd1f4f0f2424c8fa6a17b016c02b924ca0670f041df9196a05740ac7f3c3b51fcd40ae0db90278a3e1572812c05b204a409c79a83c91e65409e1e083bf1e7d409602d916f1a8d37ce1df84a31f6d1f5e1df91028d830f2487944a599fe0f1467b429980ae128c6b4425980b6015c6fd84991ac506de1da81b7094a096436087d7077e0eec1e082991be63fb6315856285330a648948555224d37ce12c86c10fae0f0402c80571be63b767c282051eed37d600a800b062203da6f9c2590d821f5c1e08df3023a404a6f9c2590d821f5c1e09007040a1b026ddc5ef03ae0aec2c1cff30b051f5e0db84a504b21b0402d80570fae36ec1e481211f4d36ee02d83b522620f146dd91228faf1b0412c805700b6493436083c7036e005c6fa87d7253637ca3ebc05b00ae1f5a6fac62b00b6015c0908f809be70a4c10292428d83096425281b7076a016c3608df31bf637e41e18dbb1bd537ce1da8df31c120edc6dd8df09be70ed41de83b91b7637ba6e5c80524a536ee14c85629a63047c6c446c1894a06dc12c86c11a62016402b8dbb1ab2047c6c24dbb9a62016c00b8dbb1b964a6c3158ded9b3e371e1008dc69b97005c94d862b093646826ddc0571b76358408f8d8a9b77016c02b83b91ac6047c6c64d31815215546dd80191746372c6988ded1be230842038e029bdb01646da8017253618ac6d282011b99372e04b800b1db936ee05480a524d1247694582b68e2b006400586590cae0e52360c3b500b638346fe83b91be6157414cc019001612241c84259894a06dc36082590aae15646ed86ed174e4c44312928084b31b040db871504b2382c1db8f9d1be509660db84a50d821c541da855304b20edc14c4909876a247214cc90905323e746e8490980b23e746d64299802a002c14c920d121134be9c88006921323e400a800b0c721aac34792788533107c02b89091ac2362c0bf8d2f1b7609c430d92090c4e37d46f682991b8934be05380170bea0882484c487123923e600a800b11f10e060538097002a002c1568381250223e632c80fc870302a402c80191842024e04983fe84b312942a981b70d82005400586e3173e375c34792550d8206dc8b084871bde364405480191842380448480a900323084700806b00ae359c0bf80591b66025c026800b06fe0e042038d2f02c231cc9448d7d1b9609642fb80d304d603046d188f903623fb2484c097001648fc2038d2e8e2b1b0402d8df90d82016c6e9868f1bfa363406180591b5e015c6b184af01520294026853f24c247a440a89090212118444b8679056e1cc494a878b23c224f481285f908461b1c38a8315036a0c12812c05b0c1637fa7d1c5071f691b06252805b00ae1b041e283bb1f463e9c08e902e9f47016c02b85571f56047481946c1836e1b042524f9d890e458248ec01900160e42360c0150016483402d80570d820efc3ebd0251f391b063608f9f023a409a360c5571f46047481544a5a17a12922a7c20320c9129691b81b7094a0efc1e0929d0fad129691b854f2042248c05480a500ae49ec7068d6924fe0e8448c853d094a1b04340805b00b21f9c3d9891d0c1616ca93fc3b50152025c6f883b725511f5e1dd83bf00b2449c84e862b040a1f5a431c31110c548de85e805b246e49ec6fd5237a46e0ed4054809700b649ec89183c524fd48de2a79021124648dc0db529d80b2005c94e527b8a9e408425f8922a46f12fc1da80a9012e116400c800b0722121c84f805b002e37ec8a5d29b0406452a84fc05b00b2428491b909ea29741d41e49072836f06dc77fc05b1a8e015c755811d1db53b7666b813e836f06dc1da8edd1fce0eec1df8efe9dbb06dc1e083bf00ae3b7493d80570aae3ac408e8ee09dbb))) (q (ReplayFast.packedGroup 6 0x42ee2928b3a98b3117462c4cc399863762856d1b30f31413e07692e4a00b004c0f14ffd887a18b27e6c2a504c93a5618591cf0569178e74a85e2900b20143424fc38742166a2f1c56b0bf6178a7cfc56b0cd61b4a7a4c7b70f8e178262cc0f10cc231627a0c86d22a13cfe0ed85909ddf1fa49294e958f6e1f1a5eec76317b93a463a7830a9d0713142638ae89cdb13142638af29cd303c47324e67828a2082732c8db08e936c60a288b49b4319c43644cd79dc23cfc2a48f40996b19746074c9d8cc2303a638c4bb181d314e46692809257142c4954c518a363a4261dc69f1d2930ce2868fc28d9f014c3674c2f8a0e3f32612c0c91939308e2308c708fa3141462942cb84ea1f420e1c1c30595304e2f38cb49263065c7a4491f8636476a472c50d11c924260648cd6920b141c62847bf818e1efa31fc06700d630cc8ca8c2f00d2309498f8c2326ce30ec323863f24f1239e0a38023245e02b4610819300592336052805b0db202a434991290a7e1bb2394c1951f3d168e2d18908843f0a1c10f4725832a050a20ac4150e52019403585f50be61c940ef8e6c8e4b17cc2fa87248e531ca420a806500d217d42f981df0e4a399a394c5f50e520044009822110d702bc61047298bea1ca40128c21015e088a394c5f50e2617cc20a80650442079413e87251a4639941028e68882b2414394886b01921a942af84150bea1794035806500d217cc74190bf217640342a488651826245a438c63309fd21ae2fa85f3251200fc020872500d6368477781231ff91ca6394809d25211ca62fa900525111c960e981cf10d5105e94a8c3e882b1794035806500d221c42f9893103ae08ec392872923721ddc20b8415070a0dfc22388e7119a36c4926891ea00b004c1fc4db18d4a482261ac221182b009461049058bca019c035806500d2147c60a88710be624c40eb823b0e4a46e427e8904982b147c2f2806500d20fdc6d89005039a1a5c61a8c14a00b189c034806b209e42b4034806b040e36f26d8c5f51b623a0e04d82229b6317d438983f70be636c431381df00ca01ac736924304023a0a6e4c443051202c26d8c71325120044020803f044209f40358db11b92368410290569b9308041018dc89b633bf480281231b6149fe2b58c76a4f316642d98772a4df10fc1e947018e020ada60ac5e500ce01ac2fa85f310d630543e5879d09fa217a438c5f510e1493603591491209489e24880e70575482626c855aa3df06e40fb4c13982630528f6c0ef1f31468626d8690a2df0ca43b7515983a217bc480511984fe07f286bc021001e078a165c2cb03f542f60dc81faa1071fbc8f75033819202327e7c44303361b0c29d4e4d808a03fa675ce4d19d63f3a815c51909193f9e33586610cce2d8a698cea71aba3a9c6984fa7870a2c627cfc0e523fd3bfe0ca81009cbf142c8f64df38aea009a68fc65d22b134762d28f548e2707043894c0da10608148194c05867230141994bc781ba489a5dbc1cf03a625821ccc51b07312db618783529213190431d86470c9a47dc13f81f891bb019c06981852455218e25b84bd09862c2a209c5ed0af50e0632f8567176e1a0a0dbc4b5097623720c6c50f0825051602b818d028a3bfc0db838107821c560918f608703015c6b48253824a35520c6c057028a3bfc0c6825310c6355402b8365076a02a404b801900160eec38a845924de0e02431c1b70246051402b8b6f04a606341b28eff076a3f9c1c08df3178e356c02b80591ab20ed400c800b07261634418c2011aad094e0c681451dfe0ed4054809704a60dec1dd845922dd094e0c68057028a3bfc0db83b50152025c4848d551ac2094c22c8d6684a7051402b9209036e112c72f8d5704a6356c4318d1d217a465c6a98311029a20c2431c44b036e055c11a886321ad094e35486a30d4e015c1b282532056347418881571061242602b80e7077e3f9c484418d828a06dc7cf8b6d03191c5602b871518192db6091805700b23d4c31582051ead06367cf8057028a0d9477f8b6f1f4e49a49268d1f1a3a015c0a28f9f1dfe155c6b5818d085635540db8033016e055c5b6509f89ea35925b6c05700b23564026862b1ab609ac99286e5234202046ab822916d93e9e1da86a72232427a7cfc1451f3e015c77f83811f4e397c6ab4fa780ae05147cf83b524120d9477f83810e2a3e9c34792991ab60164912c2011ab13e7e77f814500ae06dc07383bf1213445c7af438180ae45bc1dd83bf1f3d05160db8119121248940db92091dfe045c0a283810aae128c6ca4909836e045c91281b71dfe242493c527b8a0e117c2365279876a039c05480970232364422c8557094624fa8acd1590d6d24260db8117121149be1c883930906162435549099dfe4894904890909060ed400c800b07661a3c1c98589077e0ed438a80591b0a16349428d830402361a652cca50aa10b4e16982c90ca549a62ac86aaa4c307742c852558cb219542704d1f80ce019403480a7014a005400b924d1a3e349c11083110281493604b800b19ad490e032806b1ce548de23486529c9b055c0a68e4ca44b06dc08c81b7023606dc08b8d92a41b190c32882f2a41306dc0739166a3531b3435551a1846a02028cbc09700164a2277fc1b71dfe465c073926ea32f06dc0918efea2970c646e550d7889620c285ec0a5002a) (q (ReplayFast.packedGroup 6 0x51762848513160101ee1bf807aa8b714c43654c1d8a363074362539fa73e32baa2cd1b106b14e7e257939f0919515e0eb934d8bce4d328aec50922b937ce2b98df2a2c715a42f39162900b19744024f9d9f3a15f2a2ac5291b9501de03b87e4a8a706ac0848f58a8a317bc2f38a289863144c6184f9d8efa3e72961d2c32879513e33192aca89b06ac6c981191ec14dd6a0b8730984f309c20849db93b61ec23c6c2b70f1a12a2586d3751619512e33384610a5a1e5c35d54499b4250bc29b538f88b64e3aa23c66f0f6d2c0e2868505160551162908c331605510e31383588f731db43dc515f839e0a5c8af4cdf8a0a12f466f91488f4f1e9c2a647e18fc24b5a8e8d1d10569510603a8174a87f17ec4f2543d8ad21772a1dc1d3269950e614491c4a86f4764a1acc2d056d50ce15d94318e661bdaa17d1c508863682a16c43b0a6d50ae3cd85da9feb3fd415a542987de1042a13c67119514d062f49340a24b0dcc0a44f3b9e763ec408b90389d270df4893912508063a4aa12c17302ea508e01f80fca84303bc9b2541f89a62b2aa0ec0ad08b1506e2fc851f269d506605782892079317e070933a89db13b462f5417a37213eaa0ac1ab111547561be844b098a475493d54138a3e0c546d04c2f81de3c6c6174ca588963292a08c51f0bb617e49a7540f80420094234535581de4d52a06c76310121adaa05c37d233d50260e79298a80f1fb43d1859ca80b04c40b95403a79232d2a00c7411a094ffe28f86c8a7fb06ac1a353f18a264fc23c2c45f07de13141be844b08da10443ba8784a7f7147c48353f98cc64b629fbc5f10bd2275a9fac5f10bd228029f9c011004a0e429f8c50f0a122be29e4c5e92791341622f8d04942b17a42f88a14a7df17a458453ed8a4a277a841c78721054fae331865f14a54fa60e787d2a7bb13249ee53e7961a134456653e18cc60b0a548d3e115214f9614b8342a7c72ca422f8b0aa7c3134454153df95c22d4c5a78b4b074217ec89b53dd89662b829edcf931bb2047480e53d98cba198c32f8a7aa7af043c1745261804a004c2b79260887b4a4421d843d269d4f56274848aa237408c88d8549223905de037806d02ed4f4e18a86c8a7a302bc29b515d8fee46e48ae53cf8e76143c34b53cda3a20ada515c5e90be228aa652c4d319494f2e2f485f114514f262f88a0aa783116c9e053c78cc212fc60753c58be62de2276d25317ba1f948ab84ed26f54f0e0739010a7834ac424853bf839a4a329dec1bd03b94eee0e782b4a77314342828afea76f14a48f8478d8e661e329dac36907f149369268686a76706940ad53b19fe624029d7c1d714114eb603f9398a64303ac0d19320a75714242878b28a753170c27453a5855a18b29d1c0c70c594e86030812ea73f039c8e6539d8a1e142454d539b8a122c8a9c7d1b30f5e0ae49c78580a73303ac380815ea72b011c1c94c5f98be4d2299bc5f3266d4e4e0e78a18a6c715ac9b15391897e27c29b6c5e726d94e3e1bd80e709214e3628b850f13614e26287851713654e1e2878b46a70b1f1c3da859c86ef17cc1bb4c1f8a122c0a218c5f325220fe4218843d183e0dda9c1c5f5183d47968f286829973179c65c88c0a70317bc3b1537f81de11ba3adc7af0eb54df632f8c0ea6f717ec33286b69913117c644516383a2458a9bbcffd25214dd6283850d16554dbe07788869def17b43b14eed9dca3bdc2cc8eeca6db17ac4f1527d8fce03ac93e53659e3611d29b1c3a1097e1a143f687a30b354d8633686d29f8715ac2fd8fc2994b06ac652535d9e3623927a2c45d1e894d669ac8764a6b7075c8a8d1e722a14d663c391eca6ab3c6c8f65353895e303a9a7c6710d894d369a6873705694d362b4877d0af939de2fc8e76a66f0ddc99b53478a264d1a9a5c041011d181622e846e86eb0dd43024be183ae2f823a9c7530f4a4d2299bd33718414d1e2f3934686ef00940098376a66f02bc04e9336a69315ac2fd85daa68f0e149a2c5691cc14d0e03f823aa68317b42f88a1ca67f039c4435337855a3ff21bbc37706d24982999c5910b860e42998c0f1110d4cb60a2887e9327144c28b850f132549e60d387e2918b23143dd4887910e40424bdd27912f54c8e1008342a6430c6c933531d81e2473298cc65f0d054c4e32f891ca6171ad41a14ffd88623ff2984c1d312014c1e078891ca60b10c461053018cf21b2297fc0f1056d49fe2f4927ea5fb17b460752f78bd21d8a3f0c7e110214bd60e992e98ad2179c8c3857ca5cb0a3c31652e18ad2179c73b52df8c3e1b1237fc6ff187d4b769268684a27317ec89c52db8cce14b437052d5834a25e2965c7490cba1b6a961c7c70f5e2302960c0d701ed3d0618b8f40a57f051446a52bd828a234244dc1451135232e0a288caa37b46f41854c718cc231c2435c021004621ac1134c15815602b460a52b58046004c07e52b38bf62cb2958c0e7056d4aa607782b6a53f4c743424bef8bce2fba94ec30118d1178e2b586650bc546de18c9253236e0c1263bd1bd176921c63fb8c77237221c294dc6770b65305660a82269ddf3bbc4055299a3ce1a1a62fc65d18be1f1a942c68f1b1144e629683a1227133066608d40a5031cc415a527983de0b1a926d27d0fcd490e3388beca2532cfc5b18af70742148489a50bba1762d3a85fcc2d068d) (ReplayFast.packedGroup 6 0x195c861821d0a3a31ac248864904ae1fec2af85cb2511457e28e93d4a257453c9ea50c38cae31ac10e85f3218613a428e848b223f192435550c3843a1474635816b09d2124a826c52d0a522ca27a1d1d513f11f162fd88c68597376486682052121087610e82cb0f8a12bc60f851b0ac611443fd803f0a7e06641808d30983f146c2ae47c58596087463585b50be63d0c2c88571044a1f1460f4217842e48aa60fcc1f145a2c8457b90d5039e0df48264c1f9456307c64e47c58aca430c3e293cb1fce447c5518a8d156e2a6422f8792a23f517418c86e0a187146c28f84e70ab91f16a0487c4a01f0a2c0fc4f0d9b7e3c34091900ea0470a3c30c4f25a0463c940918de6a183430c35a90c0a1ab4ed45164a81862e2a02165c2cb1e87010410e85b50be62c0e3fd928913c3031ca3b42cb843a16d458182cb0d7b2a449f8949d293619744f08ed10d7927860e793ed13c10b2e63585b5043a3d0c58182cb27e217cc63585b5043a16442b890d516050b2e14980c70c420ab41408863015e0eb4055853b09c2447c9ef85290595447e929914b0fe22be43af930b223e52c489550d5a1aa18b40648459015e07e41809052a1ab17e443190d527961fdc8ab8319296543568a5920709c22be4a58902906824352581c21d0b6a28669f38b03143228ac64e915ea4c30c641a250dba9d24f927a1c21d18d617cc9304c7d9c1a436c10290a68e2351c42f58bdc8b9b3d0c70781191f750b2e18c911c843b31ac2da85f30cae08a41888c7d0b9a146ca4286470b220fe4124825129ae0ffc01680070c5a13cc3778335249209a45fe85d7057a174436c81b505961c4410e45cd90c617342c385cd0ae20c442f994bd04ba168ca60c4e1298152f604183110486089c14494bc8b9b218c2f985cca7b7118422e8b0098fb0c442f986572932218c9ed47dd856a1f7463e53db8be615bc2e6cc6b0b2209440e683110b6a01d42e6808300ea140ca7393daa25314d489454b186fa531a9edc4e127b6526c94c82b50e62455ca5885f927be53b618c92d6a9cf32ec3ef862c8b9b4fc49ed949b29ce4bac098817301ce4a6415a949f239a1ce42e68787163a3ed459d54eb86321cd2a74ce5b0eb1539e94c94b1856a0c6439891572965526e994949ca7b7526ca58929927b5539651e8a41098e2922685c65d1a16313a635c5b518d5538e10c949ea9c319eca67865294730c6451c4b1f8bd22c7aa63c319298d32962878ca4a103073c74a5053a102366c8299044a2bf4ed455f915f167d537e0e7820899cb13147368ce515dd2c3618c8a9896072c0c58654dd85de536e0708652a8ef535431653b584322d92635c043276a31aca3b54d9863247923e2c7c51a3d533e15794cea91f0164053948ea9af53243555477a76a50fc2f994d70c5950fe02187faa6fb27e450b84c514051f168a587c4901f51dc51646bd94321af43e2914b145217ec51247c5a87e279a35ecd1f1452289435e8a17279615ac332880f0f89286650c8a2d144e28ac287937ca9af4ed4021928929ab026c04e8618a9a751cc9ee54d1942e149450654b7943214845075081a96e42029dac58d2769533e1588026a99b10d422c54cb851a07e2a64d1fd0059531e2948a84a97317a43e946bd8d6e1af43328319156d203e40787ad22ae143c2a584010fed4f6e5b294b915ed4ed69da93daa933521418086cca7b74f6c28e83110be6195c18091a88aa3143c2a8515b9bb6456c7ca4a39863e28e22a8c44b0aa14f6e02183110be6195c1c880252932531c12e93db044e5214143802ca98f0a840fc80930d554f6e0218391004a0c4412e8227015613ac8cd8863021e0c049ed54c58a524f7a57cc52915f1526628d816d2931530e4319488a9830c04a5fd09120ce507e1018dd8a7bb4f74a0f8b0aa97b09743168bab044d2cae5a883ef165552ee22c862ca97317a4225885a8f0b17a43c254b7840e08046d554b58a52452a493c9270a42243a478c4b111e152be230852d23c152a628e914f004e03cc246549da7e2527455553e7a95e52a49f354b1a53252c2894d12916a552ce35e8cc7166e14945a554b195ee0df45904a9195222a3454c84c515552a4654884cb098e2a12a57caf7164213145a954a98996131c571549da9525272870d0e1219a0d0480e54ad86320c1257cc52d15f1420684090531b8552ae02380fca9532a8c2928aaaa94f298452b8a4923aa29aaa52c51b16f1036606c80db0ca5528e15882eaa94347fc0b7549f856a0c6401b47358e6a0ad2a4ecaa315324754546549ba5322d4aa4cc4e110c60c04a4454978cfa194aa43cb0115ae112ca435495856a1cec3f89154a92707bc5a554918a124b6aa47c057014a0ce4174548d8162020c62853d786024f5aa45c319066d52266ec901d02463c7aa43c37d098a449aa42c51b0d553bbe777926aa907020c13054818622020c1528260a8ff13044f7547d896e13045414c1f8a26307aa3dc00b0032016c1cb83e4a8f312fc547546d896e51b2a3bc4bf13f551d625f8af4a8e712d425f89eca8e312d425f8ac8a8df117c2839416a8db130456545838b060ad2a35c5090ea14d6e9ad8a3ea8d3075c9945467828a2152a32c4510a7d518e18082e8a8c3075c51245db8ad2176aa2fc509181d3c46788927aa82f505c3fb47978cce14b423087970d6d)))) (q (q (ReplayFast.packedGroup 6 0x39f2737ce6f045a41427a1c319060d1b76279802d0dba150a79dc1cd23cd3c960e692989e1b4e4c15a4dcb808a05e2697c09501420ab2682c27d0445339695b81748a7702bc29d4c7d84fa08820f8c51d0a36218c0f84a1984320c120f8c51b019e147428185b503e11af604c941c83e3286435e831903e12eb695f889b257a051419b831b10fd24be05592308b9b17c465a453b813a0ab2067c03b0be60c3c067851b02ea05e42e692b926e1033e187833f007617cc32b80cf0a3a1aac4978229054e1c4491d826103b200b498f822726ce21ac1f39195182a3ff493882670dde47fc279821b0df614ec216863f254e0444397492f8be614742e647c186ee30820f3d22303ce08b400345cd8cae0c3c35586470d9e17342c84785837608922e6c30f02ea05e486187c0819f033c187803b0be61e1415381d90b9a09823c2c8630f091efe04d80af29751e16067877b194e033c3bd803b02de47fc0c884eb0e411dee0108bac819f0c3c01d85f30cae033c35586470b221b3e466817502f201bc86180d72572011c01682d386d2009a10ec3f90ade0da42c840cf8a0617cc01d830f0e2216d41698353062a08749f387850d9e4df40678ce51601087610e81f18ef6285465a8b4f03e2285a3bdc92f0f7e1dea169c86305a51e1650a8bdd26fa2d3c0f8d3e316962ca410c81f08d9f131c9fa8bdc85a700ec16985f3061e1c44281821d94563274590821d16a50b4e2f9803b061e1c442da86cf09d60b4c2fc862106aa0c547e782cf066e31f4a688fe7039e2782169c5f300760c3c388850305a613ac3c293cb27d21dea3c2c92f062a0d5429a8784925f372c29294028f0b0a8c1a6862b0446446c49790c08e5b004401293328d9f17cc01d830f0e22140c2da82d30a061e146828cb502624fd499f816e85a70b4c39686ce9a0b1e149298cb50fce4fd4a0093c88f0b1dec3c287bf819e2e6459d47858f0a149418f94a68f0b0c7c53047218bc63b846a68715823a3ac2388c2a704c9178e1af87151ad10d7e08b81191b2508765b28af70f0a2cfa0f8c3ef0bc5034e17e92628077087418785f30cae00ec28e86ab0c8e034c2c88043086200b40f8835f0a861474187834d09e61b7412e8b2b050e430c9628173250e121c36886e18c3e158a0f8c21d0076034c218821d0cae17cc187851d0d5600b43238591008607c41afd2630f7e4a220f8c21d0cae17cc187851d0d560ffc035802d0c8e16441c385430b6a0cfc1a684f3251e1b74114808304ba2cac1af8ce921864b142e892870d5e0ebc13587210e5d034e10e86570be60c3c01d851d0d561c4406981f10f7e34120f8c21d0cae17cc187851d0d560ecc2a09327000e01a4324833f02960d3497d84f30ba24a8c9478053036a1b840b0932f05fa4a1c15e83250da206b4385870725561d840f8841b26a13416020926325111c4610e86570be60c3c01d851d0d561b34069871102e613a49978c188e23192428e81610dc3163424840d38cae17cc187851d0d5610c401640cfa7961dec29286e10cca2e645af403b843a0c3c2f9803b0b6a033c28d816d02d2034c0218391004a2cac38849e1a3a21ae2388c5f3287e27840c340d38a0617cc2da85910ade15c459580d309c21c44a444b2b854e2c0e12e85cd8e4e0d52069c503044a034c431834d044a0fe4595862d01921164a6680af015a07e419e82d109c23c3463e8b030b9a073ca5b45cd8b9a3cec2eb90bb0a520b4a595c34d062a0fe4a659023051e13846829129165534162fc920726152c0e82d8da5040a4122069c0d30e234f9ca69871127b9034e27580d31e1a3c945818a2b193a4352581c92f0e5a073c3bd492f85a6494c3f387410cba303c9fa93c9060634123bdca0d140653447a1472d839e285a169ca151969034e8288fd5060641b2067c5f30b6a0c3c19f806d0296195c3558647119a1b342a18591125e00b41a684f307664a3c0678173088a4cbc0be836501a60b4c2a081ad0e121c3c91e86d7027a1f0c36e82290106097414e815119d21dea36ed2231a5d0b4e9c582d2819f24bc016919b245900ee10e830f067e17cc32b8041264e033c28d94850b1a0ecc36680070b6a00ec0348161088a05f417e8ca7004203540ee836504520a9c02884f306aa09a494786d1064a4942067c58d043a0c3c2f98657019e05b435584eb05a7218c37540cf8b6a087418786570dba00ec34d80cf054e498c1aa858705a60bf2367cb0b15c22ca41be8f1105690d7e057828f08b24e0a067c5f3160500ee9938041061e0cfc2f986570d5618e4366800706c600ec9bf81dd04520a9c21884f3005a0ffc13492fb06be17440b9928f245a0a7406786cf0e594dfe18781732187009401091ff245a02b43efcc2100591b762da821d061e17cc581808324c610c42f985b516060a9c1aa83150cae1924355850308b601b417e84eb064a0c9c97d90c327ce2cac8949383299a1f7c36e5129a7ce13ac30c8fcf08821b7663e91290d0e1b74a224b2b95c62cac0308e02a18713ac15385b521864af49ee80b126164e0ca6687df298a31f2985c61f088631f429694871651430e9298dcb0fce1e04431937f15f12c0e0208b0298d71244321865108ce453c0dc87eb85de1fac175421da186087428e8c6b0be6195c9da849126164f563268590a76b05aca4c530b8082) (q (ReplayFast.packedGroup 6 0x3ca202ec05d03da205433c8897036e23ac02b8015001603f4272810901de3ac240ac8bf00ba07b44a992990152029429e88eb0a1a06dc02d805900ae20548538fb9226a2344404878123d9234632d86bb0d6e0afc2cc88970cf624f240ac05d09ca07b645f8015001640840f6868d01fa459a1d1c8bf0a52249a0f5c14503d507b63388675240e19cc02c80570a5207b447891f51285017645f805b00b2015c0a2805d204219c433a8673240e07ac26e852903da250c0f789191eed07b602d80590a52128c24c894303de42820f5c52911a9017605480a500b2015c1d1805d1ee2480429e86790212225a02ec3a3028a234402b800b002e01746ae8f870406225c7b481ef03c616e449e405d902a22fc05480a500b601340848105020e225c33d8feb127a14f494c81eb03da376c02e90f6874705144688815117e02a4052805b009a002c00b8fbd0b7a170c49e893303c6074c1d181ef03d607b444b86790a7a4a64082810720ee01746d343a38152029402d8059208e128c825853d0cf20bf202fc51d235501761d183a500be01727dec2fd1f0f22fc05480a500b6016402b867b0cf224f429e92991ef235ac7d58599040a3ef43108f86908b22fc02b80150016211407b81a501d63a7294cc52912a5481e294889888eb145423a520180b6016484584a3212546a6327864105dd248e39986d30ec6140c9e049159b5616646e948bf922a248c0a285c7117d246624b8f72922b051445f85c3122a46a448c86b18ace197c2f686b0a35305142de88bea17f17dc6f6cded0b2106de0db88eb0962248a827c5af2995176e2f385da9f53179ca1e4a778d263242460c5e71181297e1019200915b42fc15b47918a9622b435d42a5854a0a7c05846db8db651aa076c79114be03b453e8fa914aa14642af85630a3e12bc26c8a470db614243cc846109f604dc4b88a7706224fdc9e34a778cb21a4c53b86aa8db7198436d40ed81da136c52a8fa994be141c9aa4a778bca1d42474c047233603e2076c7910ac6158428185190a36147c52f8a5512e2118425b80ed08de1dfc8dc9206912b19c4362828f1b411f6e2738ce08f23114c30f8451112a224c22b929914fa1e442ab855909ce1b2c4748659062a442453b8a3722aa46a43f889d70ebe4f923c8c893112a114494c8a7d0cc21e44299855d0a32146c52f8a55209e25c23c8ca471126225422884c1253229f4330844702261f6c36581330a3e29dc1d88a5f074211848188fa9094e04743c8876b079d1f6e22b84510d2622544498315221228dc8aa87e70fe21e043af928b068a29540d186590fb625c42f293f70622521294cc4570ce247149a791090aae32a230bc6770c2e1b1a3edc7db14bd4a2e289940aa50f011c1c8527187fa40fa928c5330abd48c63808e5ea40f04dc27d51a98d2617d4355831112e203ac989486d90da1a0a8b5c0eb20212fd63088bf4a2970a04972512b8a622fb2884c32d065602c285bd43524c142c60d385110a99402e78f8dd902323e4a7eac26504c60a7c1134fcd8a4a476a786c0831f993226021804702dd283e037806d02e9203e2838c888f8b048c08b8d5a83e30c3c5b8403b8b6a00ea067c50f18e1022e23391fe807707c418880cf0be6195c180803b0d9a521201dc03b019e07c4188808b141e0c0440781d903b614745fc87c5291e44aa3e2c0cf0f8a07c401d8311141e203c0ec808b17f2076c28e912a95230fe40164a0f83e20c44045803b0a3a0e1c2f986570b1a098c13286ab19d20fe404947c58f8a4afa045c5b5019e0c040f883110be6195c04591a893c305e40ba80d7194d022e067830103e20c44114803b0be6052c28d8a0f03b2278411f8ce71e1a0a4c275862101162a449f393dd0cba5362786c3f92522008c6538f0c941f0c442f98a0e9e1b02b4a50408ba16e43f48488e8f1bb2442413881b50bae022a540ca81157d2f8e84382031b9d2eb60568a27a52200b2507c7d9119715c439647c5828a2eb43e288ca93c30984113809b015e0a24a5d480f8be6098c1328591054215c411347d984c6099415082268b3b14a43ec44ed843230aa0f8c5b503e10b4e18c89e083e3033c0f893cb0b3a283a0f8c0cf05a613b4a3c81f1095e289ca3a880f0ac615742288301043214fc055892f0336088c85490b10682402a276c0cf03e20b4c2578a2717c613b2753c219047113b62768e35839e4ca25f1d0272295289e1698a27101e3f5425d8b4d1e1a197c9454a27819e167426182d38b6a0b4a2efcea71b1245ac6a042d385a628ac06785df141d0f3603083cc941f2afc51690d5052e073c5f193ba8bbf50245138a0f0cbe517a169c0cf05a616762ef859c8bbb08649dd8e350bb9177e2ef91d18632436a2efcabb156e2a8c10c85fb07de14242ef42d3819e00ec1699129989e446e3f3873327750b4e62787e70e8e0b4c276c9e513be279c2f484ec83cf13cc0f3835a85a72f541698f42a1b7073c86d50c184560d0a7eacb53039e3f52857c50f0fa541b61c38465092141461a182b51ffb08ac1824fd5856a17c49e7480b8d6a41723dac211060916764f48a2514520c64332856b0bf61ae4404880b10221ccc3da875f056a4c8c2ce4e85839a1f4a396c5f30e5939f629d862c85a704c4073816e80e701cc1694e6f9cde42bc742823120b539be737822b046a) (ReplayFast.packedGroup 6 0x7f2442c0ef203121de946862f1fe9079602481e490a333f435d484fa29e122a425c6a9091921161938356901b1e8c4064839861a4dc2415c51719391f7633487dc902b19a468691da8ed317b45ac46b7a3ee07ea068c0d102fa04f22cbc123023a3a921d1c7810ed10afe29b8872836f0ca417e405d823a3db201cc05d007222fc02d8057036e165c35b90210a3e1b1415f9021117e0e8c2a4810900ae187c7db46b7917e06dc25e81090b2e06dc15e805705fa3e4a2cbc1b700ba165c08480392042147c3648315117e14843378145058a1cfc3c08c331172137446b45e38bea46322dcc31527fd165e0db84e50b2e042415e85b90bc6016402b82fd1aba080c7b845e38212211428e8659119a0c3c35582bd00ae002c00b82fd1ed2162c0f145b9836e017408484af007202a40528d09062a43922cbc109095e0af445f805705f6459c7ac80e7035647a445841b7a30a06da2cac50f03d7074c2f687d2836f017445f81b70a4207ac439888483d706dc45f852103d606ac450449f8a1a4d520f5c1b700ba07ac24f84a32622438a24fc1b700ba07ac02b93111eb10e8e02d8057093d07ae45f84bd00b6015c0f583a30bc647a445881ab093f3d8425190308747015c43988970cc2178c80841eb828a368418a81eb04f2477c2e3887e84f3171c44d41eb917e015ca269436836f408402e88bf00b206dc44b887311621adc0d580e7115a36541029008836f22fc25e8661278609e202ec49f074600e402e81eb036e12bc45f8f290fde1eb43f291570fce1ccc330867f00b6016402b84e509d20bf42ca852925ae347c18a85f905e6486432785b323e2404415a883901ce074c28e892d071212422cac943056a074c2dc8938893f01740f584af117e3ca43f387330cc219fc05480a50a7a1394274849f20220ad49dd881501ce07340e98877109624e428e83890bee4f542cb449f895e3ca43f287e70e66198402d80570a52347c2fc849f0b32249c7d58119056d0e8e01c805d03d60e8c0db449f80b6016402b90a31ef2165424f86d2874707ac15e9314836f02a4052853d00ae06dc08483a31f2906de25788bf028a198433f80a9014a14f402c8057036e226446a84e505de1944808881501ce212c28e8596836f3ca43f29157028a016c02c80570a524b5c87b9093062a06dc174888f0b7a21fa2ecc0150016137407e41eb83d6017405480a50a7a22fc2ec929904f3015c49f82790232048c7b146b7917e015c458893f03563b8c08c8f628bb31a3c8b341eb80ba22fc00a800b01fa176494c84dd03d5176607380a9014a14f401c88bf00b6016402b902112a6199c2ec868d112e0adc398915725ae1adc18a85f905e6193c2d9893d26f62522346c2bd05f9176602b85d910a2225a2ecc95300b2015c1748315279a4b5a2a3c131060d0afe24c84970a8e3d6a02ec3a30152029429e918300ae01748c88fb88073017401c41eda282498202ec4bd117d00e601c805d03da0afc810868d0cf2225c45f80570bb11a3601c805d057e02a4052853d204207b445f81ab0602407a2ecc2fb28a50afe346805d117e4a6433c80390cee24f417c8897014e029402d805900ae20ac7c6908b057e0ccc2ec482b80b2015c25181ef1ee11a3601c805d03da19d445f85290ce2226402b81ab02123d643468f6083db22fc45890210ce214a4459405d807220ac0f688bf0cfe196c29488b30cf20172415c1ed1056196c45f86850fe21d7c33f803900b206ac1a382fb1b120814801482b8cf20e8a40dc317060d176602d80571f16128c86f41ed807207b435680a50cfe02a402b853d0bb20bec8ad45d983da029401c867f00b20054402831527ad07b601c80a5117e196c054805903da19e4459853d035640246ca8205253d07b601c865b0cfe017634287e70e660bec95891668073196c45f805d03da00e440d85d91056243a2ecc81b0152029401c853d03da22fc02e867f0cb6213c33d882b00ae1764442484f9a3e196c41588ff0bf6240a415d1550fde1eb43f2878b0fce1ccc28284610a9a4b8c254481b91e201722ecc2fd10a1021e2239382807307b402e88bf11e200e435f865b0cee19e434287ef0f5a1f9c3d9850f0a96111c0439151270605140e788550b8621a2043c447111e112c43f93830b86213c8ac888c809b143c3b1403980ba22fc47881ed0cb619e434287e70e82025c0058039061a0c3c043804d110a416440d404d8cb61a143f787ad0bb21534052801523fe1f943c59011009a0c54449882b08c246b2449c05900ae05340ab8e328bb31414288882a809b196c34287e50e7a4bc416240398cb619dc33c86850fde1eb43f2873d0fce234418a850f0a961534061891900721d043a3865b08c2452418293790bb2224a01cc78b0e7a1d043a38733009a0b0c162846122924c3c15b82b5060a129c9578361084a00e413888dc924f016c6fe85991c21246644291c711fd234646886ca91e312ec45f48d18c420d520f6c8bf03da0e8c33c81090a42221240ac4d522d507b60f683a28b2f12441c48939093b143c2f68c7083db19dc45f852111fe22fc02e84bb0cb607b434287e50e7a1e2c255849d058e165ca27449d8cb612ec33c86850fca1e2c25583a110fe1b4c2b385c3111907b645f8521093a016c02b80591ee619e40f78884836f166468f407780ee))) (q (ReplayFast.packedGroup 6 0x9dc1108da8838335e46ba8d7d00aa107c16882d51aee35c40c08277243d03a66b38403111e3592004c4d9000202dc0ac807503e2150419f811700ee019428c86590abe0eac0048d6b06ca358c2ef818300aa10ac0d687090e0e48f43b080e91aa6249c6af826d121e165a074cd6b01a20fd484f400989b214642af83ab08f2000405b81590066150419f807700ca19641fa800902fa06b43848707247a1b9406880810382084c02a876101d2375427a8dda842737f427a8df683830fa4702842b1bed03a6114853904ce08540748dc109ea36f2074c2210042338c16c933a801302dc910800100ee00cc0ac8065067e15046c08d791af6060c02a8361035a1c2c38487070dca333c0408267045203a400481af042608846b9419f8a32136c8ef855d0f8a04946b4407782460002015c4bf281100060ac85190002158c26c84db00ee067c2af856324de00ac14a80b7067e15040d687090dca02040e08449073e3cca14ac17d02fe23fc91088dd1d5d0706114804f0abe158c93780b700ca0cfc2a081ad0e0e1d8413388f1267200841108215111e22e20cfc5190002067c2af40778abe158c257851f00ea07c44c68077033f352c201888f1a9101de330811d1306118403b400180ea07c40ac8001033e070414a817d030624f49108eca852b02dc0ac807503e200040cf8519005607042ae84d9067e013c1b180650a8219640d687090e0e1b94040845108ae0fd44c182dd1e423cf448783e91e2a0a543b042dd8452208c410852b0a5a1d844c7826710e644244b38223042a0c7478341c1823a155c13981291d61067e1f985190aba353c26c83ab1a8e128c69992211a6a0fd41d48982800301d40f881590a32150432c800124420e6c2ab81c1127a067c49c8d32833f0704015805524420d8c05b8065067e06b438487070dca0204114811d1d6610ac4938761033e3aa20e0d221076a0eac4994001876a0eac05b807503e2056419f85190a821964172817d035a1c2438386e50f4200046a3802b010217c40e0855d1e6e12bc26d83f51e62109c38941c18aae04a479a4001867e02dc0ac85410cb20b940be81ad0e121b94592923d03820c5416e800107e7155c139893e8003353c1fa842b1a920d8427a83f3027a00042048b9901010b760e0833f016e05642a086590a320b940be81ad0e0e1e8438486e5076a0d8c03a81f100560f0404087150aba136c1fa811d05ba17c40be8eb31d5a10ac38947158782155c212c2730e4107060ac865905ca10940e08557127e0f0438a493f9a9a235608f8d32884b056432c82e504e607021d4c4f51a9109ce28c855703321234233810e8383015419f80b702b215040be81ad0e121b94383836300ea07c403285190cb2157425784db07ea07046a78f271e7a00ac21280810ec208a40cf41c180aa0cfc05b817d035a1c1c1b1806508561d8413388d51a8609dc13d82731a76354469e81c1075123561fa833f016e05f40d687070f421c24372802b010208a42f8819f1e461c4e27a8409134e32d4297419f84da09dc139819f121e3be43898f0485cb0ed41d58363016e019419f85411a6a3b0c027802b07823b242ab8ecb030610ac0d687090e0e1b943b080810452235416e8ebf04ee09cc75b87131d710b760cb883f021e0b4417082dd05ca003c01194dd0b0a0e4a49ec18302fe3aca493c193245d0e6e28c839a8e4b0d2c314439b8aba1c94246419f8c560d5a0acc519073615740cf8159090e249c0ab9221076a0eac2438933127a0184699493d823a24e62518d4e926740946a34927829e055c0308d34873705641da819f02ae053c0a585190aae0e6c24683ab0e4a3b0c69a83c11d910e6e0a58eff0296053c0ac819f0aae0ed41cd8047124e047c09480f701aa354a493c7ff1fdd0e6e023839b01ee0354493492d8726008c07b4927924e047408f8d7e924f354c7a783c11e95243e1a7862891af239c22243d187a20eaa0acc51902b2121c2ae804702963bfc0a7814b01ee0354346c68d0252047c6a9468d9afe04747a7415982ae146432c836311ae40ac25784d909b605648c5815723d2243a0acc8d720561364257868d0bca056464e48d782ae053c0a5851908f215743928d3502523b22346c157029e052c28c892709b6477c2ae848d0f8a1c9446a419f8a3219642b184d909b6121c34688d7033e249e2fa890f80fe27e20cfc5190ac6157c93784870cb2136426d868d11ae053c0ab88ff244202dc032833f033e23c46a38d4b00aa107c30d86271aa234fc03f826f0e5d235e0ab83630ac6157c937814f02961aac8c588d7123223fa478c11d222e23761df8eaa91af055c0a789f911e20adc1a78731252a0c2c11688d68d1b055c28c8563090e0d8c26d855f24de196446e890f0d561a340a58919832a48ba346c157029e02dc03a8065067e3b0c7638ebd00aa107c1a783491d7633b4136818109424d5c3468322921f056433085e50a324d4c2b14903801e22b247fcec31d8e0efc69a48f18bbe488475e48dd82ae2f5246bcebb2442165a3e2c1990225165e2cb87c51a7d235674d811d1a69234603480671c7d22e678584031e1122b60118392914345bc031489992da07bc4d6428583820a140fb48978d6e07f407080ab0229224e0fe80ab0225168e2d18ce70b21223e1b4918082e317d40b8488d851a) (q (ReplayFast.packedGroup 6 0xeec704407780ee40ea109c213062e29ea673ca75062e2aca66ec319063e28ca658c31904252a0680e8d8902423d6251cca391501321e090812702523a7261dcc7518da103c5d94bc181d603bc4ad490f99623cb2396c72d1e72101c715472d881e0ff471441c5804a071439683968b5f110482785af004a05223edc90f0caa0a9c18087da924f249c68747db8fb634f432c82a72846311c0918d628fb730ec2fa86a31782195432c82a70602080c6438ce70b7a35a426187da98772f0432b86550cb20ed431585c91876080c64985ab19b333fc66ac3bb1aa130ee32a83b50cb20a9c1e483010fb52f066b982a7178233646b98d71047e30ec1538d7b081e195466a4cd99ae635c411f8c3b0cae19646bc8d73054e33645e0c65506022f0266ccd731ae208fc61d8655054e337466c840719ab0c0466a4cd98caa0c0466c4cdd8caa4c141808cdc9af7195c32c8d7980920e5a6bbc04701fd35c61538d709ae70a9c1288d718caa4a7269ec655054e0c044878d3d01aa301c6b5c11d188d34f648782a70caa34f26b4c6570caa074c5744d638caa0c045f2490f854e352245cc6570caa243c45c84b503a62d12487c6570caa196425884bb121d357e220814899cf33a467382629aa30e3c67c4d498caa0c045c54c3b804a004c61d4d478e2a139c67d4bc5871e2f1238ac0430e29350e32b8659071d34f61808c4702462f92303c2750c0d265e07789969a6b130425b89809a6711842534797826e1e5a693c011004a0e52686c5e922b933f62b48663246533c609b8fe899d70864036807100de01fc09b8e3e817333ac05c482f8a2e142441748298a2e144c4144ced89b24bca667c51b1285320628c84d9190123de284850f11ed2e860368071174113b62f584ec998b0fbc2f4942b09f1106603f841898fb144493c4c099c323ad20a9ce531f7e054c7664bdf88c213ea5eac1531ca92c9698182b4816f392405b4913964a244c691822b1a51244e11682311b3121ee050809f00c60cca426c91310f639044264b7d803e00341c94b259a4e365c11a8db68567009401182b2946b17d45bc49db8bd2145c3b149538bce50ea4a4c6950811250e34986aa927f17dc1c68f3e927b098c49cc0c7247d237632b88dc9267195432c84e6924f0efc68140bf817e02f466241b183620ad2487c1d3162523fe331928c91e3074c0e78a1091bb09440ef48b98cae19640e98b04911f049c0928b76909f4b1c98c48438bde14aa2bdd2290af5205e1e383c919f120562b38e608ff3179c9a247a183361572392cadb1d062b1238ac6570cb21fe2389c4d5160d1c3e077899a82ef039c35086a30cb205dc7e3470d86362052385c0a30a6d1c2633d82f28e0f086418546e983a64ca2373d30329bd1b9604182648dbf19641888c088daf19642c7c2eb05de065ca6e810e8a730c54182452b83ae21da16dc6530b6647dc16d44499b460f04839442580222df216dc28b05b607da204c1d310ed0fce18f8663238e1b7c92943ab872e13641c9439f809e0e7a1d4c69d0d32097436e439f80a201546b1439b830a05f46aa43638d4a1a9c0ba4361a69e2e748e243238a4a49aa18ec51b02810b9635286a904c10b7628e884e85b301043fd42bd8a0e117c2b4838508260fbc4ed429d808e122a144c31f060902062308fd080ef0a2403b8080852b1474248428982ae020213bc157029a38f2109cab9063e28d20c0c18101861bd20f2c289044d06b621983b0833f4424364415982b2054c0a68e5c82b3391c0ab8fc8816f02dc71340e98122386a05cce2d1d92053c77040b79db6053c76140919d6e053c76740819cb20534721407782a63f1201ac1d3039e274a000c33f0a32150432c80b702b2000424380771832070401a830f0d56020402e80e9069a099c05c82350dce1ba438686d7035a024414e40e98002121c03b8519006a306432c830f0ac6070448783548103011c2fa858f03ca009467840358002121c03b8c190a32056419f85410cb203a4114918b0bee00d43e7805c806b02dc01a80810dce1c340d6817b02fa040434640e98002121c03b80e9033e01720e0c1c122ed03a607480770a320004243855d0ac605642a08659067e00d410982311832011c48780f7004231f40e08db8842702dc40b881901022e74373870d035a06040bf8d5f02523e6a074c0e900ee146400084870ac60564133819f00ba08d41ef8958833f067c00040e98002121c03b85190ac615740ac8659076a084c1d580e884cf099c094811d1f09099e13b8d5a84273064023890f0e4a03dc77f80210d1a070463e8db90606373a074c0e90aba1504133405d842604a402e4267808e02dc19f8eff01ee1a340be81ad0e121b9405c826681d303a408e8277823e3732133c0610ef6084e6d2811f1aad0706094811d1f25067e0238bde826b07f40fc82d723ed03a67c28d5b07823e02068c0d901ed01de28c8001090e00ce99e855c80130c3c0ba40018a32000409280090ac610942ae40098002049405b815900ea07c40198541067e045c03b819f00ca00242ab926f01d248843e29339004207040be81ad0e121c3c383923d0dca04d40688081045217c444782131bae100c6ea42138a120af403282d105aa099c7008de507d2084a133c065080637dc6f1841f04270c0c1098761064632d4421421384ce) (ReplayFast.packedGroup 6 0x3e7e18889a70a12270c2f48f9f0fed3f1e2f681d30b053e7e23091b90102147c29689c7120e3e7c4df486f8ace21ba7e2c51f22d93efe25c84610a421e4a7dec5e913853ee64bf81ab1361387e70f83449f6b1ccc7c34fab856e473c40d4f9b834a03ac15b94311f2b134c9d04f9381de3c6a7c6c6c90f5a147c8584f7386323dca7c5c5e913313e1e3d48759035647642dc854c9f0b321c09288d49f0301b412d4f79a2960ce27b9c34525de494a7b8c1f919d209fc12d4f6981de03ac4ce4f63803603da7b0c1a3190e34da7adc66112390a4685e82909eb304dc9ba82b68e03142c0adc70102b53d3e15b87390df24e8278dcf1b1f451c3e075870e9e970c5c3f14f3781d63cda79fc1a724c13cf68ab8cc69e73193c1774f37834642da79ad2cb1e853aee75d8aa9034626ba798c97303562612673c14d24c1337666e8ce68c97191431e864b0ca20f4a253c4610a5a129a786c31f25ad181e8268b3e885310a43034ea78bd63a9a040c50901013bfe1878f0c9d7f02ac77f4c378a2a30da752c5191d4936f631d8ebe85c30b846de41e7a476079a0b8c2a702e11c2e04f870a9e4f1ab47f34f238cfe3f9a388c5f50e21234603288d09e2b03245d44c6b8a3231aa595c5f51655200602288009e170c347ea4f078bea1f62782c5f326651b3e34e86ce982317bc6084eff86565062629c50d23a923e647c8c5286bf046c1af4711861a1c42771c4c328d93b3e2f392c29d9b0d9c1b884909d972b642948ace85cb077c0f181bb05c93b2602291dc9bdf008c99d82df05ce0dca1b4c04306d20e4a613c34b0d55063e0c786b5274d29ee6138a7b07820ef41dc8dee984f309c76483c7078637e2764d121079237aa613cc2722453b1e8a190f29d87146426d855a9d7f190432786471b3137ce07a80f31be53af614581fc9d7706940d5897c9d73384413247b98f7245123c8c5290f213ade2fa86de9d6b0c5c7d74eb3862a3eba758c66d238d3abe305916e8eaf1d5c7944ead8bea0a9c70887108eb745643ad92589d5706ac26492649d53199c18c895122821aea752c4db09193a7626d810f01aa0384815493b8a360c3c49d8b6c9d37142c09b94169d07146c2b14e6988be3ed427d839d81ce5012083c5130739041608381052455397632b917c9cb70c549804e598d96188c1aa4e558d1e498a729c5f52315391e2b385ed230e21ba62cc51518b1224632c8890984f309c8984d3d861a34f223ac0f108e9390e1c0837b26321f9c49187e49c83179c2f789e68aeb15d41134e3d89ca114c2734e33897a12dc2608ac29c63121c8cc4e2f80d24902716c77b1c9938ae15983729c5307bc08482c6825704240954e2785763fcc95242ef85da0bbc145827c9c4b400c7b8811d1b55388e14581fe9c431184200840d09f246ec8ce4e1fa3ae0b0a70ec1d30fa5386e0eb8e5a9c332bdc25d8ae29c2746c41eb4e1183be078c2fa933494db0a3c0cd86c31c22384c536830f1c2f4ae40bc4a6d851e066c5364e158d86110c8114e1380120ce2708c51b1f9d25d607580ef12e938162b3866b0c6938062d3888c8c2b19dc29886150d89379632f928c9bc70dcc8c4499781d6265a6e0c5151cd1298e53186c89b7b065c14583329b6f0c5c18f8a8e9b5305d401f81729b4717b42f48b5a900700fc401412b81d604aca1882b69b330dcc1d747a78a4a1e9a6cbc5f10bda281a6cac5f1141936068268b529af3074c6bc82ba9afb35f46c08d87040640026c0c207040236126becffb1b0608147fc48678bea219a6bdcb3325662cba6bccff30afd35ce011801301ed35c607780eb13211c4e267871299bf148466f4d319a62402a6b4c6430ca20bb26a8d3490ad64e1269ec2a706a134767068e0f0d6a379a613ca7b078a37ea540c5090bd20fbc6138080838307045404d1b8a2a03c49b24d0f8bee1642685c31f0212130c68545b1896a16c25d8c4e909191d9e944816e8b6311741c2851308d916b6442853d8fce4552297c19b0a790bae327864105d5128607d85de87af0c3c1aa417b8ff6004c98240bb817605ea178c5a5197509f68fb81f881cb0d9c68740bb81760f5a065c0cb05e102ee68d80bb1ae5038e36185ca81bb038c072852e8177037470a84a10176387c1408e2304fa16b205dcd1d1c36388416a80ba8943128470d85b11c46346c1028e211762387a2d8c0dd1c2a008411385ad86063872250cd3d094114be2d685b10ca502ee05d8112894300840fb442d87b22e421ebc0bb021d0bc614192ba8177346c05d8e3105e2386c1028d6887a7338c11343a787ae06b2178c17b015635c4710417b9c2e346c08e8e12817702ec71681291c2d02ee70b80ab023a384c71080bb1ae2386a05dc0ad085a04747098e210d1e0f4c71380bb02f6013c0cb8e2304f6064470a806709421d9c93a9273033238bc35a82f10a5e0ed41f08d51074d14be7178e1502f602b427485410a5e13d49488e2887a70f6c1e9918909d2139c1b88cab8a321242178c5930b320bc4713442d885e10b47178199195535c616a8d70885b10b421184291c4e38ac71483d70de535ce709811d1c2d35c60fb8021267535a63108e1e9ac7037ca6d4c7f86da31fa6a8c35d1c4934f616a8e209a3b081468d4c6398c60c1a687c3d51a3915160588bf50a8a2fb253dca7b1be20efc8934a7b876e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17e497040f988be0e142f68509028a15a415e88c101f2147c3be85f90d8a196c3a14145902a2bb207cc3ef208d02a62848ac515d2117c57385e922da147c4838ae50cbe1c72052c38507de0af4a0d9046812f0c54183405b861a0d6202cc0f11aee02ea01cc38d1d8a124200ccacb070a2ba200bc1d7130d00566b1810e801700e4466805b0016005407c801701ee0c3ca5280970a32006402bc6250ac5005e02c80f910fa46d400b85c7028a016c07c82f521a1005e8da814500b603e417a801700ae16dc2df887f118609e408481d31aad025e00c887d028a016c07c82f5012e12dc05285bf1169025e005801501fa016600c80570e41006643e868f01f1005e01c8017001603e40f185b7028a00642e288c6803303e400b800b03c6171400588cd002e016c07c887d03c60774457809703c248fc28c9161104a02ec05480191842051417a88e3039a016443f8e67116a07bc6e084071df921f643e80f9115622a2471c03901f2233400a800b002e07740f181e1115e146407b80f90b6e016c25791df236a12dc4714b7f8a32139a42ac30f06b103e607c92bd028a03e402d88cd16fe45543f387330072146415a93bb03a621544618b85861a39725bfcdb1099e139c02b8015001603f4390491b8bd23f4a47cd07b1c1a080c853488184022dfa434c627179915266c48ddb0a92375a0f0c00b002e246c0ee40f98072016c466805901f20a9c2fa81e1123623e48c58b851af9078602d85c3061a025c005851b247e3ab207cc5c31102114c28c851b232e002c00c8397002e078400a80f9104a21a47758ef1081e02ea440cbff1102002c00a80f7002e077402d88cd0b86189c4348ced104a2f6c5e68ee89103002c00a8bff01ee005c0ee85c310d22204676882497ff016c04b8015001633b407e928903e12e1602c80570b2e2e145ff820516dd2e1608e811716d5246e02d830d119a002c00b8b75238123ae075891c910301647728d39040a3b9a418cef91a7e080c77348218cb21e3628c8942855b137c8ef40a782121e32052c8e31102016402b81091eee016402b81092496356202dc05b2622029415688211b4a23ac0538dcc9043208410280a71edd20861569006863b20c46ac4279824e04841018e9e814b005c052800b03c609e402d42ad814a016c02b8017063a0ab47c28d54863b029c02c805704cf35f41338129023e489402e42ad970a09e62e28300814f00e4052862b0b8633b4a3d40a58072051413c88cd014a025c00a800b014e0ab43ed862b073220842b181a30a320c7491f80f91aaa02e2156c2ad1a92029c466839912350ab6053805b119a005400b82ad1dba04646fa8f6f1e264dcc5c288af060137d605388cd00b2005447582052092325c78085f51bea52149b94edd80b2015c76e42ad855a081492542ad824204a402b8f56814f09e4053809700ae0ab4a33829704ce361c7ab812120253dbe02c8f6f0242416c10190849edf016402b8f671ec3080c7b74d5580ae321c6aa811b1a6d246e13c8057002a002c48d4e69862e43048a6491b9cce03dc0758f610e4123ae02c8207040236d245fc31104b922ce2f492d8915f0c442fb94a4913b17b440a489b8a0e39a202dc057002a002c02d846b1139016e02b80150016227402d889b115e015c69880e71eb5016e44d805b11d622a4457c4d9007122a602b81c0913b03f42ef489b80b64af48b380e700ae070425791e88637121ca55405b80b2051418d805b0016005c2dd85c1118e078c461889d03a6188445745d99152418218dc31b291e45e42ec9166863709e405380a50b8e226c19d88b30b7622fc18d92be917f051402c891b118d22ce2e3932c916319cc34848ab89b600e244ec05920a5226e01c917909b621f68b09166866f3e2486c849b21b909e644d82790b7a22aa13cc27900b6016419b887d113a22be830904511531664835489d9136170c922487d8016005c805889a866f22c402b827900b20cdc18a82e910fa17e432f889b0b8622a40f793190ace501a19bc5f91162197c13c805900ae425443e82e9066e1b0c457856b007222cc44d88b108a622fc44e845d255922fe28c92089167226c45884af097612d445f889d08a614642ad433791620cdc4595095913609e40f785c30c42425486948b19136171c45850a381ce124a84fc2071b6909e613c830099db146467650938a42407a839cae7173227ca325c2870c95413e3e2883f1b411f7608487dc9ccb1a54732504d8a3a124a825c65901b2120476450479182325664a85da981308645a1415382a630224d9c99f0a5a26ca81dc5d72195054e0a98157029a38ea812c51908d11cae3958ea6a0434924016433d8d8a0cf280fc4611d35392e032806b1c9540664e3852d134d402e2e181e2a01314642494f53a29e1242211c6c70a7d107620f8423083a44ba7a3c48122f535de7268d770b2135be02081e29aa7115c3164c05980a1b2a16bc2d70ca530ae2f68c2a830b354c0be81851ea5354e93b8f4687370e6c6b7817f1aa537260388dc88827159c20950018a5a2d1a7fdd1e70d013fe699c82f29feb065c1a9892e9fdf48b40b74feb898612f45704fe983ae379273cc06900ca39e27f3d303041d10ee0ca843b23fe008c6104fd5a8a2287c2f58b589fa3074c1e5d3b1248d0e8e259919f07460f2a7e4c51326a9) (q (ReplayFast.packedGroup 6 0x2bcc15a8569154914ae4c4896713160fbc08481ef1ee9005e45685ed0b6214ac00b88ad02b628646c58acf0a2233f26c5c0a50cb2178c51f850327f128662958017115a02943498a19159e143c67ecfdd13dd286675b89828a5714ac2d8cdb102b515ee8b780a50d26186c02f452b8a1222b400b852b0af6198c7f58c0e8af7272c5f787f7148e1dc403c452b82b6029432c86931d6e178c281852b026e0a9c1868d8a8a574fe44b34017915a056c00b80a50a56075c15a8de50e624a545698133062a286456a452b8cb214642f189ee802f056c6d888ad1c06029432c815b0a32178c330857b1c0a005c23081370b6214ac7f48aec802f005c4c5846119f93816330896703ae11842d888c9148915ee3308959139611842d889f50ace15ec9b084af23c514ae2b482190a5536c61948db09c07029432c815b0a32178c4568e031c09149e57685271f5d381670289ef1c264d6a702ce051c8714247ec4e05a12e272a701c30f1fc60ca46e48872915b22b42f48ae680bf196402f48ad82b622b456d8e0313e62b9c10c850f20e60c540998ae524fe0fbc5684e03814a1964349830d054e3adc2f18ad1130e140c09b8d8b8fee4a54183831506a922b645689870cc23a7c8b548ad814a19840ad86931d6e0c3c56889f31d3e1184573821907de3d242b58ae50c16241c8b7851f115a290c07380a69b070fbc2308137237a13fa4b9c43f1bc515ee33085670af51e562b3865f1c8513c67da82b682b713c428b84f10f2a2a340d180eb1d1a056a3cac4f10db703ac7ad46358f2a13fa295ce910c6913c64b984f11aca13c44b980a50a561b6c2878ae097df29042828a3e8db71a4c75b884313e214144f7452b89e225cc2878ada89e325cc278898d1292261a278c6db014a196434983990a5627e45b88af315ae0ad410c87371d2a1e942788bee8a57029432c86930732360c34a852a9b0727dc33091550ad21f94369846113dd26164e58e0303ae479a36dce9f0d2a1b6a4b9cf511b06261c4b98d8b1e622614702867905f613a480e4e059c0a179c4c54d83814a1a4c75b8f771f0a3e246c185ef1bea27e27c4cfb10bde27744fc8f8913e13ec65438ae915b63e260d58f409f0b3ddc7f58693014a3adc7c28caf15d13dde34980a51d6e3ddc13cc27913e617ac5734f779fd61d8c3f38f770cf245545468e0515c13d467c48fb1014a19647a88ff30bda3eda7f9c6590d260e642618a8d13f241fc3988fd38e7a3ad27dbc69307323e127c4cf891f6326344c38fa98cc2130c97e4f899ea217b47c44fa1898629227c4cf891492130c7bb4f899ea2029432c8693073219e47d086c90d8e14cc3098f889f430cbc1988f899f0a12bc7c484c311a53e26395887f1d053e167ec8c9d13f13d4605286590d260e6474f89f30be23d427bbcc9d14913d4664e8ae88257069425e812a9d1b04dc56b4e098f621dc47d44e03a2aa29226c7c7bb0919362e4c684d51309360e57484d515b5359e2908a3e9acb145c28789849ac301746b08fff02423d426b0c05d1b05047e6b08d650242047c6c78d8b07fa36426b2cd65023a37c470483fd1c0535968149271207135867468f771ac2359c1fe8d649eef04a47ab82071ea13a367db8fa107fa3ec2745ce8d1d0f3a2c20183fd1d0d3a2e874840f1d153a3674690fb080e43aa43dc32910f62e727b7d22d23fe3d4e29986c89e031474246849308ca0e4c02181789dfb0f5c0db83589df347fc0044ee78ff6158a456c53311593b7629885331d930cac45a4e9f89862ba273bc50915a51b6e57486db15a1399e1bd93c1289d384e2618ad69c0b1d8c7c3457b9c0a15ec39d837b21460ada053c66f014d37d625d93909be710e40b94dcd8566378a456c51d115a022c0b94b7183ae27e2456c51d09222dc40b98043115a47fa6e4c53306aa35de1558d769b83188c3654db1826617226bbc8251582516a6b1c4b513190fb660f8e830a660fb26aac13f1d0534fe33092d89947031c04644139fe6104a63fc5e90fc5002e005904a98d7002c7a94c4b80163722622c00b1d9130760058df29277002c49d4c018016384a5ffc00b18fd032e00580ca8a8b002c2a24bf5801653825f9c00b1895067e005819e86c3002c1b042dd80160b72152c00b05492e7600591089583002c5fa4073801601ca471c00b18d5233600594a8918f002c60e48c38016533a45ac00b291922be00594589157002c65148a98016311243fc00b18010546005815090fb002c5ce43ed80160fb2412c00b236102c600580b0804f002c01347bb8016453a3dbc8db23d90d1e0d183468e8740cc9d1808c8e57002c33c86c90662307238ec1a301d6499a2a3c7470a8e05ca318c1d30ace4d8494045b1a7f63a6a15ec22703ca0a1c36342798bde179c4fb40a981524a920f0c56b03c105168ac81d1052e02a639587ba814b02a40528ac1158a2b242308fc507de14240a2934e83c319b43db8bf30f8e5042052c0a903c202949a38ad4814b0e142f68513014a20542dd8aec83c32b4422f81e1120e147c8b68ae683c32b4422f851315ca2b9c2b581e11f8a4d3a0f0c3ef0bd239da054c0a915a22b0456b80f98bda144c3a887830b6102a628480a90bda03e45648acb07de1d943ce884f158e241c28f84f90c624b6207cc0f9120e147c1c285ed057a2bcca38880e828b) (ReplayFast.packedGroup 6 0x119c8154fa1907e0d4a7c8c4610a5a3a6a748c5171d21293e25d84b5149d304628b8c109333145c28989989823144c6084cb18a164732616c435086e0cf25eac529185929be331865f14dd2da62f48b428c3b0c342fa8b6902e1084e658821284ef0264196886707ae065430e86ca81d303a413b8bd51f813e26289850915f537263618dc8899f133c58a4f8594ce131c5294f778bd225c27bac5f30cae46aa7b5d3bb13c53d6e2878513149d3d6617e835092db145c4b64f538a2e144c4ce418f885e063a720ce4126da2aba4b6c50f12d93d4628789ae9e93144c28b89689e832da412e4f31973a408a786ca7700753ab62f885e913ed172e2e5855e9d3f03241304e918a122682746c157239938660e791509c2702ac9e84e058a2614244fe4e03862239726f2cd5f171a1b126e5c6791ff221ca6dbc2a5061a0d526d8c0411b95362e19786130edd35a628d91aa85df190432786470c9a195c17780d5021e02ac0cb8d689b07026c5d44d6f86921aaa6b4c57103f20baa6b3c5e915fd358e0d385509aab17c44ac4b6996d20982686c27f026915de2bb80d89a1719e41988f529a130c6496d47538bd20fbc3a945b9a16216e48e947578a521d5a680cce919b6097267ec00f251130c66b4827c985b4004591486190c20022608c50913212fbe1868eac96e319fc2744b6d8cb2194c34d848c83cf024c0f34aed826e3432573c44f08aa02c2566c32f016129062f485ed15cd28be7c8811d1bad286612e8d6f04c1277600780851fdd26164ed946b13210a7614e848c93074d043b144338866378a4a2c19b016124ee29691ea924321cc221916e91b7142c7ac48058a2a141c4d04217856a30b44a84215842a085a3eec327016111be22e80f111b611ba3cdc8c30ca51c9628b850913051c062878ade8dd3142456842fb863e3f3409b92e68153021c52480a9131a005c57b8ad7063e142c09b944a8153021c5748a49002e2bdc18f866901522b8457985e70a562b5a054c2fb002e0bf405442fb810e2a3400b8af714920bec990898c85f7021c00b8af715d2292418f83350bda2a3437482fb19a63adc5b887dc8dd3021c56585478a264d62043c79b1a16021a26ac3151071021e3cd8087002e2bac4c786630bda145c96c4323896a2b32054c30f0a3621545b69263128a066c0c98883001236a43fd40878e02005c0548547010e386426a86e915b5021e39289211486290462787e522ae1f9c32e8a3f17de14941919381234e17e404389ca8e4b147400b8aeb14962b8c57a86630bce15a434287e726f2116c9cf850515b1151e0548547100a24ec3748724927702a42a3880512431ba462787e522ae3c3456d4805802e2bac9f386e183a645422a3c0a90e02005c5258a43147a53945208c4f0a1a1f9c2a38315270220e44e54547802e1b8452540a98e02201468580a883a312bc17e81448153005c5758af501520c542a340a987ae20e414989fb03a202a22a3c30f0a3604247d78d010e7e039c2a348058e02005c5258a43148e197449083151f422012490c83922c6272a402c8050a5a28fa3cdc01714961ba4521475b8a5a3b2a380c701002e01e46858017151e130c3318d091e82045c8084701802e01e45258a430dc20cd403c87010cb20bec669839913091c062f68c3114791b86a2a8a408a57149492e41459fc624ec60f411f9ac6260203cc0791b6e28ba03cc3170632292a00bc017028a01e4052c2f5065245bc310835680f301e408f80a5002e05140f08d650a5633f43ad8d8b0c3704dc9d641e18cb2146426d917903c20d2423bc6e1238907868bc869316f204fc30d91bf1241056e28582191b05047e00b80a5028a1a4c1868079087a17d444886590bc60a9c338815b0e2205c475f822707a60044010842508ee48fc99d80c9023d056e0528017028a01e42fa8693061a22442dd852b0bda078421e90bd21ae4cec0ad812b147e149e0758137034a1c0203cc693014a3adc00b814503be27745768a19087a1a4c75b904f182201e49dd87370e621df439e915912a6149a03cca3f148e359c03c879b010130464e589ef13ee074c08483ef1ed5286600b81450d26029475b851d13ba2bb44f88acf14822b7c478866f14312bb64f98ad115b62b9c9dd8521215a02024eec693061e147432c84db1aa91d6e4a9898a8a57290c4c3812b15b5056e2958982828b30440a289531515051660880170b76056c4ee81451b1606ac0e882970eb602a4576414593e22b740a28ade93bb30440ad80a5002e14642dd8db119fa2a2454589dd03a619ac50c4db1802e16ec6c581d1052e02a42d88aec9b17254c4fb4c11950e056c4f98297039e4eec39b81b31d4e2b9a0f0cadd159e290456f850907de11840f0415b802e30440ad4cfd92a62b52608c5bb0b6222b64a98aec8b6317b47e8415b82b62a1a2bdc4bd09e1056e34980a51d6e261c568813701d6068c3804017802e056c4c685b113f22ba45b88af3043222b4746830a82b7005c2d889f915d2056c0528af316e230442bd8a48982308644568305062a04cc577851d0cda2b5c50cc2190ad217bc03c83ef0f8e4e3c7a448ad8ad217bc3a4874b0f5e06cc3d285811822101c2f045b1802e16c45708ae9014a1a4c75b8ad7131a17b484945b1802e056c6d88a49014a19bc32c85190bc62ba456b8b7108c2))) (q (ReplayFast.packedGroup 6 0x298a146d11722c907fe0ff8e230519410e4018562a02b4b7c2af4f578582488c3634ed38f8a1b226c3d22f0326065436445978b2e3b4c6c381191ead26666078681130b266428987e70fd226127ddc1190175383e8218e0f023a3eea7dcc36d246d391e28b8e469f4b17b47d24f858cbe198c7c24fad8bda1a5a6fccdf91f713e962f88a209e672bcc1f78ad69adb3e947d683bb1ad926d61d089b49e5b130487a4f2ba67634c26dfc219143d36266c48dbf20293b6e58e8b190bf62c82760c5ed1d8124f649e825c9db30dfc1be8b129d8317c44ff4e998be23a626fcc1a503462aaa6dfc3bb202d36ce9868b329b031b3432946079b0214843034d7f8be6164240ec37d16091b86370881c917b16342e4417f9b6622f20bec17d02fe111491083649a7718a42b14d21890e23a2074c0e91a4105666bf8de7060636fa0a7c0b71a420eec0ac80bb1a76053c7604d4ba49e3cb41dd8f32885710ac2108df8921f485c6a5472d8e5a243c7954d3b9db20eec76d4d399a72080469d439580460e522b6c56d05dd40ee22086c49cb314741c7442d885a16ca3ebc5f30ae216420a9cb9d1cb103a60a9820301d11b0636087d68f2f1e5c56b4feb89823faa81cc519231536e629a90389a8b35146dc4dad9b5e0ee46d64db3a07636cc1e3909aa0770f241e18dac8faf43d43eb8dd8a0731d6c883502b8e3e327c1aa500ba01648746d2820520b5402e842909f2091401e6d29079077e41d2800d28304060f148384fd38b1a29ea45ecfd31b69215e4678857104633ac45e4fd3a13a0f148524fcb86561512370cfcb040a1b827e5d0a92076433a571cae31b69370e86490c70776370a765d471163a12cc5794ae3a13a0eec850475b8eb63b2c2908ae2992b32549524b3d895e0f1c1e08b3d040e41ba7cec6e30c720edc36c4ec7966214b45ae4e299d8e38a47e58dd68d831b046eb83bd1ba51b061e086c09eef128c87c4e6793d632ec9a74db99b7243b2096c0610259395e3338fc29c53483c1db8dd09bdb02bc9494db99bb20eec87a47178e2e083a1d1c37d0745339e9428d928e4b1c9433085090a2e26a47e189a299a7143c2848517133d2dc628b850912b92bfe330936294e33d0c67382b694ab13442a891a322a50a3614686c6946728cc85f4a4f949e3272500c51315fd27de500928b13ed28de31984729467076c63549d586f615942c849d380e201b413149858bd226124e6c5f51cad2726881862b219925ee28792d88dcb2e8445486e50161192e32281e50c961b1a4b8c6a90d4e37b23abc50f133d1b866ea8ddd0bae36e22fec51727f10bfe3d1859e858b14a48e5404d898601343708a37058a17f44eb42c5809a1b8451b86870fe21d7c3f786f90fce1ccc17f82c512e10bfe02686e105fe16b452a42ff8cfe3f4c32c804d0dc219fc17f8a71129225ec72587568dc31b8402686630d021f9439e87e70e66400415b46e192d61b824bdc5f506220e6466792cd066a334a370c6630d021f9c399804d0dc24eec4f346e1809a198c34087e70e6619fc3708aaf1fa64aa454b43478e66491a162c1a3068e09660758b710575013602682c50bd209622fec6870fe21d7c3f6871b139109664bd82590d0e1fc43af87ed0e3617f44e4c29724b2073c1078123249917f680389cc84b317f434387e70e660ad434387e50fce073c2e185b513aa272c32f856b00c2248c1bd83a104b125eea0489c88bfb17f434387e70fda1fc43d987330e361d7c01a92a513a60a5c92c82bb0246083a2fec97b14650136162804d1c52327434387e90bf938a634387e713b63dda5b8c207025d01362f4867f058a013417f8e671fa63d6c64e404d858a01344bd85ad14a1013633f82ff058a17d434387e70622402c2f48409009a29924bdc5690bce074c7ce42c596e20b144b586630d021f943f387330b6a1cf47f8810912f52dc633f82c505fe2dc473385b50cc61a043f2873d1d6a38a2814d119111a18b2714c6630d021f9439e87e70e664eec71489e49ccf195c366839896e3399c5b8502381ea03cc5f94b71858a170c33f85b50be60bfc5b89067283e424480ed11903fa22343df4b71858a170c5b84fd3862225e628e89789ccf073447f49798b863c324bac20521890b16162896b8cc61a047e987e4858b198c34087e70e660b144bc86630d021f9c39982c512d625d415b496b92d6140c733496b8bce3272162c6630d021f9c3d98733058a404c7b542c58cc61a043f2873d203a25ac0848e4b19ba0b1280ec6810fce1ecc809c1d32549402e3668890a00f03bc8f449799fe225e257fd46b15fd11c61c184709e8f143c9fc4767822610e497c80990ecd25ae2d68a928bfb145ca35896a874b15ac2fe83a50b35392e3498eb69c43401c0d192d5154d0dc61b8848a810f19fc04344a78cce129a0e2c1b903890dae1b58f468d9f1a6c3674aeb802e2baa082c0671c95014602881049aa314247104cc58bf635423d3c5050f4d2cae1868b2a838b00440e24a698a1233123abca3714d229fc0d587569be74be46f9500792f206ac4d54e678d0e1f9c39987b30ad2399c460500181d63ad44be4fff8bea22427f9c50f27353fbe9f88c9c9fd3194c1b68481250d12fe47b8c9c864712fc1914fc18a2e14244d24f518a2e3d427dbc51b03e2035c0044fb58a2e26ea7d8d33b25f2) (q (ReplayFast.packedGroup 6 0xa8c0fc88190d520d2c174862b2672157a40cc37b1946047c1a98329028e256c7a98818910f466c9f988e906f6009c1a6834f1946047c21882a3028e00b40fc895b1922140c40c884d8c4245ba40cc8872106258a013c5b5004d172e28c85ca804f19fc0138475023e2064186896f0bee0c341328b2b00221f5c91f8f1528ed206608f8819109a0ca41ab485796e217f465a42ef9afe0bbc4b84819823e009c32b867f1032215c3498d8b10e6248427485370332402c390813503f212043eb496f86520d5242bc5f3103225bc33f90a910ad25be11182c10f7d25b675690c090af13a47918e6f12ad20662f9811f004e195c33f8519109a1a4c6c583290cf245bc6858223245e187c2b19097026a25b441e881921a2244c030885692db35fc248864f214520662b1883d1a424344074881892af2dc42fe92d8909b3c8c34087e70e664eec7918b710ec617f68b584d0844b17cc448821d0059009e013811f0cfe00ec19483d6804f17f4013404ba9464ce417440278be619fc013811f09d6232c112804b215239bc5e091e8804f19fc4b780269053146c7db8ef8804f17cc4b685910ae2009c1868b02804f25b42c88571044a03ec013800f011e255a025cd8b03f2402a013c96d023e16443278571004e362c19481f91ff1009e07d85910ade15c4854804b004e20a474c8cb5109925b633f896d12df0c3c0ab496d8be64fcc4b6830d1e1609724b6c83d11d24fcc11289578cfe139c4ab4887932e221c58d496381d226724adc65d189e1f9c3c0899892af39bc5e08f131a9a081c77944c78b863b8a143c32906a5047e33f811f050e013423ac30f12f10a1e143811f009a19fc4658475098e05c223ac4750b6a0a1c7ad93f71f0911d608f867f08ea0c444bc804d08ea17f64658b2a88eb047c0268475061e17f2300cebf044517f633f8978899719fc85644c7a15a3afc1134475850e4fc423a85e9099632ba23ac2870be64fc49fc93f10cc64fd450a85f10d06131c50587e708be1e04a2789d508d90a1e08f867f02ae0c3c02641578be6195c66790ac823f130c026811f0b6a055c46582a703f619fc143411f8b6a055c08f93eb0d021f9c399895b0a2e1a049fa92c6823f12d40ab85b5119607ec026867f023e0a9c143411f82ae047c7a485b508ea170c44380f106fa259a23ac4750fce1a0432f8d1b12dd11d6399878108ea4eec4ab415388a2054a268c5e912c5132e33f8862823f055c026811f0b86198c34087e70e664bfc3c088cb1c322cac4ac411f8cfe132c26885c3023d1346331930682af170c0ab428785fa414a0abc04d02ae19fc0694157850e055c2da860109a23ab42fe46018b6a055c1438a150bf9055e143940902ae27444e58957034a29520abd40902ae3d1c4eb41578cc61a043f38733281218041438a1502ae3fc46aa41578b6a446433186810fce1ccc15b8ca3089629542f48a2312c607bc0ab862b1ce9180614385b50c022fa42fec5fd1a1e197c331896d218d343e88d868297d31804a0489d70a1e180464e49d78b6a0a1c4af89d70a2e303a4ebc65f0cc6299a300c2870c0217c46fa46019d5a17c42f489d70d0e1fb43b5804d0be218042f487e50e7a16d4331891d01ce288c0f793e1062a0d544b8837b228918061438a148bfb17f42688d6527f2272a2fec95f0bfa2742143c519009a2fa418685f71cba1924323821d0072343c016893d242a0a141438ba9012618025f4c5b517d2013433f85f30cae146403182fd0d9a309c315855f0ac635dc3e284af27b24f0c2ef4d779aee49442998dc097d316d45f485190cfe0bf43668c9112e235fc33080e70c9a122c257901097d319fc17e804d0d9a17cc32b8063107a0e342c28be921a64362866d0671bb2081c86650d99f6219f40688d30a1a71464868845108ae2e741ab4be9809a19fc17e86cd0be6195c84b8be920a54346316925121292fa635b867d03fa2234195862d0aae1b2a20ccbe90831431e9fc8a6709a229123abc7e928d61f9c4ed87570ec526768ce899c80f301e41d08212a18b1aa413250c19aca32724add3bb12b542fe23c9496974b24f45d2809b044d3c2e7858d839b06089a856c5c300752b7e4c58a8b1e7e2b7a854c08d29aa1d0a4ccc9990be24fd493d85e91415429e5158c9c938333a482943cd93820e841e6505d897a4eda5f1cbe320b933c61f78cf08e271c4c64e4e938c3e29ea427d3f51d263ab2389c84f0e25425631090949ff319e47fc9300a13f427c32950a38faa0bca4b9c60b120e1a4c94d85bd12e5427e0e587ba959b0cc4566509d8d4e18b422985c8a13740cc2b150978c9a164423c932a9b8f10dc21a86ca9b5f30346e38daea12b187c0668ac092b3256c9458958a1272cc41f78b589c133824952508595760fbc551507fa2320f5a81bc219173240dc60d46e58bea1b927c2cf85193941e630590788ed317a43b450798b7a52ea83ac69319c60af230bc32b0c2d3e167c292d89a27198c68950738a2e14244d3507188ba11844c844b1940612c450b506f907e20e244ec38511392b9e195832d15ce4e0a82dc66f0cd629e2584c4b51611412e5a784b1163941261d08af6a08f26e42888b4491cb239459450458a2e26fa711cb1907422b2a00cced9003136fe6df8b5899d719e417693390d9121d64a6884910ea33ac4864a638f8a) (ReplayFast.packedGroup 6 0x4cc2dc44bf897e0b843898725865220e2389c67f01a612fa2fed341081112fe0ab84be8b970bf41ab45b98d9614c42998825213a3d622b2ca6f25b112fe0138661097d148e2b584cf88c229a225fcd0f11d62582170c027097e0b842918b47270e133a291cda30811133e6d18c70881b32e41e6c7e70fca0dec49142e182ae12fc17080270cfe0f340138da313763ed4206931d1629132e5d18cc9040e31e225fc2e102e2084492987e70e8e129e26a830488632ebc1b143cd861a17d415383cd24c620e417e8325064e1b942e4860d08a218b2206c30d0bea0a9c0b8889108174c7c29143f985fa21521e6c51b1fc617d422988390abe3bfc0a8938285c3055c01382e1079a0fe428e830f1442073c7d28b5b2776086439b8e95036604c4a20823a87f32c542898b15099e4dba1e6c02705c23ed44dd8fa521690bbe81985cb01190b860138e3524a61fa49a0946b140d0a6647882b484b3144c3b142258c4e017a0acc0112055055e2f68408823f0c3c7ac40e386fe2072014ce0703ae2f02013c5b50b86055c34980e30052009c33f811f06223adc70188cb09d60c04783816d2985047e2f980e3005219fc0ac8979023e16444b8829501ce23dc74c91cc823f047c0ab81591b16088c261867f004e0c041c6838702ae038c014811f0cf21a4c32b8225118613a446685850042072c7f48ceb05c234c2112ce99097d0566071867f10c61a1c12c867f10c617a47f7415782b200a2071c5c30052038c08f867f004e08940ab82ef1b16146c3498e0306020a6400e8d2f058b07e48294299870e0e3433c8d8b0d26342c32b8299118611e41fc4225823e038c68586790052009c32b867f1b1644ac2738299001a007c04a8f050112089214cc51b02fe231a12cc7e70f0227dc2f887e90fce28043b1421da6721572071c4cb0053130c10e82c5023e009c01482990be6195c33f8d0b0f1a0bbc1c683130602038c00d80f7021e177a071c387071a19e48958d0b0a32362c2f980b11152230c20584571aa6119c23c855b01c633aa10ec4c30d0e1fc43af87ef0f5a1be43f38733023e0a6433c80270b86096414c80290bca047c01386570cfe1e3417783010cf2361c1c3838d0bca08742f483cd08f2121c205806d00ee2102205c6790d26195c46183f98b0a194a1e6d0fd081610047478f1522050d6e01f8ba4858b1a1c3ab8f51193909662f48ebb058a2d2432f8258858b154454585b91315096675d89af1552096494f42998986170c0138f230d021fbc3d682c506b64e241e692d90bd2103455e89c505322d421e6cf230d024e243f6876b11662d8457a914516a10d6e16280290b8617cc013811f0cfe0d6c2c882ef0c8e22421adc35b06f63c8c34087ed0ed620ac1e6898e86b73c8c2f4916b13890b1679186810fe21d7c3f787ad0fca1e2c2e1802707f20d6c2f48adf058a17f41d084a708610fe62b28647005217cc013811f0cfe0fe444882ef86020bba2b2c5f307f21642162c5e9058a2aa2218c9a5164e253c85843f99e461a043f687a30b8610c41fc8bdc8863170c2f980270cfe0874180920506f61a043f2878b0fda1dac2f484310bfa15948b5898a8bfb1fc43af87e70e8e1ccc53889bc8acb44fc1d0840121e110c655a8a8b295e2a821fcc7251f810896180822486b7334c65a4029982200a469f85e90b8651c2014cd3f08621a1c3f6876b023e0fe41ad88cb1b1607e411386790bee08746c385e90aca101401445658bd22c5c01484010b8644fc56444318a2612d41fc85f70d0e1f9c3f287810cc211748ce837b0b221594369435b89860fe479185f7004e30441ad85fd1ace10c409b8f8a8bfb304434087e70f0246741bd85910aca1a043f2933120e21b4a218cc0f08623cd458f44d188ba1b4a218c5e912fa4cc454b43f98cfe131c6088c9d0d2a4dbc9fa435b8d0e261464e434b815e47ea175c3a1054730346d78d9e852b19348118294844b19343238f38804f170c013417f90fe158a013c4c3004d00ae976855c804f047c015884d004d00ae01581598cfe00ea05cccfd105102d628d830f10c100ae2da8027054e009c08f884d004e17cc32b8159016a140c3668c27004e047c0158159052619fc0bf84e9240a02e20acc5f30cae0d341a78431005a1aac28180b5816a197485340b58bfa303a015c0b50a32009c2f98ca30cae00ac613864706b60ecc00085908057047c01380b50a3205647f68f23194605fc6908225005648bc31581950abd08967918c4f2236215a015c07712ae00ac4c74159869a0d3c11240b9a1ea37644b683bf139102d601382a7004e328c08f834b02b2213433f82a309d603ec2f985910b4646a405a80b91e460fe2151c11f004e0d2c0ac884d01f6328c32b867f0be6232c151859103f218ac32382eb2352309c05a8503043a13421fcc6810fce1e044c98ed112b105fe1a986a70b22168c17541598cfe0d2c08f8d7f0c82009c1a686470cae1934686864f05e602d41fc84eb1a0a18ac0ac896d200205fa1fcc67f0696047c6bf8641004e0d3432386570c9a343432782f3016a15bc07d834f194632441fc86210c56140c3b784d189ce158405c884f13d632d453d898e86970d2c47480270cfe13ac08f8ca3109a134405c80b50e4117f62f885fc89a3264c38984d1225228aa1a5c88723364fcc4748027023e)))) (q (q (ReplayFast.packedGroup 6 0x40bc6c683c9206105460a8806d14d90ea66d881dc8127074c043c1cf143d01ce0128693010e13dc039802d01260cd490a8727075222bc901869d0d361704786861c80e7004c0118025232a01cc5dd8f9c89ef1a6464f871f088b4ddc0164087810e1a4c011802507e602a42dd81fb0ba222b45218a47149629142f385fb0cca1bbc310936b09e647fc10084451192325427b8a3e915b00940fd85d103de22b457243f38d3a1a6c2e08ad71e1a263409b88d6810f1a7434d867f010e3c3446b867f010e1a7434d8f0d0d262e9409b8967131e0fcc2da8988974b021c3498a3f15b20fcc2da8ad296e316d4a6a46e79ffa479201bc037056d14369dd82970dcd13c628680ef099213c2143c2f5050d07b60f694ec8bbb17ac2ee4b61839a054a5a8c31f1d610c8614b83209657159c15a87370efa17b42be4321839e3a9c19093ba963f16dc00b4449a00e11241e483bd1b3d2c5e2f4934894e3348c69482011a4928563af873b0e9e29c2507ca8d15ae2bdc4c6813725d527fe57b83191519252607b85de919b0bdc33a83008fbf044c0e0462f95de2bdc2fd8af28bfb074c0e789e2885b19c43e28a151b4110260e789fe83eb2c5c33d81f487db012402187d883eb07d41bd89490bda18ba0fac3ed062217d40fa851d0cb2447c24843ed83a615e49a0887683eb15e40fa83110bf907d60fa84810cb22c5c33f857907da0c0436680f5090e14742de813f07260d9c3608a4108110fb607980f50cb210b4307860d07d907d658b851d0af219fc3ef848b0c9207d40a98eb703bd07d628e848b08ca192407a86590602163c0fa8a0f11991f7e25780e723d110b607a81531a32077c45781e3183a4e0c0fa842c87db054c68c81df07da22bc5f787df01061f7258bc3f900992c266ea8ddb09ea35d2581cb3703de2982573c5090ea5104e209924694ab0c3417c8f9f0622295437981ad076248141d7809d015a2984009922f026e48fc7438fe494ab29e452483a1061a0be418886a70b922b9c58490611606422c52a8f1520512c2653c83a1061a0be457390610ae207ec8458b038406374a573c24f217a2b7e864908b040a374a531cf150ae1297e6e69188847f08fc0ef4a15832e298a46ac5c1002d06f6a0781bc8e432f546d9435f942a0d7c39082011b5e126c6ac47219b3e126c6ab435f981a081c1028f648243049c52f81211d41094e3908c8711aa0d7c12948d5990e235469b437386e6379250aca1509363d9c7b08d5a84cf099c8054abda676317c007802312592aa659e8a150772371254bc1a31a692a3e311836086eb0dd49824a8ba31e533253fc9eb035a158252ac2852232096a1cac00f07290cce04d809906665122518c09b175528ae53d868b1b31288e14091c4942b36bc82a4a019d7a22348e249f79dbe364408c8f5e93af257c1d749d593d632ec362458f8c86163a0dac053036909c60d683b1197639f20dac1b504e238ba4e8c4dd23bd272680794cb238915c62fb857103b2164249fc64d127e1eea4e2cd731eb91db63b68764935f2bbc2598b188f3719e434986570b0a1e6a4d2c529101926762908a68933324bc29d853e838b17cc2d181c503f1264e33a91a0931715ac53449858ad6306a406c66726f620347e14287861e0a1a14ac585052925f60fc940f04f91e6e1c68479070e1e6a4bdc9c301e22c724b7ca0301e225924b6c5ef17c1258e00b8a8e8fd70c3414342ed8fd6482c66d82ed0156043a4b0c6750caa30c4174495f9ae63b324aec021055e33aa4adc0eb12c9243e6a5890e8d773c9c35d42bf92420afa4acd2210faa05ca4abc4db23bd253e2878b4a8b1f1934328858e913b144c44e47b986fe1ee4437492d8726123a3fcc37f0ff11d1622e866b0e8920661c2881891ef41245b148eba1762d92474c0ab015a1862463c0711f0122ce25d8b08910f46245c8843f11050fb64578c4485c30b84681429f910e0a7c1f648af804a4012443cfe3183e3b741eb439d856e0e741834861a65e2f1c0b940b9816a02e48ff43f98cfe218415383f9079921862bc885783be054a206c40d0d0503b60768a7e909f0bf469e484d909a1414285895e909b2814288895c9083198c415d3bf0db520a60228a3101ed1b6e1e680271d2234fc01383cd0bd21b6c4db435b86b61f6240ec52d099d11ce1c28472879b17b440e8fa90cc23f043418cb90ad20f3240ecc111f5118be96c862f1cc120661bf8ac68f6f123414e892d09151e466a9862d08a221ea325c0ef0f6d071e0e3864a874b19ac1d2478d8d26017a3c0c0951b6d18d61888f0084f7142c31a418f84f6063a30ec2a70c391d5e1948dca88df145423743ed9fc60fb22dcc6670f2115960a58d70897f1994662438186fe0e02170c3bb19f5054e17084bf02a6088e8b783290c420f5a0a9c02705c212fc33f81530bea0a9c7318eff023e0cb41958ac10a8a2b9c33b85c882a7009c2fe82e10aca009c0a9861304464d04305861114de4a443ab4565804e17f401382e102a616e491193410cc2159448383f70eaf25ec4788a1116462d0c6048f8e8b734d0409986c70cb610242b2d3410aca143c26188f11ff5054e17084bf1fc6054c19489211a1630020a9c02705c212fc33f85b91fc60c3c6e481528b733f8c2dc832d061e054c298871385fa22ba0a9cfe3061e220c22b81528b73) (q (ReplayFast.packedGroup 6 0x2c1e2b585dc960b0c04745480d8526147c4a7899d101a0fec59f4a6995762a8c55f856b0bf629a24a7c94f15ed25362da85f91582009c04b894d0a4624322b7c56f0b21202e405906895df433c83582071bb92ade2b08b7f0abd01664fc898d00fe2b2c2f98ab700b12bb628c855e958724541514ab7801e008c3bd8f0492eb25d46e745d98406176253cc1d3039e2882536c9c312a626e2525c2e304f9291e55f8b53034e271a51bc83f1da5289e21a86d4944b05d46d48c24937f069c7518687062a3e343f749af83de05aa4cecb651d522aea4a7cea9151924561d0898c91af0e840d18a8c918b3bd478182031a9d22ce0918e0c87e732441f983a10db1223e459904a90cf377410290ce90b724546ee485190a2219c582485190b62b0c42885bb160e0dfc20948678b82214242dc5c710a32c2c9f893ef1a7d160692987e70e661602391ceb51a223cba070c7d5021e0384247471987aa481237bc1fd0cee1c8a159cd5f05664492359cee91e1e081c6a0466988b218ce28c838e8c371c643a845cf90ce2de2110c5c90c56186a0b5c16b2005036e07d80f701b6122a0ddc0d50635065e72981de825f1bdc097416b9b5604a484881231df6389406a86690b9e05ac07d8487211203dc6b9803f1ce2101c207908d260a423a0b5c0ad01aa0c6c844816b256a508c7388407184242320b5c197210e02b40558fd7090a05ac7388175080e0c443198c35211905ae0cb9087015605ac31982210376414c1218ff48cd348847124633860641f2110c22104860924829461b8b1a414a1f0c3e1177d181604c8dab2006173e71281230faa3bea1eec21907b916065b082b4884722ac625842283cf00b40f392fb0d9914ae0be83b2845f013455d831714f9074660a91fe812f14ac30d81d10a82025c55b852b045e29e418b894f149611b20e8c097156e08bc53c81d1137d08be295822f137e1604288861a8b032d7c2f4822f216a26fa236c6970e9e1f4c0e69173060a0a4c10888ac845f08bc5b186790a5608bc5b18097156e11b47258b4b09e22c62295ca25012e2adc1908b5e845f025c55b85cf0a560ad4a4f873b236616041178b4a8a571ab4295860528c242b45aa4605812e2adc18c8605060a1d3c2c0861b88da2d2a302c1cd0b9e0a4c108822b144a22b429545cf812e2adc18c83430ebe18cc52586968b03025c55b881129d908be117946b166d14ae04b8ab70632173a117c22f144a11b6295846d012e2adc4a08317063229e45b186130c22342c59b8b5f116a118457689be8a5711b418a8097156e0c5c18c8a790ede2d8a236c5f50a56186c58c846d018e18b422986050b0226fc28d8e030b9111b604b852b23fa186c334851b0732380c5aa87db163203bc15b8731252a0c1410888ad039a3e9c2f6846c8cd3186c58c89bf0a2a4d5230dc52b012e196433491fd0c3519a62fa86590a56031c31686050c370e6430d4605a47649b45af86b3166d14ae295861a8b0303c428a846b25fe1ce43c389af0c0914ae28d83110a5617d404b86210b0246bc9bb94c88b030c04668452b8bea031c316844708a62bbc2958b550bda0dfc2c18581039a0c44132807510b618ce2848b368a5714ac2fa80c70c5a114c01d861b812e2adc2e7c71d137d14ae34986cb0a6617d4063862d08a614ac2e44581812e2adc4df90450fc63a3442d452b8bea031c3168657073226fc5af8b37177648bc67840c7812e031c55b8b6306320a4c4a887590e661d1c2958f9f137e146c1ce452b812e031c55b8b63052625443ac8b370e8e04dc7a14289944e1aaa063c7db0542025c55b89410d260e644df80c71152342c53c81d1966e04dc0758faa818f02b42988c04812f2cdc4ce8a7903a2031c536828916c626fc2fb8657026e0bec04b8b4b1632235c81c428983a2031c53689bf0bee0c341448b1910422d2c59b81370a561d343ce90588a5713541834289966e025e0e889bf25fe1ce43818731252a03c45238137012d07460638a6d0bee195c18681d116c61e346678b19169630bc59b41d1818e29b418681d112f22c620e8cb37133a29e418f866908be07445a5852b1f9a149440488510e8e0a242e78b5e83a326740e88f928a5719a418f852a88e70ae446287390b021e1c51b40c7966e031c4df850b0c362892236c5130e6e1ce43be87870b0218cc239888f08d9031e5d28a2516be29143a480c6974b28944a785f127d129168d993ba933b26747e48b18933b26745258a45129e4732522c99d148a29b65aa895316bd2916522851d0cb22d7c5368a250bee46348564a6d948a0adc8e780c6949717a45af499d81ce03bc58c899d166e291428e830f02e604c42308a4b0a1213ea4cec0ef1632291428e830f0f321e7c8d9874f073a0c549dd899c9497147c2968a4a948b41144df80eb056e1cc439c92950e06025c09b8b36812f025c5224a4b90e62d8a523c50b166d29160af807f133b20e451240c784321c1c1828131062a031a4c7c51b061e1c446d88bee818f0f5c28d830f02ea031c6d482a7251126068858f771f2d23be7ba85c891bf03bc73288de909303bc075898086bf0d7c80540ff801a006c42488ef01fe03c4396494589824782464c0ad0732116245fc435128922b62fa88be8ddf11844ce461d80222f4a27bc4f70c3a36441de8d928c3b0efc1e0903e89ef) (ReplayFast.packedGroup 6 0x6b42e0858d004e025c1f989090d3a18ac076855d090e11e41c385850c3e195c674825b02761acc0a4864515de056c85f8ebd0d95056e2e0858d0f360b8c85690491016073c4ad41498ca6230c35b413b85fa070c16b4139859a4cea063c5131f31030e4e183ef134d02562e1803b1ede05ba03fd01914c501f63178b0a8097147c2f980c300fa17042e185b513d6012c0cd853311d220e403f85570c5a0a4c3c280c70302253a03fc5c1009614cc85683f7033600b403e88390b6a23a40cc80ab0b8627ac061851f0be6195c03f862d0aaa45d404a8027009a3bbc2c68cdb1c1e48342458322812b41cc04b8f9f02b60cdc04a88f707421e5a04ad0350682445203fc5c1009614cc856807d033620e42da88e90b8627ac061851f0c561e14063856302b614649ed813b074240d454b91368097012c5e7807d272e4e0c2da85f301fe1e142e080c70b862032025c5b50b86170403e8095018617cc32b8531115201fc3168ac10d7e1b0c3c0813906022574a65804a8277025c579898b15ad04e6361851f009a0be444680970c0a056c5818139128620842a993db21c2262c7654139812e07bc52a407f812a01f42e086930b6a170c2f986570aae155458c91751ca6013452a82f9051226bc04b407d8b8201fc3c280950186147c0a485b50a66025c0ad819d158202cc03e8a0d06422cea03ec5b5012e11849e585091316252c4a38a29039e0a5c0e2914709f60fa41f593bb0e6e06cc11c823d00fa04e409d8214838b29143cc419d8a3e030c3c2807f0b6a025c0ad819d0ad6133c1908a0c833b16d42e189eb01861e1403f809715e606061d0830121f1056e55d8523154505263c293cb00fe030c28f85f31332170c01d90730b6a27ac04b866b01fe0664474862d0aae0cdc0a48a6908c22a8a0a4c297281a28b207fcbcf272e18b203fc5c10f0a16d404b80c301fe17cc85690a90292246403f856b02b6177440e8a0c829303fc5e785b511d103fe04a853301fe425404a8149052217cc2e087910b9503fe04a82910cae17cc3498d690b8617042da80ff12864d2c84d883d0fea25c427341498b82195c2f985b5052203fc4a185c30d2635a42998b1922de158c56084e70f3603349a587f512e103fe2f986a90aaa0d5470a862c80ff2cec4e18a2900fe04dc72840958146027c29f809501fe45bc40940ff8b8617042da800d003a03fc69781dd01d903fe2e085c30b6a147c07f80ed1fee07340ce40ff8b8616d428f81810cae028c04f853f0d260e642e1801f0b6a0524036800d00e20fdc2f986ab112245d449e855307223f4c07f882318b222da04ac0a3013e14fc2e0801d0b6a0254006851f129a07340ee86210b8606747fb40c38b82030c051809f0a7e07142da806d00e217e42e1851f0be6093c12081cd0302098a127c8a11a5d090606180a3013e14fc0e285b50d26007c2e19189001a01c428f85f30cae0e6441781810d5645d449e85531fa652e44674181849e009c0c041c58186028c04f853f0b6a1a4c006801d0bf2170c28f85f30cae18b42e08555027e03b40e681dd033b52540c0c01f01464624036806f128224344698f9f08c20e8472488da81db028400e81f9003e028c8c4802712820bac46940c3969603b43c285c10be62a042da80970b860fdc4f5819d0d5a14c429988a90482158c061859902d6168c814827f0f360712061c5f921e6405c878841d018601ac68290b304ea175c2148947167628a43aa81cf03021bd409c9296848316d42e189eb012e146c28c8ca3166e05ac2cc90f321e2100c744419d8b6a170c4f58b4b01da1e1443e819d0b82025c1fb851f0c5e0e844cc82410a32154c76d84b321e909061498c91048242cc87885d713392d2e0ce8bc2966f09fc0e24a818c5603b20cec5c101da1e1414885f30b6a025c32b887d1ad20a9c0ce487d8bf2170c1fb85f30d2600b443e819b0b823de42da809700764e0c0ce4785804e1b560e694948833066412942918a6214cc41240ed8bf20fdc2f9862d1aa616d4228855501da2a045c28419004e1e1414885f30b86009c2c6862d0aaa0fdc2288a81170a16d42e088ef0aae1b541ab8b370156066466d82fd241a122c7168252966f17cca32862c95031a4c36a802c883317e42f985c10c5a03b42e185b50aaa23bc5c2907327963a1420c42918a662c6443d829110fd10662f985c30bf218b42da80ed0aaa2e146a985c111de023448c8097088e091c299887f08320cac363837b18911066839851f0832298e4e18a81134d10669e58a63141a10649dd4a63a796147c3e981cf150228a2123c15b0bf62cec4e18a29026e01fc0e78e3a833b4f2c0ce815b96ca2cfc4e3815b145906762fd8b3b1f22270a076c5f90be618b42ab84510b6a17046a985c307ee067417c804d012e091c3568533035a0a240b585992192405c87890850682437c45590b30bae07bc07642898b6a07ec01081150381091e2fc85f30b8216d40ce804d05f218b422885c30c5e14fc2ab80ab03fa06b41108d44833b17e42f985c10c5a15542ab84510b6a170c32b8b190076067429f80ab03360664144824728c6336c0fc8a6304b5091e0d6931f048e0d7a0cec5f90be618b458c8451033a17e42f98d530b82170c3168b19007615542288657117e0c4c1444b198a66362c43f437786ee4602585caf313f2))) (q (ReplayFast.packedGroup 6 0xa1611c8aeb148609d65a885bb15c9093e4c3824115d6091c521831f039a05c410883050e9246cc7f84247839a0bd42dd81cf13e60a9c4e0817084732bac5749329039a1b6c5758ae92652073411c8153150d09060e789f284732bac574865d0d061fc43af87e70e8e4ca40e68319236e2544373821f84220a4c45689f2842b15ac3a241e7a92629aa0eec56b1235076e85e86f102e10766241838e838b0bd43f541c38bd23d320cece6b010106067f382b482b7073c7f393ba829f073436d414983a60a5c70d871682870dfc7e3413b862a213a081c85127e2192a080c70f079a381a076c1d31661028604f82bf1025025621f903a81130e2428c8c8109b2011406d407d850a484412e4059907e0d52025ca150d2d00e62e090ac800302240008f25004d000600085b50b82170c025809728ba016435690ad0072270c4c6899b134e030c1be8b170f8e1f2c3c18777012900e62e185c10b6a000401c8059012e01f41d08af280fb17a4a2e80970ea64c7458040598b8216d404b803900fa08441d080588113170400084c680b3170400085c3009617cc56b8acb15ee1a4c044898d01e23c6c25785610aba115c30f862b0d521b147a0864120660162044c5c10b862bcc2da80a080fb00042e0945d0b6a025c01c85c300fa1a4c0448ad715e62b2c799856b0bd217843e387cb0f061e745f584971f4603c44c680a18a3623bc7018a8d064227e204ac5e9285249ec22384af0ac102262e085b5012e0e8401c407d96ca2c8459f8af70ad617a41be83ef0bc21f1c3e587830eee49ec1de84108073012c01c807d0c56170c2e08ab680ff4c5c17e407d80fa170c2da85f3035a18b203ec5c305e101062da85d51196532a01cc0010b82170c02580390ac215745dd851b00fa009c2c6880700fe01047719123080e3a5a03fcdf71bd6101c695407d80fa3b8c6fd407d808201847994041a05a04a489640398b86170427380018b6a17042e1804b0be6195c28c855f0aba06b430f862b095e000436c889100722b7c17e804100fe32ac03e845b0c86040c9108301202a23bc81c82ef016e022404b898d1386269c89c89c681133c8c34087e50f1612aa03fc58d054501f603f8caa808300e42da804b0a32157c2e181ad000218ac2e082fd03020a8a01cc5b5009614642af85c3035a000436c855d0c56187c5dd85c10cae33a404490ad007211ec2438803012a01040c0813505aa009c12d80ab012e04041238dff206a2c2c08e8d6c80833a24878840721cd00e62e0804b0b6a146404490ad0be6157c2e181ad00021b64448855d0c5600e402080270b1a42f40ad8caa8083146483681ad0db2195c02080ed12e216141c684790bbe052417380948073170402585b50a32022485685f30abe170c0d680010db222442ae8657007201044b8858508f204ea020c09703d214642c68cdb0372201c65580a1015628cc0a193cb016e270c4e380c3097d00e602585190aba16d404484af004e3c8c79d86808003012c28c855d095e157c315861f177616d42e181ad0b8217cc00080392042224404490ad008225c465581cd19b606e44038467014202ac51991ff00f901062e0804b0a3215742e1814f05fa16d401c8089215a157c5dd861f0c564084674865708f606044018135004e096c0558097020201020a7c04b0b6a146401c808900021574257814f1e46009c0e690bd0d021f9c399922702b7190c328846705d9053e2e0804b0b6a146401c8089215a17cc2af8bbb0c3e18ac8108891000215742e181ad012e24540a785df12e248844038076829f24542f9865708f602542b68591039a482c1ab8a0f11ae362204ac67d0d6d02262af861f202a1b2c33c8ebc8073000402585190aba157c315861f177616d42e085f300720bf48298089012e025423d814f10421b2c10f816b0dc207bc53e414f8b6a17042c382fd0cae42b433e86fd1b0102562e082fd1956317c2ef40898112170402585190abe18ac01c82fd20a6013442a926306ae1dec41f89488113170402585190abe18ac01c82fd20a6003c99d80450bbd00e6000804b0a32157c31585b50b8606b42e085f3011200340078039004e164404b864d0c820a545618d7d0922405440188d70e22051c020c24707422c2a01cc089001e000402585190aba12bc2af85b50b8606b42e085f3039a161c0ed8045008200e43219015012a053a044c001009614642af8bbb08ae11442e085f30cae056c0ce801d003601b404f80a103ce022444881c31956163c03fc07f2419070e0ee839901ed06760ad8587039a000402585190aba12bc2af862b0c3e2eec2da85c3035a17042f98657033a1b34471816b0b1e039c1bc88c30dae196c33c90ad01ee1dec81c92dd012e283c42d82051b8506760e68001009614642ae84af0b6a157c2e181ad0b8206046558c6b0c86119c0ec90150ff642b40a7c14700fb01f47918ffa80fb025c48a814f00f9060602585190abe2eec2e085f30cae0c0443990ad26e6200c3bd81e72071056e000804b0a32157c31585b50b82170c2f980ed0fae16445f98c6b0c8e193c320905301aa2244179807f86920c02000c04b0a3215742af862b088e16d42e181ad0b820dec2c6838d090e009c076809707e624240ad82211afa0bf43cd90ad00fe235c00080bb024629c20adc38d009614642af85b50b86) (q (ReplayFast.packedGroup 6 0xe4c0df868b07aa0d94005825702f10166024858d115e171c1c940358b82477c01a85c70f9e2af4129403580b2477c01a848f18be094a01ac5c123be4be46b0809504ce05141538034812b18740a291df205615b418685b70069016604a8145011a05648ef865500b20acc2dd81f7071624e40928499024e039c2448bcd0bca334c8e64127a3be016415981f7071624e40ac80950b760514129812588724be40748125024326cc2948120824b23e446284bd024e226409241f7a3be023417682530d1607da176cd730b824e52159d1190e3e16dc2df842480b302340ac805905661a2c2dd91df0932195435b836b04a501668ef8c5f25f2212c02c42b3811a1a2c8ef85c704ce07de62f92f901be2af42c28b6c83c323c40d28bb6812b056404691df0caa19c46d0934f146e0d34700835f0d2602542d282b282b305148ef865502b21a6c29a8e1303ee078450085ab0dee16fc58f847d151629ea0fbc14502b2023429a925f011a195434d86a923be1f141aa880104a507860468159028a463c29a917f0d52477c3e281e1106e153a0f0c145011a497c29a4159811a19540ac864910d205140ac8e130a6a11948ef82ed23de07dc0f0861d09250bb60ac846508ce192423984ab05d911ce1f591df0f8a0d7a1f5c5230fe507868ef87c503c20d7c50085b70b7e185c21281f685db077c9b9858d092507861ea87f282b3123424581450caa45fc29a86930b8e03620a2c1590a3215740ac85190ac605140ac81e1272d05160a2808d02b214642e391df1f62195405580ad03360fac12788390b76000417681df03fa0d7a0a2c1590a3219541878c1f1d06051407a849b001228940649289199e11ca24dc159183e06540a280f323fd05662eb851b23be023424d830f0b8e3a0c32a814518324ad46b482ed110e289406b8ca701fa05641af45d7811a477c2c792a10f8a126c2b086a90c560d522d1c0fb132e16749aa8ac68b3b01842608d4c8b1f03ec129456d87e618740fd449b8f8a15721b2c6eb06ca126c36c4035976e00d409588f08a9f0d541af80951739126637686eb09320d92291c5bf171913ee2dd81fa899f4fc4095935510a111ee99d906f001e1d9a239ca271071103e9118d0507ad0b9639b877d10dd02ee1728264812302ec0ef80911de2103c7754091976e00d40f7809086f3162c1bc4431875e48147ae41259b6a04946c24407834a3e52201c51303a617b41c2847287e73af483f435184ca10c412d42b98b820e3a0a2c30f23be146c0b9843904a5023623d86910c8622c48bc91df0b8e17040a2808d1c66123c2458f7b0f9e35cc3548535075e0d4482984030c561b043ad41458572074c2e085c708f60fcc3488643116245e420381451076498c07d81df1de5101e2038db8898f435c65344079a8a06b466142b98b82171c10f847b05720fcc34886431162101c0a2883b01f6131c0d68cc0880f17042e3821f057222c48bc91df080e29d453283a10a52130487a89eb220d101e20382b888f7170423d85c7043e22c490282b9098f0e8479644bf92da272a255c30d146911ee15c856706f60fcc6bc4429a26244f42cc90a4883b2b8c6d683c70782426215cc5c1011a0fcc458842903a60ae439b877d254a2d2421481d3097a419c86b83f31e3e011420e86910c863dfa214c08d0d2222c48bc8b4116ae14a4214917f220d10a65a084b90b8e087a20ec08d07e622c41bd92630b8e170420e81df08f6286c4fa81d3085111ee93185c103be22c41f9808d06f610742e381cf1b76087c214c4b920cd10765a08dbb142510462e3838e880705ac83482031bb502363488643011a14640a285c70b821eda046d263028a03ec2e081df0b8e0fcc8ef838f08061acc046862b0ac20fdc396440381321f7a1f9c40307e622c44cb81450b8e1704719838f01de2c3c40c90ec880717042e3869101ce190c8ef840287e7101c1f943519d7a44641a844079162477c0f7816b1d7a44641ab43f38b82171c07386910c86477c1f98403891e240c79543f38b82477c0778a510b8e28f44588a530f7221440a280eb12d1076e8ef85bb054e076c80543eb92be462218ec5ed16d1048629089a882370fcc09083eb02360c721f9c8311a72081c1028ee487d704848f942838506288a1f4c54f1bad08061008d9c87530e143a243838706237a1bcc5f503bd0d3e0fa8a66869312e42ce40db81b6124a1a0c2f50d990cde8b987d30d2e0a4c0e6874f0f6a0972191c9db0fcd0bbe26984cd10a10bb61a78d3a81b3011c6b980f7272a161406c42e79b1632a2142c1ab03d904e6056828481bf037c09c42e38a0e2faa16bc66120b50a56473869d0d36430c1d4825119ca064c5d642918cee25ca144c3110dc90a160578c2c84f303ac28893b284eb187c54586c4849f01cc54842478b82087a120c0eb216d08e60008a40843f1ba411c821f1486090454382f5048e0ad48d9926304f21d42120c24f0dd22bac18c90db13e62904236421f95d60c7c10f8a87050a1cc415a81cd04ea1cfc3a38305042205c4120427595d609d411c428595d60c7c7d9421f843e2bac48f852d15a1087e575824f1012204439987470ebe0ad48a68951039a39a410f424f95d6261c1278f37150d093e11c824f056a1ce43d687310e7a261c57582850512417456d4289a3be12bc4ab846f1589) (ReplayFast.packedGroup 6 0x4fc469f422d9086198434187e70e660ad40e686db009a17b40c686791b16342c5d0912b1169074604d809d116906365058d3f0ad23814330840c82ab055411d418b949a133c4c8416783162cfc0b385c715b1062e0ab8b3302ce170c56c416782ce2cfc0c581571665062e0b38b3f004e059c59f84c1039a16d459c865f25ba03ac01c89a882cf16ec2e08b3303a617045998b3905ca0ad20b2c165046208d4650416598c208b46324161a84a03ea0aec1d316b10466581852103cd031e000876880d716d404b4069860203ec6fc811880cf2b5c57986ef15c1001e0038c570a79019607d865901a1001e034806b018e001c41682791065001e063800700ca23d40b088a280cb001c063806700ca0594453852108c2069449540c780d205740638167105a141c41341678a16145446c40c7818e057428184db0aba147c063806900ce01ac61f8c670e9a039c3ce8ea508b61404075882c82bb031c034806700d6057428c84db0aba147c620879f09fa0d3c416415d8dfe01a4033806502ce05744168c3711b1059e034800700ce019440f8c37113d0576034806700ca059c0d1815c82cf209c07784b712090596033806b00ca11840d1827a82c31bfc605406980d2031e61f874d0f3a242c033806b08c2142427f4069800e031c034410581de2142034c16502c20414033806902ce0c2418c87470eb20d0c9308297035621920b3c06700d2420443c4165820a06344294161887a0414035806902ca062c0e8816702d205840c9895924463df4784811720190746082867100ce01ac03481d083170414338806700d601a40c581d19eae3f6a0c5d1c51b4204140b2806b00d2059c0b48161032a0b04784900d12b2045c7be41658ce201ac03280691eae39ea082c24500ca01ac0c58105244238e4082806500d62f241888a3502ca3eec696418b831609140e8806900ca23449108e371cfe46542518e7883a3062c9b3934f182a31340e8818b269e091403380651c9e394472286b512521484488418b848a019c0328069031606540cd81051c7e4d9c8e2853483170914a16917f0caa01ac0328bc9020a47fc64c87290042194c29b806500d601a473d80af088610fc2ba8773031607e4739424584ce091431f806700d601a415982dd0dbe093421e8fda85bb4fc4033806918550ace122863f00ce01ac2e0891711f6143c61f84150e9a1b7c3ce8bb511c1099e122863f1d6e019c0358267122223cc6218bb484cf091431f8eb727e2099c20b82b30fee17b42e088fa8567019c03582dc84cf019c0358069114e23d44288c77061109160b48244818f146c0638245991e18fc86182450e4e089c9af802c848b18fc910806b00d2300c6568c5b087632ca063c0c70a360634033806b187e1d343ce885f204e30e20c6c06700d24202063c4db048a019c034908110b1001e0c682670016136c19280c7061e001c1598858800f01ac03482ed0c7e001c1ff81d190d60742176c51b191d031e1338351001612bc033806501de2414063882d05da1e221a8c18d04ce002c26d8827069f03ac63343258016136c122832500022382192c06700d2075c74a42b38566144c20a94a4856701a431f92d1000d099e0c682670566252a176c705186d0ace6458c410f990a36284887084cf000449a418d84ce0634485850500ce01ac20a828d11da0acc0d288470f1a255416ecc430fa10ace133818d121601ac66f428d81de1324482418d831a01ac13ccc43229106360058067093e236426e88bb187e1d243a5874d23661dd438182b704f2039c416851d00d60194287844b031a10541bd805f0c921242133c92511ea019c035806904ce30fc74a874d039e1e744328c23038a24a2133c8f5051a0c3c133850b10650a3647a888902120a3447a86930c7e24a429a922125910a361468b790a121052146c46100ce01ac2818c4309fd099e0338065273220ca132ce550015091695491cf187d033e26183f9019e4e747948ef70fcd033e2f680cf048a130c4b54245848a0f343ca834e848b17b49f893f9149d0896192835683ef00347b141db864a1f720dfc32d054e17d47e540c380ee030c4c689b1089643ea0bcc28d13ed056699a8264828b0be474541278d4a24f43528d830fb1049635281e313a504663878ed48227134c44540f58bb2216a04ac1f919b61f5a048c2cf0d81023e5858096811b47e41ac403597ca2f9c355400b8b7617040058411001605148ef8035011a02548ef8145006a02342e381ad146207f4315835e811b044c2e386bc806b051400593f1011a477c32a85c71c661bac01a843925f2037c99d847b20de28ac010800f0b46023c42481fb012100d62e3800b006a025686b8ca704a500d6046868b028a002c71986eb23be19540ed803514f638ac1d740359c664fc410f81d31eda36940848119097d002e2dd800b006a02547bd904d01ea0c3c5fc82dd23be0fcc7c1864900be1194321851d1be6103c122824d06be0d546f28350812b00d48ef830f0a3a37cc04a85b70b121c641b2805e812b477c04a8035024a16fc1f94125a3be025421284fa812b16ec005803523be0c3c28e8df30e320d94112835e801700d428e800b012a16342454095801600d4324858b00bd002e01a81df00163dec3248eb68017023468c88af03be00d48ef830f0a3a37cc32a804903c6))))) (q (q (q (ReplayFast.packedGroup 6 0x89c7a042bf8b860a9c18680010bee116441c80c92471085606980390b1a3c54388411984d60daa069c1190b82034a105c6d50db5065e72580d0828b2c9410541198e4a0102086c1971526051408c8a950b86043454c81970f0a2a4a0cbc1d302322cac54a4145828a2a640008a9302321ac454a41458b8e2a0c03080011526046454a947d0742074c0cb9205075e22bc0a2419784ce374a0a2c37f1b3904662da8a930b76055c54c410d90a2170454987b91505030e33781090e7a1e2c7d794130951029e15b80a70e62147c39e8eb30d91025610a8a28811f15ac0cb40418b82051433c80d10d26195c04780410b0e1dec9019236808300046c580d110c616d4047810d018619e43498657057e0464194916f012a161400a804105e50466061808f0002362c06888630b6a04342f981190461025604a900a857f17cc118809d104a0462086c01d00363b5c0fc87571a5e402a047c0010cf2193c06185f3057e08c404e808f0c420432047c5c30cf200042da89d505ae163432b8651039a034443186931b1609f416582c90ede525404742d78be6030c00080d110c6194432786930cae16d433c8d8b04fa0afc11881190556402a15fc0d1001a007c76b8f048463362c33c80b10a8a248429d40c38cf200042da80d110c6362c349865706621dbc9808621033225f4906900b0186094a0a2c00101a21392047c5f91d26023a08cc09b01a2170c00085c10b6a232c0fc8863298103de1c3856e81a3170c08c85c101a2018c2f980010b6a09c40a282750c5a17e407b84e91d2503de356813b0a1203da0a2c063266e17cc2da82710b8204640688001071a22f40138097028a08c43fd8187057e18b49d5918f111a17e407b80910d9108c62da85f304e222f499b8001004e4f2c04b837b057e07a467482d704624f2c50b850f0eda4512118ce6f12261f241e082971d0242ac118905485af2a344fc8ae1052e537c287861a857f009c1758a8d13f20a5c0e78f3320ad05162e0800109d1046606880630002188429d892f021b14dc36240f79d5a34fc033809681a3018c99b85f30cee170c13886790ce20be402686430002034433b8671012e19e42fc86bf111a019c0b583a1023243da068c5f30b8609c417c804d012e0004050858d217a1dec8af816b269604640a286bd151604544c0859921ed028604b80a120c643c48808dd50b32081c0b591192195028604b8f33074241846e98203040e05ac88c90c880cf2bcc2b5806680c7018c1c4838d0be61e3400086930cae16d42e08585117a009c06880a10c86194423c83d50c0221d484f81fd10e6106415f40a18b82018c2c280d1070e0e3400086930cae03dc3548483021a19e432980a11185043617e8fa11a6103de03180010b820e245d880d180c60e242da85c1117a17cc3c680010d26195c24383d50c3a03640fc86791fd60bf4a5f40c3808a1032031c0630c3e000403186110142034419688250652170406182fd19e9030e06883290b6a018c30880010be6170416b87c10d2603dc32b85c30f1a361c53b8d6f021a25c40e6934b251a030a086c0d10be6018c00080a1065a1e343fa909481a3018c00083d50c2203dc3648537033216d404a810d0b82161c31083550d5203449d4849281a317cc3c680f70d26195c76280d0821b17cc2c8864f0b82188417985ca81ef018c2fc85b50c82196c33885c31afe32ec0e6928d011e00049d48e9280c700042f983771afe195c8b780630b820cf408686430f1a1dec07b83f2821b1dec8b783d50d261b1c362840d065a04348c78545184e11fc208440d8d264ef219ec33d06ef190436283770d8e0cb48b7806300020f542f9878d231e151445f834d0e863a2a19ed16f001e17042f9800107aa170c762840f065a0434208862d1516103419e4411869a177a207c0010be63b142e086c7081b190c1f9d3a9091d0f5605580af0656184c81e418f8cc212b2003c007031d0146003805087a7001c992438b800e1d821b5c0070e5d0d9612b87fa86c300042e44243848633d21a8c53108450d3e4ef81ab14090c968e2862100161a3c1ab430983be414a0d2c1a503462a6a176c68f1c510b9668582f684f716ec356813b03a6486c13d42dd87a6503c11342c38c3e4d3a160c459299a490a159c68f001509ee2f6837f1826240459a4279801632a2065c0cb06c1099e3478dfa849b1334a10424589b6002a11ac00b284d04ee0b3813b031a005c2e385bd16762cc404b85e71fa1065e2f59036831b170c0c640f1812e269c58093db0cd603c4369877f11c906362e08ad6827719fc0c68197046a16d4569865f048a4c643f2873d0e4a28fc0f7813b058509160cb85b515a6197c68789ee846b06342e18197832e08d412283f90e4a210c42692f51415091611a86db039a334ca5c8b2e846b08d411dc22d02a508d634983f914ba2c8c8b887e70b5a1ccc57d93bb1d6e281a0cbc67f0002005c2298197061e3f8c28d88831b924944298916f0e25065e36d8001032e0fe4116c72503bd065e0e680011342065c57d84b508dd065e00086930cb214640cb418d831a005c0138001039a2b3c28787d30bd22b520c6c18d045a19840008453165e17a496c8f891d221364741422d831a52540e680271646143c59785e925b2197c2de8b2c831b08b442185ed10ee073436d818d1c96) (q (ReplayFast.packedGroup 6 0x27346c580b70d2648d40f387db1152435c45781bd024e11a40f18c4513b9079e2fa8311290615120f2c19f27e245543f380411305067e105804d22aa1f9c0cf8d8b1a1602dc89580010a361a4c1888289073227343ed80b11b62020c708419f833e00049a08258833f000476087631f12386c70240b7841219c433c804d03ca02dc53981d303cd02de05b86930c6e0e643388679009a19dc04b81e5023e4f6c0cf93610e624bfc53642098ce219e402681e50126079e3388679009a5174325819e83cb000405b419f816e000433886790cee067c04b93db14ae18c458941d18fd251aa05bc0b7033f19e4026c06f0099047e2b3856b16b103de4bd935c816f03dc05b86710cee025c33c8a5703de196c0338b1d140615ac9dd85c30e6e388c17f40b781ee19c433b8097016e19e432d80670b86067c22e81ef023e27e451483a10ad64de43de859e823f11740f781cf2776143423787370e621c6c39e86d30412471c2b58293062a270c08f8aba833f29f4033856b13b201a439893ba81ef19c407b8b130ce211745a28b310a422cc40c6d16d16b103de33886770b62025a05bc67110c501be3c2806f065a20e442b406f80de215a042c0c9024901be05b8085047603dc0cf81d102720cac03780b101060494352818d1dfd07466e390e4837f4694343419f8986196c5b08ffa831b0cac09c923529022e72093c6c908861b1a05bc0f700de02dc04e8ac1270504961878e17001101be187806f003a0034036812502e902de15280f70cfe02da042c0f7061e3f8c42b8127010a220c29882a51d920d52042c0f70476215c093829f1fc6155c0e880850d9204e40cf408581ee215c0938c51010a146c349863706ca054a093c51b1fc60cb46bb83d681ef03dc09383f914de20aa093c22d0db503de75781331026182c30b86770db6215c91a830d0bea0a9c9c18e9f037d02de1878efc8143019c06840698cd61342033c069039a525405085c100d207342e18067032e00049f880b701ee2bcc58e8b3b056a39b41be8f1081ef00049f894b8816f52e45a7406780d2000406985b50b8202dc00085c1271a034c03481cd0fa603dc03385e9169d03de2f48aba80cf00042e0938d00d207343e98067034e3ef2033c5c100d2073415a87390f5a028433c8001271a16d404b85c30e6a0c5436393010bf2147c2a684b900cd02de9c68097039a42f417c816b03de52e453e40a18002034c2e0803900d207342da80a107ce1b5404b938d056a1cdc39d87330f4a1a5c3ac80f7016e2c5c5a740f78bd22d9205bcb1713863cfc55d40a1807201a400085c10b1a0734669853503ca028487790ff080a1f4a050d4950c0d0246178862c80d3170c2e085b501a600040138097014201a4188897900764fc4465886309c21a4c33c8d8b13aa09d40fc900b0c421dbc21486c5062a024428f8a8d159606346a8846c8123195c53d86c10b0a466c1648fb880d3170c05085b50b82009c04b80010cae01a404886930cf2362c3b789d50bf2188433580b715c22d3c1d0856b17b2116c13e82a2816f16d42e08027012e028403480910cd64c0428f876f0bf2034c2e18001271a02dc546898d15e6069c2b585e913b6222c8b487bd092a166a05bc44b00d20284048876f0c3e19e42e185b513aa1704013809700020e8425c84e9226102462e185c1004e034c0008091138e2d4c55f8af70972358c3d489db16c9024600085c1004e170c2da809701222b844d88b4f13b61ef472b40918002034c2e080270b864e3407b81e70122049c0d380b70689079e06985c1004e170c4ff85c10b6a009c04b84b90a5226948e587ab0f1e52bc59d40f7804e26344bf844b09720c642dc406981a6170401385c300024e3418a8069012203dc4e389b10896072e25c85b881ef000406985c10b86009c9c6831500d2024409380f7148e072c50a8810839700042e083150b6a025c66386bb0bf623aa093caab157e1f2422585b881ef000406985c10b86009c18a806901220d143ac80b713b62d3a05bc75d0f5a12e42a84091951a2b844c68af7034e1f82034c069062a034c2e080270b860284000938d0cf2079c09380911f3e2a345708af3034e31fa048c1e70b0a028433c86930b8616d42fb806901ee0ebc0008657024e02442438fe904ea0b2436040918b6a170401380971f3e0e8435481e70b8617dc03480f7075e028404881cb00de02da0e5c38d0f36363a05bc06d016d02462da85c1004e025c7cf83a103ce161405083310cf2170c2fb806901ee0ebc000801d00420abc3cd814104ea085404881ca842b092c05b4127871a1a4c2fb865714ee049c49e847d19c5079e2e185f700d200042e085711afe1934274848b091e1aa41ad40698002170401380d300d102862e080d305f217dc00085b50b86407405080270b8617042da800102d6079c0b5809703de0884524844b07d102862da85c1004e025c2e180d30ae207ec17c816b042a02841b780f4814316d42b881fb0b82034c17c82150141089e3159052842b188482940a18b8216d401380d31afe15c40fd82f90b86190432786470cae028451c833517c502861b980a083cb170418080d38bee0c3415380d30072085431681590bee0a9c10a862d01a62dc20accf4103ca004491f8158842b170c0698039054e0c3400085f7042a15c451882bf013a) (ReplayFast.packedGroup 6 0x195432c8e3d19c1042e01d86550cb238f207ec03b0caa196405f8e3d174502fe32a865910c6114c771403b803600ec08580fd0caa02fc6648ce1182e0bf416a8161840a325a05fc6a10caa19642af84e48077006c01d83b5021603f432a8659170e2e7c5d38b6f174602fc21083db172e01542729221171615045b992a1089a06245c7877904da0e2a01dc0fd00361a7c31686550cb20bc401d80170caa19642738926823b33dc67c83bf1725042e00d869f0c5a195c08588af029a175408e8ba71996081464d411d894604720a6c4411711047600d8cbf172e0814646410b81fa006c34f862d0bf2195c35186550cb201fc2d38ce90b5e09740858093024e29e468f84a3197e081c5cb410b98f6128c63741018036132a05fc01b017e03145c340fd8d4212bc2ad809f8caa1964431407f80fe027c5bd820518b9027e103888080ff006c5c38c650406320a01ac01b0cae1a8c34f81b90069015e00d8165177a2ecc1158bb8807b006c5c383c7197900be0178b93007a2dea01aca1903bd00c64579188803700d4018801b0cae195432c87db03be2dec04994730077139c5d140358c56006c01a86f30cae195432c87db03be00ec1c78c3b0126054c58240358036005c32b86590c5600d41c784a4806b18ac00d80170cae19641df8cd48063195c11481df006900be018802f18d900d611480350c56015c00d86570caa18842e4863b0c6e2d9c5bd809300fe16cc13f8857263501fe5cf801b0de61c545cd83fd1725015e00d80170cae196401d8bcb078a2f1201dc01b0cae19542e4803b18ea015c2d582031925015e00d80170cae196466c403b8036005c32a8659077e0f141e4803b09ce340a01dc01b0caa19646a340358c5600d411486a10cae195432c856327e2218c63c8237193a024a01ac933003700d404f801b001a19640bb810f01fa2f5c5b5811d17a100d601a8057007601fc5bd8c3d021608fa03fc0350caa195c12380570caa00ec0a9830080af1a84351865911ba278201dc161047500d601a80570cb203ec32b86370c7a195401d8b8b06020d34179922116d62ddc5c78b73029a0c0c5c1821f16f61f6c5db40578cb203ec32a80570e1e2daa02bc1e9052645543f6871b041900ee32a82fd007500d602b865901f61a8435186550d3e01fc5eb8035023a0bf416a8bd080ff195c32a86590201015e32c80fb0caa01fc02b84e510c631540918bf080ff18dc31e86550bbe01fc18040578d42196407d862b0ac60f6c2af86570caa066499c823b0042003c5ba83010322110c15281530e1e015a0c8c65901f6195c31d86370caa16cc3ed8153033d05865c58c470d421a8c32c869f045a048c0c8803501aa058211dcc470d421a8c34f8b8b045a048c3ea8034821730f432a82fd0d421a8c32c812304762f6c0c8810b02c1091e3ed8092847f08ec09187d517b5033e32b86550c0e033c390423b8cae1964091811d17a2131c5fd422d845a301a01dc6a10cae1a8c32a86590d3e03ec01d42399472033c66e422d9ad62e2a10fc657047d067e04b80930e1e3bb202bc09317b500ee0808034802f00ec11680170caa067c00580571ad207ae34786cc80af08b401d819f0016136c11d854100ae212415b87310e721cf43c3821f04720bd40f58259106a262211cc22d0076136c51e883512cd087e333831f2391067e0f58057151208b411d8057002e067c18c821f13ea0c441238239066d091e02b8e76843f474411d419f80ae262428b823b033e087c50a8fac847700ec02b81eb11aa2bc2116c03b0b82087c01d85bb00ae165456e41eb8b7600ea02bc03b0b82087c02b81ea833f170401d40578076091c34a8fd0802f1a9c35286990076067c116857900ae08ec4b18579002e27ec1908af480af015c2f28e1c80af143c289822d03a608ec352803b04ea09f426d805684fb08ec4f6810d29c62b2213ac9f10e02538c542425980762b744c98ac684971a3c82f423b80760886005868f044108b6353803b0d321a9451a42218d4e510a0cfd3c5043d00ee01d819f0f0a00ea0cfc157043d02a618c839c807702a401d806713f102a656b821f01522b8428281ea8153087c56b80c70a12387201dc22915ae00ec52480a900022b84282819f0b6a034404b8af3016e023a0cfc00115c2067c56b403b84522b5c110800100822b8401d8505131a04dc2768af284432b5c10f85ef1c85067e57b803b05f62632053c1270d262c4c32a819f0b8e005c05383990812077c0308d9b024e2c4c3478220814f02dc0938b1315f608b4086800b095e03ec703846104ca10240ef80a71dd20bd4528422d932a2bec70381a32461088605b81271626171c00b8afb0b762c3c4ea83a1087a2c441f784c12259067e0938b13033e0434104cd070015067e42881ab024e2c4c0cf801700c20bbc673419f824e171c5894127833e049c8aa87e727e23bda093c127009b01340f2c0670081049e8aa87e7013a067c9f8812718b201bc0cf80b710a2043426189be824f4bdc4db409d809a027403381e4813b45543f787ad0fce1d040cf93f10986027419893010a3e08b42a5849d0ec610042f48b1105c62cba04ec1e506222734037819f0bea362c05b8209051202740938545062a0a4c110422d863a1d8a110d3f122aa1f9c3f8875f02ae1d8c1a182158bd22aba104c1e50622))) (q (ReplayFast.packedGroup 6 0x4eec503406f806a45543f8875f0fce1d1c399802f00de254414994ad04223214456406f80ae2a82035c057006a03e40864057806a01bc2c08166807745543f387b30af2074c952803a809f00d459792530fce3fcc97b4035812a019c035802f215a00bc01a8aa308ea283400093ab016e023a01ac04f02ce010401a404f805e1ab48564035941a298418b90da805f015c0278017005e047401a86db039a02244d0927d22a900d608e805701ca047402b8035005d04761e6802f809e005c2e3804f027600bc5518f37134d013e017804f023a03ac0908aa3034613047a7412d80c20522090c11d01d6198426b814f25b900d60008034823b047402789a70cc2135c34287e70e6616d492389a0823b013c1da836100ad039600089a0809f013c07284c100ae0ed42dd8a7f13460e8487a806104cd0396027805701ca146408e8ea508ce087408e804f04a50476260812101ca013c02b851903ee04740b38d0b1b1605fc2ae411d9e6e0472090c04f005e0bdc0308dd8823b039408e84c10c3a00bc45280570a32013c1da80611bb22334090883b01b601146d281d3039e2a7449f89de8243001c37580d8823b03ac027859c81cb03ec075804f0b8201846a685bb099a2bec7238afc809f015c01784af09b6039402781a302170434078c03d01db170454e404f80ae136c2578991007a013a072c05709b603ec6b8868f1da9015e076899f00ae0392076c02f034a03c40b3824101d9040607581d32866101a07ec5c7002d03c607285c10d5a09ec09d89a11f362c8a076c02f01ca170454e85951535039601780e5154600bc4bb80ed15410396072899f16522c9c076c32322a9039607681cd292a0392076c6db01da03969c680e50fa62cc42f38b3a81db1b6c07680e5934e16d404b80e502ce2cec2b580a101e103960d381ec8077282ca348b2e805f00bc01d86db039a01bc9948166819f053c994409f910a1ea2017c02f013e0822017c09f005e0bd400589d10b8216ec05280cf0a6a005c07580e50e4201840e98d410f9e366a072c0171e42121424389d721de376c1dd90f6819f14d400b812100c2376a04fc02f055a005c00584db05ea03ec0308d711a8100ee01d80d3012900ee04f8b3100024e3401d409f813e025c50680bf8bde02f60eb83ca813f28344d3809f00022cc42f781d7056a1cdc39881b3252a2cec10c870702aa1f4a04fd38d0b6a3f74598408f811e2cea01acc5915f500be01a802f079a210452e402f806a00bc04acb3112a62cea03fcced002d00d601a802f00024e34069803b941a36549f4403580de059c36d81cd01a623fc0008cd314b6273c25d85cc805f00d4005802f002e12bc01d403d83a60e0a01dc5c1007900d6005803b09b600bc00b84af132229342b28034807b03bc22e92a926aa1ce4402878708e100ee0178017001612bc01e803b02ce09ec03f80918b82297203fc16704f604ac027c5c1134100f601e804f01d6015e2e085951341013e01780170a52002c25782b70e721eb48e5403d805e005c00584af0077267c52d80eb006b3fc408487390df204b2017c00b09ba137c9f893550315006e1e18016800f18dc00d8035000e187c36340078c7a00d401d801b08a6001c017863703520664179803c806b001c01d801b08a610d40cd85368037001c00d869f0c5a00d4361819b179d00d600d86550d460d540178d49060232dc102816a805f196401d802f08a64fc422a8007086a006c32b86370d46195434f8035009e049c83c81ff0de2025c00881b904ba1fec02b8a03143e12c41c28094807b00ec2298007086a006c35186550cb214bc1aa803d013e38f4677403d8cae195411c4035807600bc2298455000e006c31b86a30d3e00f42de8ce9006a0974385807f03361b1c027407f846206a2027c03b005e114c29a8006807b187c017c03d0076001c28f801b0cae1a8c32c869f0c5a16f42ea85f9299640a4674825d002200940d7804f16f631d46328c6f199a3184634841f04d20b545fd8397005e31b41ae8050809f195c32a86590126049c027403d80760f6401e404f9dde29e201ec01b0d3e18b432b814d0b5e22bc03f403b809e00ec00b803d078e02f2027c03b002e00f405f801b0d3e18b40728816807b00ec00b86570caa19646a18b9309863b6201dc03d1746001c32c865501222e5c00b8d4317260edc01d8b9e807b001c01e804f01221ffc67d4091800e006c34f92550aae0242027c03d000e006c32a8659019e013c01d8cc8809f00f402780cf80361a7c048404f8cb2195c32a80171db2049c003803d26d2013a01ec017000e147c32b86550cb20e3c01e80bd078a0eec76c8cff0aae4fc40df80e2817b005c32b8659071e00f40038655023a00ee2ab84e0800f195c32c80fd000e005c085803b071e00f617083c7078233da01dc03d021603f401d80bf009f18240b0403d8216001c00b801b0cae1964664838f0079001e01d86550cb238f401d845301fa006c0bb80070b7a22e402780bd092e32fa05ec205017a125c64640bd99d200d424b8c6e809f006c6658c7b040a326c6748034800f00ec30f8d1502ee340c0678cef0036332407e80bd009e345c2de80070b32325c67480350201033e31b81770076114c0b2861f0d8a027c68a8d03019e128c60b40cf85a2033a0bbc3d90075059601d80bf0076) (q (ReplayFast.packedGroup 6 0x16dc2e28e6680b3001c00f8059019729ec1f28016803f007c04dc557058500c618889e0803f137c00f8e670b6e001c26f801f1cce1854018401f89b6137c00b85c1071e0bb2003c09b0552026c3388007001645e431582e50b8216ec2e3912b11522df44ea8a7b002d001e04d867109be136c00f851b0aa61564364912b0d4a1aa44e982830ce21a4c56681490196001c13140cb802e2ea4176401f803e028c05685310196157a00fc4df002e136c0c5800d003e46241c882ed0aae188c9a7418b850602c45479250813706440c7867104b6026c0c5855d09b622540d7418b8a660d4204dc457013606440c5409b89b6026c0c881b104b506460cf91790016064435286a904ba231c0d282e5037206a429885608373064435286a90a32097404d81b18ce206be3498006835302c44559438834b19c406485550d924d3c21b8acd05ed067e0c885190a3615642dd84df002e19c44ea82ed1752466c04c810f0d1e12820c8c19109be005c26d86710b820e3c2dd89d505da155c80a41998d26042a0cbc41d20160a8c5548b3d077208020c8c8c70aba14c42998563019202c4005867105cd063e35290c48237046c805418b846a19c468585610a62096c0668422831318cc2b140b388ca15cc05940fd86fe03f20c1c1972159001e00382dc82ff001c2bb4177800e38aa06cc00701b1059e0038a4a82cb001c8d74161800e23220aac0070865053e00381bc8293001c52f4143800e0dd209fc0071ca504f600382908277001c83a4135800e3662095c0070b5104860038cce823b001c6b44117800e178a00ac0070029042e00383988207001c6f740f9800e378a06ec00701b903c60038bfe81db001c5fa40e5800e3432059c00705b502760038134812b001c44b4091800e49a2047c00723150226003862880d7001c12b405f800e04fa028c00706d9013e003918c8077001c355403594e62d1409589b8805f0bcc013c7d5021e119c248400380061704017802700d62a72017c03b000e000c13d802f061e00d4027800b00a2138c28e8df3002e17042f1809100c2281c0ef8109039e355a01dc04f00a2005c02f803b02862c8a02fc0030016059c02780170896143c0e5831500a2138c01a802f049e017c2f2834880a3013c001802f0a360c3c01a800b1be6136c00b8051149a0184084868f1ab901460278003001612bc00b851306fa508201ece29002d00d600185c1009e005c0358051056a1ce43c3803525162bea01ac007005e00d4001828702ce00f42c9834105ea0c3c28e8957235e2c8c29a85291af6442a028c003006a0d0417a81cd039e0144503406b809e050c00b405182e21c4412184aa807b000c01d804f002e16ec0a18b2c806b009c02780170006014454d84d30216013c00b802700a22a6c269803d006a00bc28e8027009e005c0308a9f00060e843478dfb00af0ebc38c837080a3009c027801700c200d454f800300a2136c26083a11bf627ac0d68ec280a3000c013804f002e043426680f0807b009c027801700c200d454f8003007a2a6c4c9810d01de0e846a092b5075e374a01ec027009e005c0308003007a059c13d80ec807b150435685290a6a376a01ac5bb0005009e01391d10069009e01381d3006a00f40d594ea807b00f401d80511646074c0288103000600bc28e806b03d6323a01ec05100d600ec01e8b2303a6040c017851d0006171c02b8c8e807b00d435680510a6a000c01380890b8e005c25e8061007a2be47064089805e01ac001851d062228d42e386eb00df134c00b406b80a200d419f8a05069e07b2028c03b00a2000c50385c703be005c03081d3000651fc01e8da509b627f2028c04f002e000c01783110a3628d4366868f00a1013e2e38002806b000c0b3827b004f000c2e08007006a000c0178027140e2cbc2f4804f09b6171c1cc8057802e014626086ea809f2bec7c49358806b009c001802f006a00ec503804f00a2059c72585bb014e4fc4596844b07420e8a028c027050a00d2027c0fd000500ee2e08002806b28140338b22804f000c2e08321165d000e01780350006059c09d809d032e392c013803b0cbe013c47e8a5d140e45546c587e70fda1f943f487330f461e2c6cb8b2f0ea215ac7f98d0b09861cac298851f01620e8457f8945074a118c059859f031e17fc0d882b503aa0142027c03b000604ec01a865f0d061f9c3d9886e807700bc0018167006a0274725803b03ea210c504403b805e000c0b38035013a392c0cb8057153a281c596915502661f9c3f883150e661d1c3af9050804f009c01d802f0006059c01a809d1c9607d49d788fe807700bc0018167006a0274725813b032e009c6cb8380804f00bc0018167006a027402b8663032e2a7418b8d13123a045c4364003806a009ca3486ad005e42b40138003043200d402b91b71539009e035802f00760c4401a91550fce1d1c3998057056a07340138a9d009e146c054406b805e00ec1888003006a45543f387b311820dec2f385690e8e1ccc3f2865d005e1d8c4918503015201aa01dc05713be00d48aa87e522ae47ac2948035140a000401d8a06800700d48aa87f10ebe1f948ab87e70e8e015c017814b00de02244ef885d1ee62544a4591eb030609bc060842f295a0f4c717923d000604f47a14089806a4554037802f0d5a42b4a3487e70e66) (ReplayFast.packedGroup 6 0x75c7ea90af169d018e03180590071018e02689c301d60adc39c87ad00b22d94000905d169d0166026808f00d22aec02c80d300c501660268059013602345a7409b8002023e026815d001201644e18087056a1cdc398877d252a4c2404b8133062a0c1c09b8002810f01343b44069809a01a40438001169d021e0268059010e023607b8b1c810f0284034c04d00d22d3c026800308c2031c02680591386000c28581370fee3a6c94a851f10360c1c72d8a7c80d301a402680591386069c2888a7d0ed23d2a034c04d00b2270c03483150ed231f2034c04d00b2270c980851f0ed2407c0014059809a021c5a7808d157601a404781e500b2002418a8fdd026628a404b8e4b023e2c7444783a8811f01340468abb045e026c033808e81370134034808d157600247ee8a290ed211b2047d0db145101a6026808700d10236026808d011e020c58e408d809a023458e808f809a021c24f8b4e811b01349e58a29010e2d3c28781831fb20022043c001009a0664514800903ae021615a873b000614247d640698a1e2d3a02cc04d00d201ac725876900062c7429085c300b101ae02680411fa901a6026846d0fa628a402081d7001101363c2804d00d201ac26181570cc21a043f389bb13b62d6a035c0cf00d301ac0428157009a01ac043831122aa1f9c3a387330a3601a46d180a90429021e0ab800322aa1f948ab87e70e66023449d8086811b2d6c51083211565021e0ab8f6a80d701ac36a804d02a6455428787e702ae021c97b8aae810f45543f38763296a368a035c6d5009a055c5a392530fce1f943a3915702a6021c0358aa6810f01340ab8b470cba0c7496c404d809a049c1058e4b22aa1fa4001934128d502160108856810700dc75b406b9e8647ac277800280d3000c0e8915480ab17045a0404f86fa005a01bc0370d320c3c153840b04b900de366833f006e086c016804f0d360c3c128829502e9013e1f386fb00aa08a4279826d24b64a441fb841b02220daa01bc69b0d3208a4187833f024a0d3497d88610a56020c12484f30d5e4a8c368928f02a21bb49bb836b084e0ffa010c0d3004100d626f800a804300d44c782b3004100d628d830f131e00840418fe304520cfc17e82a707ae023443081db083604fc018c3b302fa13cc2e886af01820462010c51b10aa1b3412a808e803f07340a981d30013026c00f80090061007e00189b901d632c4027809a80130024001833f003e2d72004c0350cf200244dc80eb00422ac401b8b45208e15ea01bc009137203ac01b4035801226e40758035006f013c65880028013000c0a586ad006e01a4042800880d3000c01b8461143e0084558893716b21c8c5398fc50e5500de5a2806b00062d146178e4b162500860108fd51b7e00dc03489b8806f008401b4069943e021c9dd873703664d0a010c72514e6045c5ac80210b7a025c2b580b9162602dc03480b10e62321205cc5190137000c5a28521013502c60b882110276116ca238749094d00863928a73022e005c05c80b102e2084498f82bd0276071c01080250392116c812813d168a025c25c856b288e1e4c3a4851f27a60c1205cc0b70cee146404b8003168a15ac7df40b18162185c2e440b1926e48d405889b9054e0c342fa826100ea045c2818003026e4e62058c2a703ce0cb41eb409b87f62d62042c9b91c961184763818c809f26e404280030a3203ac34a85e5056e04dc91887310e72068c8dc92950e062ac4185815f0466287c5ef804f1d8d021634a935516250166629801680632ac40188059156100c6849851b027e17d4153937707fd00265ae8b130006141c05b869300622ac408e85e50ea21d943c1879d02161a4c08e85e50006021428f8008810b146c44188730d9204e4042887a80130c3c28d946f113604c425780091b523b9a018cb5d1626000c283833f013600c40cc8b5c81371a4c0858a1f17322d62035cfd50a1e021c3e9405980b22d6450f82191faa026405a8003212604c41464037861e00dc090827700b3000c2848b59143e02e415583d7062a2e6201bcb451b7e0164352830f00d604c400481731b52039c63983d7062a00da035c0931d2901662878b590f1a02dc00190930a42451c0ce879f0bf21d3c29c86c680633f542898ab1062e29cc33c83150d8e17e40998b591b7e261404b401f8a12007c6848ab0803f17a45ac401da1de43a427a8fde800f001c26f8017003a007c176800709b600c426f87f3256a14cc2988b950d1e177a018c00709be136c15c8007269e007426f80170d1e0bc4714401f800e137c26d82b8803b026c003c235003a342c3388693000e3a740878015001e008c2c28396800f001c02c91c50c42368400e8d0b003e02c403585190aaa20f407d80cd0062046a058c51b00d500c68e2942f0b4e00c2035c47700b3171c02c934f065e007468585c103122df443f40598d86187c2b04031939207cc5fb401d8b8e005c00f9179001619c417b8d0b1b1616ec8958e6701963a4c3158457238a02c400e9257032d007e12f80078d26001c00f800b22f20164018806d034a01aa018c14d269e47140cd8007003e170486b810f115e01642aa86710d26062c86b88af029e01148048469006205220a7c1e3029e042c06d418b87be2efa0a6c61f00b1052641d858e80b301640038149115e0fac0a6934e8293)))) (q (q (ReplayFast.packedGroup 6 0x154020806b0b824d0202ac06b0b8e015472585c1071e01cc029807b1cce138c065407b80aa392c0358693191e0c442e385c100a6187c31582c1019247140c7801f21ae329c4ee404180d6171c00b85c10082015403980530d2601ec04088511d6e23c414c87370efa021c508829700c2056a043c901025a284a040c06b0082171c652801680f701ac2e3801700f61314001845f020d01ee029806b0b82171c001846b002e038c259880e80d701ec035805500a6019c725800901021654428408180ce0024039889d012d0106040808700e6025c02a804100ce392c004889d0219010603d8081010e01cc04b80a9008202fc004408780aa088c03d40818102021c0e2807a810f01540408e4b0d26171c00b808706fe04346478503233e1e2439d9246810f01540408e4b021a000c2e08053185e2a9a040c5c100f6029404080bd062a17f406085fd010d03064f183dd155d02f603d80a5010217043b785f9017a278c5838aae817b01ec2e080a50bfa0204043ce41079502062e080730bfa2ab44f285ef01fa160a02ac07b00aa01cc02080bd010202942e4408181021a4c043816500aa0c4a043c0bd002e015402080532682334c0608e1d010d0306029867900aa010405e86c50ede45bc66993410a3e0c5406080171c421f8c5538e2102250306029805500821dbc8b78cd326820c5497488f10bfa31f45db40bd8b8e0154035c0410012024c039809700d60f2a040c0550082140c05e85c7009a020400440bd8d4a015433c80bd0ede1b1419880530a6e463c0518230817b015433c80bd00e601042e489d5002e014c30f84e309060bb205ec67900e6275402a804100a6030430f801703be02f427b40c18d4a01546c5867900a645bc3628a8b231e4e9205ec1e10891015602a80b78cf201ea02ac07b00aa019c00480bd00a603dc97a4055817a171c00b805300e6019c39289d500aa134c06280b712a63e6c4da405580aa0304062c9531c4101564a98054817b1c94033807300a601342e38017010e275475d80bd1692030626080c0817b013426980bd01830e8405b40bd820226f205bd0170d1e40c2043cb431f3626da038ce4113ce02f455a406d80da01c468c825a8107171c212408181264ba203dc05300f6020419980730ce2171c73380170b821a4c0419179085a177c0bf831b05820bb2041c2f7010301cc03d86710b8e399c827805301060c9419685370d8a187c005868f002e1704040408380161a3c33880730b8e399c00b85c117da10d4040ce2900fb38c42ef407b80e6014c03d85f30b86407403d80670b86005c029807301a201f41be93f1049901f605b8097018207bc4ea812509c2218c850407b8012074c00485ed00e60f2c04b40738b7a000c48385b50a3e16ec004804d00e623043d891b9010101ce004805b86fe005a029c003000e01341f78053023e142405b805b0d8a147c27c87990f5e0004809800880b7001c001804d0bf20fbc00080090bb61f1c3d7901280a7000c003804d0a1200040048ced0ff2005a01bc067010d00c62258016803f17d475c40199072034c00f8005071e006401880210bea005c15380370c5a014c0b885c921ae16947268119121d014e15385f50c5a17e4069800904223b3c02640378062398c2288457006d00c6002801f002e13ac4318031023203ec0308d4c80630c342fa8005003e218c27586eb0076005c0698e59003201846f84005803e014c00287250a6a047400b84e91fd6018470640058106014c001830d054e0cfc2fa82291ffe208400288e7088a0c9c07f86cd0f861bb495082cf232a2eec215803080a70c342fa805b1ffe2084026801f109e01cc001830d054e0cfc2fa82291bda01f461084f30ba20ffc135805307e24a3c295836a80b7000c00f830d054e034c2fa884f00b618b41478fcf0b92182c2d2860d00f600ec969807318421f0a03dc01705fa1b042418e2880b7007c427805b1bda484c22c405b803e034c54589070b91007e00f804c806f498c0ed82fc803f498c00f9383089e115417e8e6303b620e200fc5bd061a0a9c069833f0bea08a42fc807b10720a3c02d8d01036e535430c841b08820bf41689239073e056401b803b02da05a40bc8597018a007c134836b073608140c2401f8012007c704407b9cc6113c22a8f31107101a61a4801680c7019c02cc04d12a60022026c0630012016403480c700f617b418c9491000500260268008824f01344b74097809a025a049c04d012504960268e22824301348394019809a006208fc04d27b504760268606823701347ea4119809a1c3a08bc04d1619044602690d481ef01349c640cf809a2aaa066c04d12c9031e0268aba8183013452b40b9809a280a058c04d142d02a602689e881430134516409b809a2afa047c04d16a502360268b2080ff01344e3407b809a2d9203ac04d133501a6026806901a601d44e18021006e3adc5a78b1d27721da49ac4075809a000c03a8527169d01d60268069000600844e180eb026e135463140698006013451480630012075c15a873b1faa01a467989c280d30134034804d00ea0c3c51480630012075c28d82b5252e1cdc098877d00f605ca03ac04d1452018c00481d71faa0c5415a87370efa06cc04683d7052608f403a81f100f7039c026840300f601fc58e408d809a01a651480630012) (q (ReplayFast.packedGroup 6 0x8c0a08138804f000402c800b0d1e00cc315884519ea009c2ef40598002002c34785bb0c560d5c75e80588067000400584dd0b7601446b983af0c3a1a3c01e803303f60166000800b0d1e17043159263061100ce000800b0d1e13742dd80511ae60ebc01e861d0b8218ac93181df044a0b1200ec03300390146000851d061e002c02881eb16f101461108000809b0ebc01e404b81de221409740498092012c6f080c72221012e06080f71bcd01268878ddf01a64432021cd27007900fe15c800080672c2407b812c801b00042e380010b820032018d07720f6034c6d3400d800200c400686910c86123c33a92f903810036018851d138a00340199189015a00fa006c0010a3a00c44e2800d0a3220a423f861d0b760ebc02180cb0d7a18ac3ea900b024a3582019c031091e1464019803f81c2094a018c489007e00c406f8252808f16ec00040318002122423e869b007e1a2c028892d001a002c21289030b76010c129810f125e00c2021c5190d361a9404e80e50ba61efa01fc00112061a4433a933b038100360068001002611fc021803f0d521a944e980130a3a0042021c0130a3a3464008800108fe00fe2dd8430801b11f4006851d0912010c12940138916123c7bd800d002600e440186a90d4a18ac05d40138002003c2478f7b002619cc0658d73075d004e007848b0d36032c009812b0269004e247848b001a3dec34d864f00c9003e2e38000801b00042e38001053a004c006848f007e16ec1d7400d800216ec14e800d001d0116899913b01a6382a007d2050a3a003c2448252807f011c022803f019618ac0c7400f8022001401c8049001e0a7408786a50d521af405280ca809301248c9848c8093010c06586bd01c1010e000869b0726240c99d867501d60b3434840398b820002008c0010b8200042dd80108063012405e900a8023001401880110c9a1924321806504a600540198425092500de4d58413135900ce23e86bd019500c60008643000a1a4400180410a6a09e43dd84670ca2193432481470a1200c412982d5002a026435e80cb175203c407480bd006626ac01b89ac8067148466b88b3208100c6000800b0902011401f80cb1ee228c435e83390faa483200cc1370d1a397a002c0050d3a00640008519000e136c2dd85c10f6e109448186430ca21eec0788279008608747b8806724190066000851909b6124c06d883b019618740199043008a190c2dd82790c563dc412d87272419001600085c10002136c28c8fff0c921eda000c063000a00e4054801900b217c4020809b000202040678121009600c201cc0390005012e2e180588073013402c80410072170c000808f00d217c406680b10cce040403787ab0f1e16d4025809680d301042f880a0809b013402c801900820004047808108c23a6c03f404d8a12342201bc5ed00e500c601880688013376487680f721e9001601b8019000a024c026934d001100de2da803680e7016c40a4037800601cc0208037000214d404785c31fd601847064073806e00049d4404b816a34ca01bc019000a046c0498009009a00640028041012e159c2be87b10ee2000c0e1811103b900660258037003201cc9f88075016501ce00080090096013400c80930042389a033c7a10055012e0338041006e01d40468117017201cc090804a822f010403a808d00ce045c86d4075806e151a033c10d0a26019c01b86970e76000403a4067806e4fc434b873b00ce01d6923800880cf00dc9f886970e764eec03380a880e701040468319006e11b428480028097012c03a4037806e17c408d8073024e0004058935d017102ce05987d28263077c03e922100ee2edc0984139806a00740688b08826700d458480e3025b43dc7f084f521e103fe07f8dd101c6439a07fc0ff01a2374a014c0291e2d049603788f0823f02fc6e941118bf6044208cc75f27f903ae02889c4814f3cf4398408796b628748e88aae806b047c87d40299a8203dc78c40218042021c01a80a70042021c0008119001600a40ef8e0702320e3c02d824a806b00d408c40b3839e02e2010c51b061e039c0b980b3032a47fc05980e70a360c3c0b981f100420654020800f07c64a22059c51b01ce0c3c0b9802103e2157c3fd817b001e02cc044922d005902ce28d855f01ce07c401082d902f60c3c36e805e810f039c28c8245003203ac0f8830f02e6021c2af943f19561924045808903260f5a043c24501ce03ac0f88ced0a320c3c0b9812500021ca424887ff008604b400c809303be0bf41b081870756150c33d8087055602cc1eb4131a0c2366c0719064825b146418781732442177a092c5190ac615741398252810f183430780e700821464075830f02e6021c2af81950a7d021e7f180410c46115c1eb81db010d03ae075824500320334000800928ae013208fd10509ea3f9208ec3f50f85021e04392d307ad044e29481090e19041e21a8536811f14b4290808e820314a403790b0802f0f3c00b40ff876e005a07ec3bd002d03de1dd801681c70efc00b40d38782005a068c3c5002d031e1e3801680c3018400b40c5899a005a060c3b9002d02fe1e48016817b130400b40b58742005a053c2650031029600883ec81071704041406b80d63af2043c021016902062e0818280f7029c58a4073808200e2035c28b02cd015604c81608083) (ReplayFast.packedGroup 6 0x5082005c6ad0bf6008c00485930072004c005802500e1004e00780390bf6002430186650bf217d4014809700c2159c0e98145056a06042cc87370e620a4c3be876b0da618b42bf845b088e0dec00980a9002d00a60118315045200e438e80610052074c4db8035216e039c0778635162100d601c81ab1832042c5a14029842e527ca758145053606840da402583be074c02e94ea80130234004402385a2002200fcaed0106011200dc6eb0dc6006c31c401d803e002602080230012009405080c90d9a010c01a803f005200f407d92b50aae1894228809102c6308400e4043804a002405080470d9a0ec41d78dbd009a040c02840358046009400480a1008e1b3404d8063244200fc01a82df026a00f42ab8143003900d601a803f0046009400480a1008e1b3401c80c920a60de445781df075e01e4085861f018e265a01fc0250046002405080c9007d00d60318025004600240508047007203243158627006a02c40668053021d00d601180250c56018c00480a1008e1b3401c80c90136042c1508997006a0b7c0fc8135008500d6012862b006a188400480a1008e1b3403480ff076236f40284069804605ac01280090142011c01c80c90e3230a407a406381ce177a026c0250012028402386cd009a0ec2028c023013602b4067801505d1013601180af019e02ea012c00f0a6a014404180028047003c0128023008e00e499d889321ae089a011c025008e008c01280090d9a00d421c87c5008e00e407f81bb013a02540b58063009a0da403b81d90abe2264030854880c700d407f816f00060da40994053872a00f2026c1330005008e1d783b1004602b408a4025808e014c004802501324fc40269355012501360298025009a018c004809927e201cc034811300f901a60048099095e01a4a0a407380a600940268063013e3aaa026c053004a0134031c0090132041442893f1095e3d12026c04d00a60024012809927e2018c0498073008201fa039c009095e19bc22e810923da22143bf873f01860b1c0f7807280c7014c004802501324fc4031807d8356014c004802501324fc4257807d016e03542788f87068e01ea03ec0530012009404c93f100fa4d5458d407d8cda07bc18b8e1e80c7002404c8063095e016a031c04114b1016e0d58c330c96012c3c48207023101362928002804b014c01c80250012016c0ef88af0bea0f84026806300f300f47aa862c80c701040298a310d7a2ff430f808f010d0136004803907c218ac026405b8072002403e805300720094829862b00120274366803d02ee0eba012c1fd03f602bc5188025084a018a029c00900d61284004806b0142014c2ab80610bbe456c6ae92b509462e446e940538112011c029805b0012028490280b91ba601e46e740b98012028403040898012028401a80ff0d9a02740bb87f311050026007808900120302044c62b0171002600480890f8a0702004c0b9008e06b401c845108ae0024334855c8173011c01a800f017d021e0b58975018e02e2004c0870011022604d8088818f05ac433885b0b3242e2060c0c10072011c04480bf0c86026c01a8625035a021c80e803f084a003414e81e320a5030602380c1001e18ac05f80348183022404d82cb217a433205fc0bf01821c6408f90f4817f031c00d80bf1ba1031e87680d11bb1030607e80e31bb1021e0438dd3018e439a043c0c101a63742022c045010e37f407e8e0c810f02fc07191348107148429680328003020c000400b8016021a038c00b00e101e600580788187030c00040d58b8a0002067c00b0695033600582708193264c00040bb92c2000205cc00b042502ce00585fc8163002c49740a9801651f2052c00b0625028626f8000813b1a24000409b8cea000204cc4dd0001025e0058aae8127002c086408f80160cea046c68f0001022634880008103002c4f1407f801628ea03ac00b156501ce0058ab880d7136c0004069800217042f68a5080cb00042e3806e80b7002c19a4035a036003c6eb8129024628bc8818f1d0376035401e93390de6488401a800280b30aec39b871b041e015e0078060806700042e08b4700b600042e08b47082616ec5a64021801a015a00fc00b05ed001e005810d0346000401988510b8e170400380590042007c7b440598016043403d8e07216d00c600080310d1e41a2019c00b021a15040d3800f00de03ec2718ee1008207b47b4402183a602f403091c30575007e005810d24c20d1c3ac400b8002002c3478001003e002c01980211a0d00ce000801f00b203ec023800b001e01946a08f1d00661c641d38f1701a23c72032c0010082016400f85c124c6077c315835720a624c4250401d803a000a031c3ad0079016600780590002170493181df00c2366a02cc0010b82007c007838f0b760104187926314f20d4c1ac8bf905020aac366800300b2014429288f10a360224441405993d622fc01e405180c2376a019cd4101c63c62013c00106c603242e7401f8002002c347802700a2007c41e8001003e002c0138483061a1b345bc825506b1007e0198001004e0c342e085f5054e029400f4033808e0004013800b00661b3423c85c103be18ac1ab806b20a500ce00085bb004e1c6400584dd090e01442e08130804f000400185bb00161a3c02884dd048a010429a8027007a1bcc1d883af015a))) (q (ReplayFast.packedGroup 4 0x122c246829d06f60f440738011003607dc8c98005056e00e439c80470e06006401b401b87ea0034188801b0056041c08e80268037003402a86bd00ce00b2008c009001a0004245801507a212341fa801d0c561ff436e801101e600e4023801b086a14fc99c80ab084a07e41af401181360362000c01d01360054324865102aa00240068001007218ac02f80a500da0042000c01d01360054324865102aa119c0048eb700364ce49cb80090072077c02380ab033648340fc800100923584059831914f1006e01c81df001a000c014855d11e202f4041907a802f00240068003003a0054014809b2442005c324865108ce1ca40458155028e157405581930066008c9068319010600e40238eb719b602cc018401780120034245848d053a009496792c10d9e017a00ac003002e00ec00e809b0a3a0054004848b0196006c328802101f216ac05680cf005d005600b801d010614d404d8009003e1bb401085a117020d9c2d580a3015a033c01a8015241a3224076403b8a6a0024006801f008e275a014c0090051009e013803a806b48848ff80dd05621c22014c06f0006150429a806101063832012c0d702c6051a011c535010637a488e80d32225005e28c806b0ac5002e00e800f00c202d400580090b2617e405e8d1d13d637ea009c04f018a) (q (ReplayFast.packedGroup 3 0x42d88005012600e4020807501de199400080930006025c22f82b70ad62a92002c0010b62010401c800527e2001c03d8b470992016a003c0010cca002c00b8851035601943d38002800b000401c8041000a00442d880071c0e26ec0058319014e0ada003c0010006042c00486eb001a01ec5738b10800b00040a58007001a015c0024011800216c400880410072288403d807514f203bc14b80588023005400880178632002c33286b9110a202200ac0390b6202040058b07012d004600880010b6200e420440118002024c005866505a5003600780c4800b068c02540018082003c00180150052002400680170002) (ReplayFast.packedGroup 0 0x78039008e000c002800103a60212000c001161d001628980128007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39603 : (runProg 6 (evenMask 217) (s39603,get4 s39603 0) p39603).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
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
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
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
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3942 := (m.poolC true [44] [2, 4] 0 1 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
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
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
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
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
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
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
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
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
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
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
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
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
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
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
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
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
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
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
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
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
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
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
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
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h12 h20 h26 h28 h29 h30 h38 h43 h64 h68 h76 h80 h84 h90 h93 h102 h107 h109 h116 h117 h120 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u25 := (R u57 (R u29 (R u26 Z1242 26) 29) 57)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u61 := (R u62 (R u57 (R u29 Z3131 29) 57) 62)
  have good : Claims4 f s39603 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3878,(R Z7412 u80 80),(R u1 Z5 1)⟩,⟨(R u20 Z971 20),(R Z5273 u117 117),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u38 Z1927 38),Z6184,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨Z2839,(R Z6869 u68 68),Z2839,Z2839⟩⟩,⟨⟨Z268,Z4330,(R Z7578 u28 28),Z268⟩,⟨(R u71 Z1163 71),Z5508,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2171,Z6404,Z2171,Z2171⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6985,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4631 u109 109),(R Z7758 u28 28),(R (R Z492 u76 76) u90 90)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5766 u109 109),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R Z2321 u61 61),Z6636,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3454,Z7103,Z3454,Z3454⟩⟩,⟨⟨(R u7 Z713 7),Z4992,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u38 Z1725 38),(R Z5980 u68 68),(R u38 Z1725 38),(R u38 Z1725 38)⟩,⟨(R Z2585 u58 58),(R Z6776 u68 68),(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3708,Z7241,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4074,(R Z7455 u80 80),(R u65 Z31 65)⟩,⟨(R Z1072 u117 117),Z5302,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1986 7),Z6240,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u120 (R u116 Z2911 116) 120),(R Z6891 u28 28),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4438 u109 109),Z7614,(R u71 Z325 71)⟩,⟨(R u120 Z1212 120),(R (R Z5628 u109 109) u117 117),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u43 Z2206 43),Z6450,(R u43 Z2206 43),(R u43 Z2206 43)⟩,⟨(R u126 Z3205 126),Z7040,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u12 Z555 12),(R Z4660 u117 117),Z7798,(R u12 Z555 12)⟩,⟨(R u29 Z1568 29),Z5788,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u43 Z2402 43),(R (R Z6716 u68 68) u80 80),(R u43 Z2402 43),(R u43 Z2402 43)⟩,⟨Z3524,(R Z7134 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u12 Z764 12),(R Z5030 u109 109),(R u12 Z764 12),(R u12 Z764 12)⟩,⟨(R u43 Z1773 43),(R Z6012 u68 68),(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨(R u116 Z2642 116),(R Z6800 u68 68),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3750,Z7268,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4108 u117 117),(R Z7483 u80 80),(R u65 Z67 65)⟩,⟨Z1104,Z5447,Z1104,Z1104⟩,⟨(R u71 Z2022 71),(R Z6300 u80 80),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2955 121),Z6921,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z342 7),Z4488,Z7682,(R u7 Z342 7)⟩,⟨Z1360,(R Z5664 u109 109),Z1360,Z1360⟩,⟨(R u43 (R u12 Z2251 12) 43),Z6508,(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,⟨Z3256,Z7060,Z3256,Z3256⟩⟩,⟨⟨(R Z646 u93 93),Z4704,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1614,Z5838,Z1614,Z1614⟩,⟨Z2454,(R (R Z6738 u28 28) u68 68),Z2454,Z2454⟩,⟨Z3575,Z7167,Z3575,Z3575⟩⟩,⟨⟨(R u65 Z849 65),Z5050,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1827,(R Z6062 u28 28),Z1827,Z1827⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z6826 u68 68),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3789,(R Z7294 u80 80),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),(R Z4224 u109 109),(R Z7524 u28 28),(R u20 (R u12 Z161 12) 20)⟩,⟨Z1126,(R Z5486 u109 109),Z1126,Z1126⟩,⟨(R u57 (R u43 Z2095 43) 57),Z6354,(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨(R u57 (R u43 Z3021 43) 57),(R Z6940 u80 80),(R u57 (R u43 Z3021 43) 57),(R u57 (R u43 Z3021 43) 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4567,(R Z7737 u28 28),(R u65 Z428 65)⟩,⟨Z1384,Z5691,Z1384,Z1384⟩,⟨(R Z2289 u107 107),(R Z6554 u28 28),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3341,(R Z7078 u80 80),Z3341,Z3341⟩⟩,⟨⟨Z683,Z4931,Z683,Z683⟩,⟨(R u1 Z1672 1),(R Z5865 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2505 u80 80) u128 128),(R Z6756 u68 68),(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,⟨Z3620,(R Z7198 u80 80),Z3620,Z3620⟩⟩,⟨⟨(R Z913 u84 84),Z5240,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u116 Z1858 116),Z6124,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R Z2744 u61 61),(R Z6849 u68 68),(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3841,(R Z7355 u28 28),Z3841,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3882,(R Z7420 u80 80),(R u1 Z18 1)⟩,⟨(R (R (R u20 Z992 20) u28 28) u52 52),(R Z5287 u109 109),(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨(R u38 Z1933 38),(R Z6196 u28 28),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R Z2850 u56 56),(R Z6874 u68 68),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R Z295 u102 102),Z4343,(R Z7589 u28 28),(R Z295 u102 102)⟩,⟨(R u71 Z1171 71),Z5593,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2180,(R Z6412 u28 28),Z2180,Z2180⟩,⟨(R u116 Z3105 116),(R Z6994 u28 28),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u43 (R u12 Z503 12) 43),(R Z4642 u109 109),(R Z7765 u28 28),(R u43 (R u12 Z503 12) 43)⟩,⟨(R (R (R u29 Z1471 29) u30 30) u61 61),(R Z5770 u117 117),(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R (R u29 Z1471 29) u30 30) u61 61)⟩,⟨(R u62 (R u38 Z2356 38) 62),Z6656,(R u62 (R u38 Z2356 38) 62),(R u62 (R u38 Z2356 38) 62)⟩,⟨Z3470,Z7112,Z3470,Z3470⟩⟩,⟨⟨(R u7 Z720 7),Z4997,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1752,(R Z5988 u68 68),Z1752,Z1752⟩,⟨(R u116 Z2598 116),(R (R (R Z6783 u28 28) u68 68) u80 80),(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3715,Z7247,Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z35,Z4084,(R Z7464 u80 80),Z35⟩,⟨Z1076,(R Z5308 u117 117),Z1076,Z1076⟩,⟨(R u7 Z1993 7),(R Z6256 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u120 Z2920 120),Z6895,(R u120 Z2920 120),(R u120 Z2920 120)⟩⟩,⟨⟨(R u71 Z329 71),Z4446,(R Z7633 u28 28),(R u71 Z329 71)⟩,⟨(R u120 Z1224 120),(R Z5634 u117 117),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u43 Z2212 43),Z6464,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u126 Z3209 126),Z7044,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u12 Z564 12),Z4671,Z7812,(R u12 Z564 12)⟩,⟨Z1586,(R Z5821 u109 109),Z1586,Z1586⟩,⟨(R u43 Z2407 43),(R Z6720 u68 68),(R u43 Z2407 43),(R u43 Z2407 43)⟩,⟨Z3533,Z7145,Z3533,Z3533⟩⟩,⟨⟨(R u12 Z775 12),(R Z5035 u109 109),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1797,(R Z6020 u68 68),Z1797,Z1797⟩,⟨(R u116 Z2647 116),(R Z6806 u68 68),(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3759,Z7274,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4116,Z7497,(R u65 Z71 65)⟩,⟨Z1108,Z5452,Z1108,Z1108⟩,⟨(R u38 Z2031 38),(R (R Z6312 u28 28) u80 80),(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R u121 Z2959 121),Z6925,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z364 71),Z4495,(R Z7690 u28 28),(R u71 Z364 71)⟩,⟨Z1368,(R Z5668 u117 117),Z1368,Z1368⟩,⟨(R u12 Z2255 12),Z6518,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R Z3260 u128 128),Z7064,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R Z4714 u117 117),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨Z1633,(R Z5843 u117 117),Z1633,Z1633⟩,⟨Z2463,(R Z6742 u68 68),Z2463,Z2463⟩,⟨Z3593,(R Z7178 u28 28),Z3593,Z3593⟩⟩,⟨⟨(R u65 Z856 65),Z5209,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1836,Z6080,Z1836,Z1836⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z6833 u68 68),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,⟨Z3806,(R Z7299 u80 80),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4230,(R Z7528 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1132 7),(R Z5490 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2131 u107 107) u109 109),(R Z6362 u28 28),(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨(R u57 Z3031 57),Z6948,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u26 (R u12 Z443 12) 26),(R Z4576 u117 117),(R Z7742 u28 28),(R u26 (R u12 Z443 12) 26)⟩,⟨Z1388,Z5696,Z1388,Z1388⟩,⟨(R (R Z2293 u76 76) u107 107),Z6576,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3378,(R Z7085 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z687,Z4956,Z687,Z687⟩,⟨(R u65 Z1692 65),(R Z5956 u68 68),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2512 57),(R Z6760 u68 68),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3653,(R Z7205 u28 28),Z3653,Z3653⟩⟩,⟨⟨Z917,Z5245,Z917,Z917⟩,⟨(R u38 Z1873 38),Z6136,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u62 (R u38 Z2780 38) 62),(R Z6853 u68 68),(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩,⟨Z3860,Z7364,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3886,(R Z7438 u80 80),(R u65 Z22 65)⟩,⟨Z1023,Z5292,Z1023,Z1023⟩,⟨(R u38 Z1945 38),Z6208,(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R u120 Z2859 120),(R Z6882 u68 68),(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u7 Z314 7),Z4351,(R Z7593 u28 28),(R u7 Z314 7)⟩,⟨Z1177,Z5610,Z1177,Z1177⟩,⟨Z2187,Z6428,Z2187,Z2187⟩,⟨(R Z3120 u128 128),Z7011,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4647 u109 109),Z7778,(R (R Z543 u76 76) u107 107)⟩,⟨(R u126 Z1546 126),(R Z5775 u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u62 Z2364 62),Z6680,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3500,Z7122,Z3500,Z3500⟩⟩,⟨⟨(R u71 Z742 71),(R Z5013 u109 109),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1760 u102 102),(R Z5996 u68 68),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2611,(R (R Z6788 u68 68) u80 80),Z2611,Z2611⟩,⟨Z3721,(R Z7252 u28 28),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4094,(R Z7470 u80 80),(R u1 Z39 1)⟩,⟨Z1082,(R Z5435 u109 109),Z1082,Z1082⟩,⟨(R u71 Z2007 71),Z6270,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2940 57),Z6900,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z333 71),Z4462,(R Z7643 u28 28),(R u71 Z333 71)⟩,⟨(R u121 Z1277 121),Z5641,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u43 Z2243 43),Z6480,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3229,Z7049,Z3229,Z3229⟩⟩,⟨⟨Z599,(R Z4679 u117 117),Z7823,Z599⟩,⟨Z1598,(R Z5826 u109 109),Z1598,Z1598⟩,⟨Z2435,(R Z6727 u68 68),Z2435,Z2435⟩,⟨Z3563,Z7152,Z3563,Z3563⟩⟩,⟨⟨(R u1 Z814 1),Z5040,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1816 u107 107),(R Z6044 u80 80),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2659,(R Z6812 u68 68),Z2659,Z2659⟩,⟨Z3775,Z7279,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4196,Z7508,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1114,Z5467,Z1114,Z1114⟩,⟨(R u120 Z2064 120),(R Z6328 u80 80),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u121 Z2963 121),Z6931,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4506,Z7699,(R u1 Z392 1)⟩,⟨Z1373,(R Z5681 u109 109),Z1373,Z1373⟩,⟨Z2259,(R Z6534 u28 28),Z2259,Z2259⟩,⟨Z3320,(R Z7070 u80 80),Z3320,Z3320⟩⟩,⟨⟨Z656,(R Z4719 u117 117),Z656,Z656⟩,⟨(R Z1654 u128 128),(R Z5849 u117 117),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R Z2480 u64 64),(R Z6747 u68 68),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3610,(R Z7188 u80 80),Z3610,Z3610⟩⟩,⟨⟨(R u20 Z877 20),Z5215,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1845,Z6102,Z1845,Z1845⟩,⟨Z2729,(R (R Z6840 u28 28) u68 68),Z2729,Z2729⟩,⟨Z3824,Z7308,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4239 u117 117),Z7542,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1141 7),(R Z5495 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2160 u58 58),Z6376,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u121 Z3045 121),(R Z6961 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u26 Z459 26),Z4586,(R Z7748 u28 28),(R u26 Z459 26)⟩,⟨Z1392,Z5701,Z1392,Z1392⟩,⟨Z2304,Z6588,Z2304,Z2304⟩,⟨Z3386,Z7090,Z3386,Z3386⟩⟩,⟨⟨(R Z700 u80 80),(R Z4962 u117 117),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R u65 Z1700 65),(R Z5964 u68 68),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2542 121),(R Z6766 u68 68),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3668,(R Z7217 u28 28),Z3668,Z3668⟩⟩,⟨⟨Z943,Z5251,Z943,Z943⟩,⟨Z1885,Z6154,Z1885,Z1885⟩,⟨(R u62 (R u38 Z2792 38) 62),(R Z6859 u68 68),(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩,⟨Z3864,Z7383,Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4056,(R (R Z7447 u28 28) u80 80),(R u65 Z27 65)⟩,⟨(R u29 Z1032 29),Z5297,(R u29 Z1032 29),(R u29 Z1032 29)⟩,⟨(R u38 Z1950 38),Z6220,(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R Z2877 u117 117),Z6887,(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨(R u71 Z320 71),Z4366,Z7605,(R u71 Z320 71)⟩,⟨(R u20 Z1194 20),Z5615,(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨(R u43 Z2196 43),Z6436,(R u43 Z2196 43),(R u43 Z2196 43)⟩,⟨(R u126 Z3197 126),Z7026,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u12 Z548 12),Z4654,Z7784,(R u12 Z548 12)⟩,⟨(R u29 Z1557 29),Z5781,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u126 Z2386 126),Z6708,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3510,(R Z7130 u28 28),Z3510,Z3510⟩⟩,⟨⟨(R u71 Z749 71),(R Z5017 u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1764 u102 102),(R Z6004 u68 68),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z2632,(R Z6795 u68 68),Z2632,Z2632⟩,⟨Z3737,Z7259,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4102,(R Z7475 u80 80),(R u1 Z43 1)⟩,⟨(R Z1098 u30 30),Z5441,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u71 Z2016 71),Z6284,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2950 121),Z6911,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4482 u109 109),Z7662,(R u7 Z337 7)⟩,⟨(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),Z5646,(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58)⟩,⟨(R u43 Z2247 43),(R Z6496 u28 28),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7056,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u29 Z615 29),Z4690,Z7831,(R u29 Z615 29)⟩,⟨(R Z1603 u93 93),(R Z5831 u109 109),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R (R Z2450 u107 107) u109 109),(R Z6734 u68 68),(R (R Z2450 u107 107) u109 109),(R (R Z2450 u107 107) u109 109)⟩,⟨Z3569,Z7158,Z3569,Z3569⟩⟩,⟨⟨(R u65 Z840 65),Z5045,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1820,Z6054,Z1820,Z1820⟩,⟨(R u116 Z2695 116),(R (R Z6819 u28 28) u68 68),(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3782,Z7287,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4215,Z7517,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1121,Z5472,Z1121,Z1121⟩,⟨(R Z2078 u102 102),(R Z6340 u80 80),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z6936 u28 28) u80 80),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4559 u109 109),Z7717,(R u65 Z421 65)⟩,⟨Z1377,(R Z5686 u109 109),Z1377,Z1377⟩,⟨Z2279,(R Z6546 u28 28),Z2279,Z2279⟩,⟨Z3328,(R Z7074 u80 80),Z3328,Z3328⟩⟩,⟨⟨Z667,Z4925,Z667,Z667⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z5858 u117 117),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨Z2491,(R Z6751 u68 68),Z2491,Z2491⟩,⟨Z3615,(R (R Z7192 u28 28) u80 80),Z3615,Z3615⟩⟩,⟨⟨Z897,Z5220,Z897,Z897⟩,⟨(R u116 Z1850 116),(R Z6112 u80 80),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2738,(R (R Z6844 u28 28) u68 68),Z2738,Z2738⟩,⟨Z3835,Z7326,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u38 Z263 38),Z4251,Z7557,(R u38 Z263 38)⟩,⟨(R u7 Z1148 7),Z5501,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2164,Z6386,Z2164,Z2164⟩,⟨(R u121 Z3057 121),Z6975,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4626 u109 109),(R Z7753 u28 28),(R Z488 u76 76)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5761 u109 109),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2316 u61 61),Z6610,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3437,Z7096,Z3437,Z3437⟩⟩,⟨⟨(R Z704 u80 80),Z4985,(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1706,(R (R Z5972 u68 68) u80 80),Z1706,Z1706⟩,⟨Z2560,(R Z6772 u68 68),Z2560,Z2560⟩,⟨Z3689,Z7224,Z3689,Z3689⟩⟩,⟨⟨(R Z966 u84 84),Z5256,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R (R Z1922 u102 102) u109 109) u117 117),(R Z6176 u80 80),(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R (R Z1922 u102 102) u109 109) u117 117)⟩,⟨Z2825,(R Z6864 u68 68),Z2825,Z2825⟩,⟨Z3874,(R Z7398 u80 80),Z3874,Z3874⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3879,(R (R Z7413 u28 28) u80 80),(R u1 Z15 1)⟩,⟨(R u20 Z973 20),Z5275,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u38 Z1928 38),Z6188,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨Z2842,(R Z6870 u68 68),Z2842,Z2842⟩⟩,⟨⟨Z287,Z4332,Z7581,Z287⟩,⟨(R u71 Z1165 71),Z5588,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2173,Z6406,Z2173,Z2173⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6986,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z493,(R (R Z4634 u109 109) u117 117),(R Z7759 u28 28),Z493⟩,⟨(R u29 Z1461 29),(R Z5767 u109 109),(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨Z2348,Z6638,Z2348,Z2348⟩,⟨Z3456,Z7104,Z3456,Z3456⟩⟩,⟨⟨(R u7 Z714 7),(R Z4994 u109 109),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1726,(R Z5982 u68 68),Z1726,Z1726⟩,⟨(R (R Z2586 u52 52) u58 58),(R (R Z6779 u68 68) u80 80),(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩,⟨Z3710,Z7242,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4076,(R Z7457 u80 80),(R u65 Z32 65)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5303 u117 117),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u7 Z1987 7),Z6244,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u120 Z2914 120),Z6892,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4439 u109 109),Z7615,(R u71 Z326 71)⟩,⟨(R u120 Z1217 120),(R Z5630 u109 109),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u43 Z2207 43),Z6452,(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨(R u126 Z3206 126),Z7041,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u12 Z557 12),Z4666,Z7799,(R u12 Z557 12)⟩,⟨Z1578,(R Z5817 u109 109),Z1578,Z1578⟩,⟨Z2403,(R Z6717 u68 68),Z2403,Z2403⟩,⟨Z3525,Z7139,Z3525,Z3525⟩⟩,⟨⟨(R u12 Z770 12),(R Z5031 u109 109),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R u43 Z1779 43),(R Z6014 u68 68),(R u43 Z1779 43),(R u43 Z1779 43)⟩,⟨(R u116 Z2643 116),(R Z6801 u68 68),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3754,Z7269,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4113,(R Z7485 u80 80),(R u65 Z68 65)⟩,⟨Z1105,Z5448,Z1105,Z1105⟩,⟨(R u71 Z2023 71),(R Z6304 u80 80),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2956 121),(R Z6922 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z343 7),Z4490,Z7684,(R u7 Z343 7)⟩,⟨(R (R Z1363 u25 25) u28 28),Z5665,(R (R Z1363 u25 25) u28 28),(R (R Z1363 u25 25) u28 28)⟩,⟨(R u43 (R u12 Z2252 12) 43),Z6512,(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,⟨Z3257,Z7061,Z3257,Z3257⟩⟩,⟨⟨(R Z647 u109 109),Z4706,(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5839 u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2456,(R Z6739 u68 68),Z2456,Z2456⟩,⟨Z3579,Z7169,Z3579,Z3579⟩⟩,⟨⟨(R u65 Z851 65),(R Z5052 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1829,Z6068,Z1829,Z1829⟩,⟨(R u120 (R u116 Z2704 116) 120),(R (R Z6829 u28 28) u68 68),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,⟨Z3801,(R Z7295 u80 80),Z3801,Z3801⟩⟩⟩,⟨⟨⟨Z194,Z4226,(R Z7525 u28 28),Z194⟩,⟨Z1127,(R Z5487 u109 109),Z1127,Z1127⟩,⟨(R u57 (R u43 Z2097 43) 57),Z6356,(R u57 (R u43 Z2097 43) 57),(R u57 (R u43 Z2097 43) 57)⟩,⟨(R u57 Z3022 57),(R Z6942 u80 80),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4570,(R Z7738 u28 28),(R u65 Z430 65)⟩,⟨Z1385,Z5692,Z1385,Z1385⟩,⟨(R (R Z2290 u76 76) u107 107),(R Z6560 u28 28),(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3372,(R Z7079 u80 80),Z3372,Z3372⟩⟩,⟨⟨Z684,(R Z4933 u117 117),Z684,Z684⟩,⟨(R u1 Z1677 1),Z5868,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R (R Z2506 u80 80) u128 128),(R Z6757 u68 68),(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,⟨Z3644,(R Z7199 u80 80),Z3644,Z3644⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5241,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u116 Z1861 116),Z6128,(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨(R Z2745 u61 61),(R Z6850 u68 68),(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3854,(R Z7356 u28 28),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3883,(R (R Z7424 u28 28) u80 80),(R u65 Z19 65)⟩,⟨(R (R (R u20 Z994 20) u28 28) u52 52),(R (R Z5288 u109 109) u117 117),(R (R (R u20 Z994 20) u28 28) u52 52),(R (R (R u20 Z994 20) u28 28) u52 52)⟩,⟨(R u38 Z1934 38),Z6200,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u120 Z2856 120),(R Z6875 u68 68),(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R Z296 u102 102),Z4344,(R Z7590 u28 28),(R Z296 u102 102)⟩,⟨(R u71 Z1172 71),(R Z5594 u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2183,Z6416,Z2183,Z2183⟩,⟨(R u116 Z3106 116),(R Z6995 u28 28),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z531,(R Z4643 u109 109),(R Z7767 u28 28),Z531⟩,⟨(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),Z5772,(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61)⟩,⟨(R u62 Z2358 62),Z6664,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3471,Z7113,Z3471,Z3471⟩⟩,⟨⟨(R u7 Z722 7),(R Z4998 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1753,(R (R Z5990 u28 28) u68 68),Z1753,Z1753⟩,⟨(R u116 Z2599 116),(R (R Z6785 u68 68) u80 80),(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3716,(R Z7248 u28 28),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4090 u109 109),(R Z7465 u80 80),(R u1 Z36 1)⟩,⟨Z1077,(R Z5309 u117 117),Z1077,Z1077⟩,⟨(R u7 Z1995 7),Z6260,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u120 (R u116 Z2923 116) 120),Z6896,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨(R u71 Z330 71),Z4450,Z7636,(R u71 Z330 71)⟩,⟨(R u120 Z1228 120),Z5636,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u43 Z2213 43),Z6468,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R (R u126 Z3210 126) u128 128),Z7046,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),Z4672,Z7814,(R (R u12 Z569 12) u28 28)⟩,⟨Z1588,(R Z5822 u109 109),Z1588,Z1588⟩,⟨(R u43 Z2412 43),(R Z6724 u68 68),(R u43 Z2412 43),(R u43 Z2412 43)⟩,⟨Z3534,Z7146,Z3534,Z3534⟩⟩,⟨⟨(R u12 Z777 12),Z5036,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R Z1813 u107 107),(R Z6028 u68 68),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u116 Z2649 116),(R (R Z6808 u28 28) u68 68),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3760,Z7275,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z4118,Z7498,(R Z87 u68 68)⟩,⟨Z1110,Z5453,Z1110,Z1110⟩,⟨(R u38 Z2041 38),(R Z6316 u80 80),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u121 Z2960 121),Z6926,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4498 u117 117),(R Z7691 u28 28),(R u71 Z370 71)⟩,⟨Z1369,Z5670,Z1369,Z1369⟩,⟨Z2256,Z6522,Z2256,Z2256⟩,⟨(R Z3261 u128 128),Z7065,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z652,(R Z4715 u117 117),Z652,Z652⟩,⟨Z1634,Z5845,Z1634,Z1634⟩,⟨(R Z2475 u64 64),(R Z6743 u68 68),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3594,Z7181,Z3594,Z3594⟩⟩,⟨⟨Z859,Z5210,Z859,Z859⟩,⟨(R Z1839 u52 52),Z6082,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2722,(R Z6834 u68 68),Z2722,Z2722⟩,⟨Z3808,(R Z7300 u80 80),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4231,(R Z7530 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1135 7),Z5492,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2136,Z6368,Z2136,Z2136⟩,⟨(R u57 (R u43 Z3032 43) 57),Z6951,(R u57 (R u43 Z3032 43) 57),(R u57 (R u43 Z3032 43) 57)⟩⟩,⟨⟨(R u26 (R u12 Z452 12) 26),Z4582,(R Z7743 u28 28),(R u26 (R u12 Z452 12) 26)⟩,⟨Z1389,Z5697,Z1389,Z1389⟩,⟨(R Z2294 u76 76),Z6580,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3382,Z7087,Z3382,Z3382⟩⟩,⟨⟨Z695,(R Z4958 u109 109),Z695,Z695⟩,⟨(R u65 Z1694 65),(R Z5958 u68 68),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2518 57),(R Z6761 u68 68),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3656,Z7209,Z3656,Z3656⟩⟩,⟨⟨(R u20 Z921 20),Z5246,(R u20 Z921 20),(R u20 Z921 20)⟩,⟨(R u38 Z1876 38),Z6144,(R u38 Z1876 38),(R u38 Z1876 38)⟩,⟨(R u62 Z2781 62),(R Z6856 u68 68),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3861,Z7372,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3942 u109 109),(R Z7440 u80 80),(R u65 Z23 65)⟩,⟨Z1024,Z5293,Z1024,Z1024⟩,⟨(R u38 Z1946 38),Z6212,(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨(R u120 Z2860 120),Z6884,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4354 u117 117),(R Z7594 u28 28),(R u7 Z317 7)⟩,⟨Z1182,Z5611,Z1182,Z1182⟩,⟨Z2188,Z6430,Z2188,Z2188⟩,⟨(R u126 (R u121 Z3151 121) 126),Z7012,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z4648 u109 109),Z7779,(R (R Z544 u76 76) u107 107)⟩,⟨(R (R Z1547 u90 90) u93 93),Z5777,(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨(R u62 (R u38 Z2365 38) 62),Z6688,(R u62 (R u38 Z2365 38) 62),(R u62 (R u38 Z2365 38) 62)⟩,⟨Z3501,Z7124,Z3501,Z3501⟩⟩,⟨⟨(R u71 Z745 71),Z5014,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1761 u102 102),(R Z5998 u68 68),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2613,(R (R Z6789 u68 68) u80 80),Z2613,Z2613⟩,⟨Z3722,(R Z7253 u28 28),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4095,(R Z7471 u80 80),(R u1 Z40 1)⟩,⟨Z1086,Z5437,Z1086,Z1086⟩,⟨(R u71 Z2010 71),Z6272,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2945 57),Z6901,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z334,Z4466,(R Z7645 u28 28),Z334⟩,⟨(R (R Z1282 u90 90) u93 93),Z5642,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u43 Z2244 43),Z6484,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3230,Z7050,Z3230,Z3230⟩⟩,⟨⟨(R u29 Z605 29),Z4686,Z7824,(R u29 Z605 29)⟩,⟨(R Z1600 u93 93),(R Z5827 u109 109),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2437,(R Z6731 u68 68),Z2437,Z2437⟩,⟨Z3564,Z7153,Z3564,Z3564⟩⟩,⟨⟨(R u1 Z817 1),Z5041,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1817 u107 107),Z6046,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2665,(R Z6813 u68 68),Z2665,Z2665⟩,⟨Z3776,Z7280,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4203,(R Z7512 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1116,Z5468,Z1116,Z1116⟩,⟨(R u120 Z2073 120),(R Z6332 u80 80),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u121 Z2964 121),(R Z6932 u80 80),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4508,Z7705,(R u1 Z398 1)⟩,⟨Z1374,(R Z5682 u109 109),Z1374,Z1374⟩,⟨(R u12 Z2260 12),(R Z6536 u28 28),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3321,(R Z7071 u80 80),Z3321,Z3321⟩⟩,⟨⟨Z657,Z4730,Z657,Z657⟩,⟨(R (R Z1655 u80 80) u128 128),Z5852,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨Z2481,(R Z6748 u68 68),Z2481,Z2481⟩,⟨Z3611,(R Z7189 u80 80),Z3611,Z3611⟩⟩,⟨⟨(R u26 (R u20 Z879 20) 26),Z5216,(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,⟨Z1846,Z6104,Z1846,Z1846⟩,⟨Z2731,(R (R Z6841 u28 28) u68 68),Z2731,Z2731⟩,⟨Z3825,Z7309,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4240 u117 117),Z7547,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1143 7),Z5497,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2161 u58 58),Z6380,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R u121 Z3046 121),Z6965,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z473,Z4587,(R Z7749 u28 28),Z473⟩,⟨Z1393,(R Z5703 u117 117),Z1393,Z1393⟩,⟨Z2306,Z6592,Z2306,Z2306⟩,⟨Z3388,Z7091,Z3388,Z3388⟩⟩,⟨⟨(R Z701 u80 80),Z4979,(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R u65 Z1701 65),(R Z5966 u68 68),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2547 121),(R Z6767 u68 68),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3674,Z7220,Z3674,Z3674⟩⟩,⟨⟨Z954,Z5252,Z954,Z954⟩,⟨Z1897,Z6160,Z1897,Z1897⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z6860 u68 68),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z3866,Z7384,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4062,(R (R Z7448 u28 28) u80 80),(R u65 Z28 65)⟩,⟨(R u29 Z1038 29),Z5298,(R u29 Z1038 29),(R u29 Z1038 29)⟩,⟨Z1977,Z6224,Z1977,Z1977⟩,⟨(R u120 (R u116 Z2905 116) 120),Z6888,(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩⟩,⟨⟨(R u71 Z321 71),Z4422,Z7607,(R u71 Z321 71)⟩,⟨(R u20 Z1199 20),(R Z5625 u109 109),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R u43 Z2198 43),Z6438,(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨(R u126 Z3198 126),Z7037,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u12 Z550 12),Z4655,Z7787,(R u12 Z550 12)⟩,⟨Z1560,Z5782,Z1560,Z1560⟩,⟨(R u126 Z2390 126),(R Z6713 u68 68),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3512,(R Z7131 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R u71 Z751 71),Z5019,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1765,(R Z6006 u68 68),Z1765,Z1765⟩,⟨(R Z2634 u52 52),(R (R Z6796 u28 28) u68 68),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3738,Z7261,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4103,(R Z7476 u80 80),(R u1 Z44 1)⟩,⟨(R Z1101 u30 30),Z5442,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u71 Z2018 71),Z6292,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2951 121),Z6918,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4483 u109 109),Z7673,(R u7 Z339 7)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z5648 u117 117),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u43 Z2248 43),Z6500,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7057,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u29 Z618 29),(R Z4695 u117 117),Z7843,(R u29 Z618 29)⟩,⟨Z1604,(R (R Z5833 u109 109) u117 117),Z1604,Z1604⟩,⟨(R Z2451 u109 109),(R Z6735 u68 68),(R Z2451 u109 109),(R Z2451 u109 109)⟩,⟨Z3570,Z7159,Z3570,Z3570⟩⟩,⟨⟨(R u65 Z843 65),Z5046,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1822,Z6056,Z1822,Z1822⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z6821 u68 68),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3783,Z7289,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4216,Z7518,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1123,(R Z5481 u109 109),Z1123,Z1123⟩,⟨Z2083,(R Z6348 u80 80),Z2083,Z2083⟩,⟨Z3018,(R Z6937 u80 80),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z422 65),(R Z4560 u109 109),Z7727,(R u65 Z422 65)⟩,⟨Z1378,Z5687,Z1378,Z1378⟩,⟨Z2280,(R Z6548 u28 28),Z2280,Z2280⟩,⟨Z3333,(R Z7075 u80 80),Z3333,Z3333⟩⟩,⟨⟨(R Z675 u30 30),Z4927,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1659,(R Z5859 u117 117),Z1659,Z1659⟩,⟨(R Z2501 u128 128),(R Z6753 u68 68),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3616,(R Z7195 u80 80),Z3616,Z3616⟩⟩,⟨⟨Z909,Z5221,Z909,Z909⟩,⟨(R u116 Z1852 116),Z6114,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R Z2740 u61 61),(R (R Z6845 u28 28) u68 68),(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3837,Z7337,Z3837,Z3837⟩⟩⟩,⟨⟨⟨Z264,Z4252,Z7561,Z264⟩,⟨(R u7 Z1149 7),Z5502,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2166,Z6390,Z2166,Z2166⟩,⟨(R u121 Z3059 121),Z6976,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4627 u109 109),(R Z7754 u28 28),(R (R Z489 u76 76) u90 90)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5762 u109 109),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R Z2318 u61 61),Z6614,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3441,(R Z7097 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z705,Z4986,Z705,Z705⟩,⟨Z1712,(R Z5974 u68 68),Z1712,Z1712⟩,⟨(R (R Z2581 u52 52) u58 58),(R Z6773 u68 68),(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,⟨Z3691,(R Z7228 u28 28),Z3691,Z3691⟩⟩,⟨⟨(R Z967 u84 84),Z5257,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R Z1923 u109 109) u117 117),Z6178,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨Z2836,(R Z6865 u68 68),Z2836,Z2836⟩,⟨Z3875,(R Z7400 u80 80),Z3875,Z3875⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3880,(R Z7417 u80 80),(R u1 Z16 1)⟩,⟨(R u20 Z976 20),(R Z5285 u109 109),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u38 Z1930 38),Z6192,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R Z2848 u56 56),(R Z6871 u68 68),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z290,(R Z4338 u109 109),Z7584,Z290⟩,⟨(R u71 Z1167 71),Z5591,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2175,Z6408,Z2175,Z2175⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6988,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u43 (R u12 Z497 12) 43),(R (R Z4635 u109 109) u117 117),(R Z7760 u28 28),(R u43 (R u12 Z497 12) 43)⟩,⟨(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),Z5768,(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61)⟩,⟨(R u62 Z2351 62),Z6644,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3458,Z7107,Z3458,Z3458⟩⟩,⟨⟨(R u7 Z716 7),Z4995,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u38 Z1729 38),(R Z5984 u68 68),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u116 Z2589 116),(R (R Z6780 u68 68) u80 80),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3712,Z7244,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4082,(R Z7461 u80 80),(R u65 Z33 65)⟩,⟨(R (R Z1074 u93 93) u117 117),Z5305,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u7 Z1990 7),Z6248,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u120 (R u116 Z2916 116) 120),Z6893,(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4440 u109 109),Z7623,(R u71 Z327 71)⟩,⟨Z1222,(R Z5631 u109 109),Z1222,Z1222⟩,⟨(R u43 Z2209 43),(R Z6456 u28 28),(R u43 Z2209 43),(R u43 Z2209 43)⟩,⟨(R u126 Z3207 126),Z7042,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u12 Z559 12),Z4667,Z7804,(R u12 Z559 12)⟩,⟨Z1584,(R Z5818 u109 109),Z1584,Z1584⟩,⟨Z2404,(R Z6718 u68 68),Z2404,Z2404⟩,⟨Z3527,Z7141,Z3527,Z3527⟩⟩,⟨⟨(R u12 Z771 12),(R (R Z5032 u109 109) u117 117),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R u43 Z1782 43),(R Z6016 u68 68),(R u43 Z1782 43),(R u43 Z1782 43)⟩,⟨(R u116 Z2645 116),(R Z6802 u68 68),(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3756,Z7271,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4114,(R Z7491 u28 28),(R u65 Z69 65)⟩,⟨Z1106,Z5449,Z1106,Z1106⟩,⟨Z2024,(R Z6308 u80 80),Z2024,Z2024⟩,⟨(R u121 Z2957 121),Z6923,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4492,(R Z7688 u28 28),(R u7 Z344 7)⟩,⟨(R (R Z1364 u25 25) u28 28),Z5666,(R (R Z1364 u25 25) u28 28),(R (R Z1364 u25 25) u28 28)⟩,⟨Z2253,Z6514,Z2253,Z2253⟩,⟨(R Z3258 u128 128),Z7062,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),Z4707,(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5841,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2459,(R Z6740 u68 68),Z2459,Z2459⟩,⟨Z3589,(R Z7173 u80 80),Z3589,Z3589⟩⟩,⟨⟨(R u65 Z853 65),(R Z5053 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1831,Z6070,Z1831,Z1831⟩,⟨(R u116 Z2706 116),(R Z6831 u68 68),(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨Z3803,(R (R Z7297 u28 28) u80 80),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4227,(R Z7526 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1128,Z5488,Z1128,Z1128⟩,⟨(R u121 Z2117 121),Z6358,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3029 57),Z6946,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4571,(R Z7740 u28 28),(R u65 Z431 65)⟩,⟨Z1386,Z5693,Z1386,Z1386⟩,⟨(R (R Z2291 u76 76) u107 107),(R Z6568 u28 28),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3373,Z7082,Z3373,Z3373⟩⟩,⟨⟨Z685,Z4935,Z685,Z685⟩,⟨(R u1 Z1678 1),(R Z5871 u117 117),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2507,(R Z6758 u68 68),Z2507,Z2507⟩,⟨Z3645,Z7202,Z3645,Z3645⟩⟩,⟨⟨(R Z915 u90 90),Z5242,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1866 u68 68),(R Z6130 u28 28),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨Z2772,(R Z6851 u68 68),Z2772,Z2772⟩,⟨Z3858,(R Z7357 u28 28),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3884,(R Z7428 u80 80),(R u65 Z20 65)⟩,⟨(R (R (R u20 Z995 20) u28 28) u52 52),(R Z5290 u109 109),(R (R (R u20 Z995 20) u28 28) u52 52),(R (R (R u20 Z995 20) u28 28) u52 52)⟩,⟨(R u38 Z1936 38),Z6202,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u120 Z2857 120),(R Z6878 u68 68),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R Z297 u102 102),Z4346,(R Z7591 u28 28),(R Z297 u102 102)⟩,⟨(R u71 Z1174 71),Z5596,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2185,Z6422,Z2185,Z2185⟩,⟨Z3107,(R Z6996 u28 28),Z3107,Z3107⟩⟩,⟨⟨(R Z540 u76 76),(R Z4644 u109 109),Z7769,(R Z540 u76 76)⟩,⟨(R u126 Z1541 126),Z5773,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u62 Z2360 62),Z6672,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3472,Z7114,Z3472,Z3472⟩⟩,⟨⟨(R u7 Z723 7),Z5000,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1758,(R (R Z5992 u28 28) u68 68),Z1758,Z1758⟩,⟨(R u116 Z2602 116),(R (R Z6786 u68 68) u80 80),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3718,(R Z7250 u28 28),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4091 u109 109),(R Z7468 u80 80),(R u1 Z37 1)⟩,⟨Z1079,Z5312,Z1079,Z1079⟩,⟨(R u7 Z1996 7),Z6264,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R u120 Z2928 120) u128 128),Z6897,(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩⟩,⟨⟨(R u71 Z331 71),Z4451,Z7637,(R u71 Z331 71)⟩,⟨(R Z1229 u84 84),Z5638,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u43 Z2214 43),Z6472,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3211,Z7047,Z3211,Z3211⟩⟩,⟨⟨(R (R u12 Z570 12) u28 28),Z4674,Z7819,(R (R u12 Z570 12) u28 28)⟩,⟨Z1589,(R Z5823 u109 109),Z1589,Z1589⟩,⟨(R u43 Z2413 43),(R Z6725 u68 68),(R u43 Z2413 43),(R u43 Z2413 43)⟩,⟨Z3546,Z7147,Z3546,Z3546⟩⟩,⟨⟨Z782,Z5037,Z782,Z782⟩,⟨Z1814,Z6036,Z1814,Z1814⟩,⟨Z2655,(R Z6810 u68 68),Z2655,Z2655⟩,⟨Z3762,Z7277,Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z88,Z4120,Z7504,Z88⟩,⟨Z1112,(R Z5465 u109 109),Z1112,Z1112⟩,⟨(R Z2055 u56 56),(R Z6324 u80 80),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z2961 121),Z6928,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R Z386 u68 68) u80 80),(R Z4499 u117 117),(R Z7693 u28 28),(R (R Z386 u68 68) u80 80)⟩,⟨Z1370,Z5671,Z1370,Z1370⟩,⟨(R u12 Z2257 12),Z6524,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3318,(R Z7068 u80 80),Z3318,Z3318⟩⟩,⟨⟨Z653,(R Z4716 u117 117),Z653,Z653⟩,⟨Z1637,Z5846,Z1637,Z1637⟩,⟨(R Z2477 u64 64),(R Z6744 u68 68),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3595,Z7182,Z3595,Z3595⟩⟩,⟨⟨Z864,Z5212,Z864,Z864⟩,⟨(R Z1842 u52 52),Z6084,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨Z2723,(R Z6835 u68 68),Z2723,Z2723⟩,⟨Z3809,(R Z7301 u80 80),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4235,Z7535,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1137 7),Z5493,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2157 u58 58),Z6370,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R u57 Z3033 57),Z6953,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u12 Z453 12),Z4583,(R Z7744 u28 28),(R u12 Z453 12)⟩,⟨Z1390,(R Z5698 u117 117),Z1390,Z1390⟩,⟨Z2297,Z6584,Z2297,Z2297⟩,⟨Z3384,Z7088,Z3384,Z3384⟩⟩,⟨⟨Z696,Z4959,Z696,Z696⟩,⟨(R u65 Z1695 65),(R Z5960 u68 68),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2535 121),(R Z6763 u68 68),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3658,Z7211,Z3658,Z3658⟩⟩,⟨⟨(R u20 Z924 20),Z5248,(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R u38 Z1877 38),Z6148,(R u38 Z1877 38),(R u38 Z1877 38)⟩,⟨(R u62 (R u38 Z2789 38) 62),(R Z6857 u68 68),(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩,⟨Z3862,Z7377,Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3967,(R (R Z7445 u28 28) u80 80),(R u65 Z25 65)⟩,⟨(R u29 Z1025 29),(R Z5294 u117 117),(R u29 Z1025 29),(R u29 Z1025 29)⟩,⟨(R u38 Z1948 38),Z6216,(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨Z2868,Z6885,Z2868,Z2868⟩⟩,⟨⟨(R u71 Z318 71),(R Z4356 u117 117),(R Z7596 u28 28),(R u71 Z318 71)⟩,⟨(R u20 Z1183 20),Z5612,(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R u43 Z2191 43),Z6432,(R u43 Z2191 43),(R u43 Z2191 43)⟩,⟨(R u62 Z3191 62),Z7016,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R Z545 u107 107),Z4650,Z7781,(R Z545 u107 107)⟩,⟨Z1553,Z5778,Z1553,Z1553⟩,⟨(R u62 Z2367 62),Z6690,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3505,Z7125,Z3505,Z3505⟩⟩,⟨⟨(R u71 Z746 71),Z5015,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1762,(R Z6000 u68 68),Z1762,Z1762⟩,⟨Z2625,(R (R Z6790 u68 68) u80 80),Z2625,Z2625⟩,⟨Z3733,(R Z7254 u28 28),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4096,(R Z7473 u80 80),(R u1 Z41 1)⟩,⟨Z1088,Z5438,Z1088,Z1088⟩,⟨(R u71 Z2012 71),Z6276,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),(R Z6902 u80 80),(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z335 7),Z4474,(R Z7646 u28 28),(R u7 Z335 7)⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R Z5643 u117 117),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨(R u43 Z2245 43),Z6492,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3231,Z7054,Z3231,Z3231⟩⟩,⟨⟨Z606,Z4687,Z7827,Z606⟩,⟨(R Z1601 u93 93),(R (R Z5828 u109 109) u117 117),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨(R (R Z2448 u107 107) u109 109),(R Z6732 u68 68),(R (R Z2448 u107 107) u109 109),(R (R Z2448 u107 107) u109 109)⟩,⟨Z3566,Z7154,Z3566,Z3566⟩⟩,⟨⟨(R u1 Z823 1),Z5042,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1818,Z6048,Z1818,Z1818⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z6814 u68 68),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3778,Z7282,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4206,Z7515,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1118,(R Z5469 u117 117),Z1118,Z1118⟩,⟨(R u120 Z2075 120),(R Z6334 u80 80),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6933 u80 80),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z415 65),Z4510,Z7708,(R u65 Z415 65)⟩,⟨Z1375,(R (R Z5683 u109 109) u117 117),Z1375,Z1375⟩,⟨(R u12 Z2261 12),(R Z6538 u28 28),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3322,(R (R Z7072 u28 28) u80 80),Z3322,Z3322⟩⟩,⟨⟨Z661,Z4731,Z661,Z661⟩,⟨(R (R Z1656 u80 80) u128 128),Z5855,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨Z2482,(R (R Z6749 u68 68) u80 80),Z2482,Z2482⟩,⟨Z3613,(R Z7190 u80 80),Z3613,Z3613⟩⟩,⟨⟨(R u26 Z881 26),Z5217,(R u26 Z881 26),(R u26 Z881 26)⟩,⟨(R u116 Z1847 116),Z6108,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2732,(R (R Z6842 u28 28) u68 68),Z2732,Z2732⟩,⟨Z3830,Z7316,Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z247,Z4248,Z7548,Z247⟩,⟨(R u7 Z1145 7),Z5498,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2162 u58 58),Z6382,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u121 Z3048 121),Z6966,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z484,(R Z4623 u109 109),(R Z7750 u28 28),Z484⟩,⟨Z1427,(R Z5704 u117 117),Z1427,Z1427⟩,⟨Z2310,Z6600,Z2310,Z2310⟩,⟨Z3390,Z7092,Z3390,Z3390⟩⟩,⟨⟨(R Z702 u80 80),Z4981,(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R u65 Z1703 65),(R Z5968 u68 68),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2548 121),(R (R Z6769 u28 28) u68 68),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3675,Z7221,Z3675,Z3675⟩⟩,⟨⟨Z958,Z5253,Z958,Z958⟩,⟨(R (R Z1919 u102 102) u109 109),Z6168,(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z6862 u68 68),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨Z3868,Z7385,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4064,(R (R Z7449 u28 28) u80 80),(R u65 Z29 65)⟩,⟨Z1046,(R Z5299 u117 117),Z1046,Z1046⟩,⟨(R u7 Z1981 7),Z6232,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u120 Z2908 120),Z6889,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u71 Z322 71),Z4430,Z7608,(R u71 Z322 71)⟩,⟨(R Z1206 u56 56),(R Z5626 u109 109),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u43 Z2200 43),Z6440,(R u43 Z2200 43),(R u43 Z2200 43)⟩,⟨(R u126 Z3199 126),(R Z7038 u80 80),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u12 Z551 12),(R Z4658 u117 117),Z7791,(R u12 Z551 12)⟩,⟨(R u29 Z1564 29),(R Z5784 u117 117),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u126 Z2393 126),(R Z6714 u68 68),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3519,(R Z7132 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R Z754 u80 80),Z5020,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u43 Z1767 43),(R Z6008 u68 68),(R u43 Z1767 43),(R u43 Z1767 43)⟩,⟨(R Z2635 u52 52),(R Z6798 u68 68),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3739,Z7265,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4104,(R Z7478 u80 80),(R u1 Z45 1)⟩,⟨(R Z1102 u30 30),Z5444,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u71 Z2019 71),(R Z6294 u80 80),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2953 121),Z6919,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4484 u109 109),Z7674,(R u7 Z340 7)⟩,⟨Z1341,(R Z5649 u117 117),Z1341,Z1341⟩,⟨(R u43 (R u12 Z2249 12) 43),Z6502,(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7058 u28 28),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z621,Z4702,Z7845,Z621⟩,⟨(R Z1605 u93 93),(R (R Z5834 u109 109) u117 117),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R Z2452 u107 107),(R Z6736 u68 68),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3572,Z7160,Z3572,Z3572⟩⟩,⟨⟨(R u65 Z845 65),(R Z5047 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1823,Z6058,Z1823,Z1823⟩,⟨(R u120 (R u116 Z2698 116) 120),(R Z6823 u68 68),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,⟨Z3786,Z7291,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z155 12) 20),(R Z4221 u109 109),(R Z7522 u28 28),(R u20 (R u12 Z155 12) 20)⟩,⟨Z1124,(R Z5482 u109 109),Z1124,Z1124⟩,⟨(R u57 (R u43 Z2086 43) 57),Z6350,(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨(R u57 Z3019 57),(R Z6938 u80 80),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4562,Z7729,(R u65 Z424 65)⟩,⟨Z1379,Z5688,Z1379,Z1379⟩,⟨Z2282,(R Z6550 u28 28),Z2282,Z2282⟩,⟨Z3337,(R Z7076 u80 80),Z3337,Z3337⟩⟩,⟨⟨(R Z676 u30 30),(R Z4929 u109 109),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u1 Z1663 1),Z5862,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2503 u80 80) u128 128),(R (R Z6754 u28 28) u68 68),(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3618,(R Z7196 u80 80),Z3618,Z3618⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5235,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1855,Z6116,Z1855,Z1855⟩,⟨(R Z2741 u61 61),(R (R Z6847 u28 28) u68 68),(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3839,Z7347,Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u38 Z266 38),Z4318,(R Z7568 u28 28),(R u38 Z266 38)⟩,⟨(R u71 Z1158 71),(R Z5504 u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2167,Z6392,Z2167,Z2167⟩,⟨(R Z3069 u107 107),Z6978,(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4628 u109 109),(R Z7755 u28 28),(R (R Z490 u76 76) u90 90)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5763 u109 109),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R Z2319 u61 61),Z6632,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3443,Z7101,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z707 7),(R Z4987 u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u38 Z1723 38),(R Z5976 u68 68),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R (R Z2582 u52 52) u58 58),(R Z6774 u68 68),(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,⟨Z3696,Z7232,Z3696,Z3696⟩⟩,⟨⟨(R Z968 u84 84),(R Z5269 u109 109),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u38 Z1925 38),Z6180,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨Z2837,(R Z6866 u68 68),Z2837,Z2837⟩,⟨Z3876,(R Z7405 u80 80),Z3876,Z3876⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3881,(R Z7419 u80 80),(R u1 Z17 1)⟩,⟨(R u20 Z982 20),(R Z5286 u109 109),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u38 Z1931 38),(R Z6194 u28 28),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R Z2849 u56 56),(R Z6873 u68 68),(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨Z294,(R Z4340 u109 109),(R Z7588 u28 28),Z294⟩,⟨(R u71 Z1169 71),Z5592,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2177,(R Z6410 u28 28),Z2177,Z2177⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z6993 u28 28),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u43 (R u12 Z500 12) 43),(R (R Z4636 u109 109) u117 117),(R Z7763 u28 28),(R u43 (R u12 Z500 12) 43)⟩,⟨(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),Z5769,(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61)⟩,⟨(R u62 Z2354 62),Z6652,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3469,Z7109,Z3469,Z3469⟩⟩,⟨⟨(R u7 Z719 7),Z4996,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1746,(R Z5986 u68 68),Z1746,Z1746⟩,⟨(R u116 Z2590 116),(R (R Z6782 u68 68) u80 80),(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3713,Z7245,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4083,(R Z7463 u80 80),(R u65 Z34 65)⟩,⟨(R (R Z1075 u93 93) u117 117),Z5306,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u7 Z1992 7),Z6252,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u120 (R u116 Z2917 116) 120),Z6894,(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩⟩,⟨⟨(R u71 Z328 71),Z4443,Z7627,(R u71 Z328 71)⟩,⟨(R u120 Z1223 120),Z5632,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u43 Z2210 43),Z6460,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u126 Z3208 126),(R Z7043 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u12 Z561 12),Z4670,Z7808,(R u12 Z561 12)⟩,⟨Z1585,(R (R Z5819 u109 109) u117 117),Z1585,Z1585⟩,⟨(R u43 Z2406 43),(R Z6719 u68 68),(R u43 Z2406 43),(R u43 Z2406 43)⟩,⟨Z3531,Z7142,Z3531,Z3531⟩⟩,⟨⟨Z774,(R Z5034 u109 109),Z774,Z774⟩,⟨Z1788,(R Z6018 u68 68),Z1788,Z1788⟩,⟨(R u116 Z2646 116),(R Z6803 u68 68),(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3758,Z7273,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4115,Z7494,(R u65 Z70 65)⟩,⟨Z1107,(R Z5450 u117 117),Z1107,Z1107⟩,⟨Z2030,(R (R Z6310 u28 28) u80 80),Z2030,Z2030⟩,⟨(R u121 Z2958 121),Z6924,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4494,(R Z7689 u28 28),(R u71 Z363 71)⟩,⟨(R (R Z1365 u25 25) u28 28),Z5667,(R (R Z1365 u25 25) u28 28),(R (R Z1365 u25 25) u28 28)⟩,⟨Z2254,Z6516,Z2254,Z2254⟩,⟨(R Z3259 u128 128),Z7063,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R Z4713 u117 117),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5842,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2461,(R Z6741 u68 68),Z2461,Z2461⟩,⟨Z3591,Z7175,Z3591,Z3591⟩⟩,⟨⟨(R u65 Z854 65),Z5056,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1833,Z6076,Z1833,Z1833⟩,⟨(R u120 (R u116 Z2709 116) 120),(R Z6832 u68 68),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,⟨Z3805,(R Z7298 u80 80),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4228,(R Z7527 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1129,Z5489,Z1129,Z1129⟩,⟨(R u121 Z2119 121),Z6360,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 (R u43 Z3030 43) 57),Z6947,(R u57 (R u43 Z3030 43) 57),(R u57 (R u43 Z3030 43) 57)⟩⟩,⟨⟨Z440,(R Z4575 u117 117),(R Z7741 u28 28),Z440⟩,⟨Z1387,(R Z5694 u117 117),Z1387,Z1387⟩,⟨(R (R Z2292 u76 76) u107 107),Z6572,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3376,Z7084,Z3376,Z3376⟩⟩,⟨⟨Z686,Z4954,Z686,Z686⟩,⟨(R u65 Z1689 65),(R Z5954 u68 68),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2509 57),(R Z6759 u68 68),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3651,Z7204,Z3651,Z3651⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5243 u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1871,(R Z6132 u28 28),Z1871,Z1871⟩,⟨(R u62 Z2777 62),(R Z6852 u68 68),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3859,(R Z7359 u28 28),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3885,(R Z7430 u80 80),(R u65 Z21 65)⟩,⟨(R (R (R u20 Z996 20) u28 28) u52 52),(R Z5291 u109 109),(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R u20 Z996 20) u28 28) u52 52)⟩,⟨(R u38 Z1937 38),Z6204,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u120 Z2858 120),(R Z6880 u68 68),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R Z298 u102 102),Z4350,(R Z7592 u28 28),(R Z298 u102 102)⟩,⟨(R u71 Z1175 71),Z5597,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2186,Z6424,Z2186,Z2186⟩,⟨(R u116 Z3117 116),(R Z6997 u28 28),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4646 u109 109),Z7772,(R (R Z541 u76 76) u107 107)⟩,⟨(R u126 Z1542 126),Z5774,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u62 (R u38 Z2362 38) 62),Z6674,(R u62 (R u38 Z2362 38) 62),(R u62 (R u38 Z2362 38) 62)⟩,⟨Z3473,(R Z7118 u28 28),Z3473,Z3473⟩⟩,⟨⟨(R u7 Z725 7),Z5001,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1759 u102 102),(R Z5994 u68 68),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2605,(R (R Z6787 u68 68) u80 80),Z2605,Z2605⟩,⟨Z3719,(R Z7251 u28 28),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4092 u109 109),(R Z7469 u80 80),(R u1 Z38 1)⟩,⟨Z1080,Z5431,Z1080,Z1080⟩,⟨(R u7 Z1997 7),Z6268,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2939 57),Z6898,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4454 u117 117),Z7639,(R u71 Z332 71)⟩,⟨(R u121 Z1276 121),(R Z5639 u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2242,Z6476,Z2242,Z2242⟩,⟨Z3228,Z7048,Z3228,Z3228⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),Z4675,Z7822,(R (R u12 Z572 12) u28 28)⟩,⟨Z1597,(R (R Z5824 u109 109) u117 117),Z1597,Z1597⟩,⟨Z2425,(R Z6726 u68 68),Z2425,Z2425⟩,⟨Z3550,Z7148,Z3550,Z3550⟩⟩,⟨⟨Z811,(R Z5038 u117 117),Z811,Z811⟩,⟨(R Z1815 u107 107),Z6040,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2658,(R Z6811 u68 68),Z2658,Z2658⟩,⟨Z3763,Z7278,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4194,Z7506,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1113,Z5466,Z1113,Z1113⟩,⟨(R u120 Z2062 120),(R Z6326 u80 80),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u121 Z2962 121),Z6929,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z387,(R Z4500 u117 117),(R Z7696 u28 28),Z387⟩,⟨Z1372,(R Z5680 u109 109),Z1372,Z1372⟩,⟨(R u12 Z2258 12),Z6532,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3319,(R Z7069 u80 80),Z3319,Z3319⟩⟩,⟨⟨Z654,(R Z4718 u117 117),Z654,Z654⟩,⟨Z1643,(R Z5848 u117 117),Z1643,Z1643⟩,⟨(R Z2479 u64 64),(R Z6745 u68 68),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3596,Z7184,Z3596,Z3596⟩⟩,⟨⟨(R u26 (R u20 Z875 20) 26),(R Z5214 u109 109),(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,⟨(R Z1843 u52 52),Z6092,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨Z2726,(R (R Z6839 u28 28) u68 68),Z2726,Z2726⟩,⟨Z3823,(R Z7303 u80 80),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4236,Z7539,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1139 7),Z5494,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2159 u58 58),Z6374,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u57 (R u43 Z3034 43) 57),Z6955,(R u57 (R u43 Z3034 43) 57),(R u57 (R u43 Z3034 43) 57)⟩⟩,⟨⟨(R u26 (R u12 Z456 12) 26),Z4584,(R Z7745 u28 28),(R u26 (R u12 Z456 12) 26)⟩,⟨Z1391,Z5700,Z1391,Z1391⟩,⟨Z2299,Z6586,Z2299,Z2299⟩,⟨Z3385,Z7089,Z3385,Z3385⟩⟩,⟨⟨(R Z699 u80 80),Z4961,(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R u65 Z1698 65),(R Z5962 u68 68),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2541 121),(R (R Z6764 u68 68) u80 80),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3663,Z7216,Z3663,Z3663⟩⟩,⟨⟨(R u20 Z926 20),(R Z5250 u109 109),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u38 Z1879 38),Z6152,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u62 Z2790 62),(R Z6858 u68 68),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3863,Z7379,Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4054,(R (R Z7446 u28 28) u80 80),(R u65 Z26 65)⟩,⟨(R u29 Z1028 29),Z5296,(R u29 Z1028 29),(R u29 Z1028 29)⟩,⟨(R u38 Z1949 38),Z6218,(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨Z2869,(R Z6886 u80 80),Z2869,Z2869⟩⟩,⟨⟨(R u71 Z319 71),Z4362,Z7599,(R u71 Z319 71)⟩,⟨(R u20 Z1193 20),(R Z5613 u117 117),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u43 Z2194 43),Z6434,(R u43 Z2194 43),(R u43 Z2194 43)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),Z7018,(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u12 Z547 12),Z4651,Z7782,(R u12 Z547 12)⟩,⟨(R u29 Z1554 29),(R Z5779 u117 117),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u62 (R u38 Z2368 38) 62),Z6698,(R u62 (R u38 Z2368 38) 62),(R u62 (R u38 Z2368 38) 62)⟩,⟨Z3509,(R Z7129 u28 28),Z3509,Z3509⟩⟩,⟨⟨(R u71 Z748 71),Z5016,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1763 u102 102),(R Z6002 u68 68),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2629,(R Z6794 u68 68),Z2629,Z2629⟩,⟨Z3735,(R Z7256 u28 28),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4100,(R Z7474 u80 80),(R u1 Z42 1)⟩,⟨Z1095,(R Z5439 u117 117),Z1095,Z1095⟩,⟨(R u71 Z2013 71),Z6280,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2949 121),Z6905,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z336 7),Z4476,(R Z7648 u28 28),(R u7 Z336 7)⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),Z5645,(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨(R u43 (R u12 Z2246 12) 43),(R Z6494 u28 28),(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7055,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u29 Z609 29),Z4688,Z7829,(R u29 Z609 29)⟩,⟨(R Z1602 u93 93),(R Z5830 u109 109),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨(R (R Z2449 u107 107) u109 109),(R (R Z6733 u68 68) u80 80),(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,⟨Z3568,Z7155,Z3568,Z3568⟩⟩,⟨⟨(R u1 Z827 1),(R Z5043 u117 117),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1819,Z6052,Z1819,Z1819⟩,⟨(R u116 Z2694 116),(R Z6818 u68 68),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3780,Z7283,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4208,Z7516,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1119,Z5471,Z1119,Z1119⟩,⟨(R u120 Z2076 120),(R Z6336 u80 80),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6934 u80 80),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4558 u109 109),Z7714,(R u65 Z418 65)⟩,⟨Z1376,(R Z5685 u109 109),Z1376,Z1376⟩,⟨(R u12 Z2262 12),(R Z6544 u28 28),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3326,(R Z7073 u80 80),Z3326,Z3326⟩⟩,⟨⟨Z663,Z4922,Z663,Z663⟩,⟨(R (R Z1657 u80 80) u128 128),Z5856,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨Z2485,(R Z6750 u68 68),Z2485,Z2485⟩,⟨Z3614,(R Z7191 u80 80),Z3614,Z3614⟩⟩,⟨⟨(R u26 Z882 26),(R Z5218 u117 117),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1849,(R Z6110 u80 80),Z1849,Z1849⟩,⟨Z2735,(R (R Z6843 u28 28) u68 68),Z2735,Z2735⟩,⟨Z3833,(R Z7322 u28 28),Z3833,Z3833⟩⟩⟩,⟨⟨⟨Z261,Z4250,Z7549,Z261⟩,⟨(R u7 Z1146 7),(R Z5499 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2163,Z6384,Z2163,Z2163⟩,⟨(R u121 Z3055 121),(R Z6972 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4624 u109 109),(R Z7751 u28 28),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5707,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2313,Z6602,Z2313,Z2313⟩,⟨Z3433,Z7094,Z3433,Z3433⟩⟩,⟨⟨Z703,(R Z4983 u109 109),Z703,Z703⟩,⟨(R u65 Z1704 65),(R (R Z5970 u68 68) u80 80),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2556 u117 117),(R Z6770 u68 68),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3677,Z7223,Z3677,Z3677⟩⟩,⟨⟨(R Z964 u84 84),(R Z5254 u117 117),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R (R Z1921 u102 102) u109 109) u117 117),Z6172,(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R (R Z1921 u102 102) u109 109) u117 117)⟩,⟨(R u126 Z2816 126),(R Z6863 u68 68),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3873,Z7387,Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4071,(R (R Z7450 u28 28) u80 80),(R u65 Z30 65)⟩,⟨(R Z1070 u93 93),Z5301,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u7 Z1984 7),(R Z6236 u80 80),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u120 (R u116 Z2910 116) 120),Z6890,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨(R u71 Z324 71),Z4431,Z7613,(R u71 Z324 71)⟩,⟨Z1210,(R Z5627 u109 109),Z1210,Z1210⟩,⟨(R u43 Z2204 43),Z6448,(R u43 Z2204 43),(R u43 Z2204 43)⟩,⟨(R u126 Z3204 126),Z7039,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u12 Z553 12),(R Z4659 u117 117),Z7793,(R u12 Z553 12)⟩,⟨(R u29 Z1566 29),(R Z5785 u117 117),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2401,(R Z6715 u68 68),Z2401,Z2401⟩,⟨Z3521,(R Z7133 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u12 Z759 12),(R Z5029 u109 109),(R u12 Z759 12),(R u12 Z759 12)⟩,⟨(R u43 Z1770 43),(R Z6010 u68 68),(R u43 Z1770 43),(R u43 Z1770 43)⟩,⟨(R Z2637 u52 52),(R Z6799 u68 68),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3741,Z7267,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4105 u117 117),(R Z7479 u80 80),(R u65 Z66 65)⟩,⟨Z1103,(R Z5446 u109 109),Z1103,Z1103⟩,⟨(R u71 Z2021 71),(R Z6296 u80 80),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2954 121),Z6920,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4486,Z7675,(R u7 Z341 7)⟩,⟨Z1358,Z5652,Z1358,Z1358⟩,⟨(R u43 Z2250 43),Z6506,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3254,Z7059,Z3254,Z3254⟩⟩,⟨⟨Z626,Z4703,Z626,Z626⟩,⟨Z1606,(R Z5837 u109 109),Z1606,Z1606⟩,⟨(R (R Z2453 u107 107) u109 109),(R Z6737 u68 68),(R (R Z2453 u107 107) u109 109),(R (R Z2453 u107 107) u109 109)⟩,⟨Z3574,Z7163,Z3574,Z3574⟩⟩,⟨⟨(R u65 Z847 65),Z5049,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1825,Z6060,Z1825,Z1825⟩,⟨(R u116 Z2700 116),(R Z6825 u68 68),(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3787,(R Z7293 u80 80),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),(R Z4223 u109 109),(R Z7523 u28 28),(R u20 (R u12 Z158 12) 20)⟩,⟨Z1125,(R (R Z5484 u109 109) u117 117),Z1125,Z1125⟩,⟨(R u57 Z2089 57),Z6352,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3020 57),(R Z6939 u80 80),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4564,(R Z7734 u28 28),(R u65 Z427 65)⟩,⟨Z1381,(R Z5689 u117 117),Z1381,Z1381⟩,⟨Z2285,(R Z6552 u28 28),Z2285,Z2285⟩,⟨Z3339,(R Z7077 u80 80),Z3339,Z3339⟩⟩,⟨⟨(R Z677 u30 30),Z4930,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u1 Z1666 1),(R Z5864 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2504 u80 80) u128 128),(R Z6755 u68 68),(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,⟨Z3619,(R Z7197 u80 80),Z3619,Z3619⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5239 u109 109),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u116 Z1856 116),Z6120,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R Z2743 u61 61),(R Z6848 u68 68),(R Z2743 u61 61),(R Z2743 u61 61)⟩,⟨Z3840,(R Z7354 u28 28),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u38 Z267 38),Z4322,Z7572,(R u38 Z267 38)⟩,⟨(R u71 Z1161 71),(R Z5505 u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2169,Z6400,Z2169,Z2169⟩,⟨Z3071,Z6979,Z3071,Z3071⟩⟩,⟨⟨(R Z491 u90 90),(R Z4630 u109 109),(R Z7756 u28 28),(R Z491 u90 90)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5764 u109 109) u117 117),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R Z2320 u61 61),Z6634,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3451,Z7102,Z3451,Z3451⟩⟩,⟨⟨(R u7 Z710 7),Z4989,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u38 Z1724 38),(R Z5978 u68 68),(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z6775 u68 68),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3707,Z7235,Z3707,Z3707⟩⟩,⟨⟨Z969,Z5271,Z969,Z969⟩,⟨(R u38 Z1926 38),Z6182,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨Z2838,(R Z6868 u68 68),Z2838,Z2838⟩,⟨Z3877,(R Z7407 u80 80),Z3877,Z3877⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39603 ok39603)
