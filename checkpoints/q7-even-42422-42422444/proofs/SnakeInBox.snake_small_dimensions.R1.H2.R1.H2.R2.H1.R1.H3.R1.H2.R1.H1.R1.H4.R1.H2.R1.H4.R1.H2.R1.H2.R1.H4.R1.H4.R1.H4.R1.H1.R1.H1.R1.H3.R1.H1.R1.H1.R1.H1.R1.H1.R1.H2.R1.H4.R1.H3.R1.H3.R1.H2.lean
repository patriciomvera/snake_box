import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1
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
private def s29786 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 981890277923356683) (lf 57349) (lf 57349)) (node (lf 123705863954589) (lf 1103475376321282056) (lf 123705863954589) (lf 123705863954589)) (node (lf 55530505150469) (lf 7453277316283856453644) (lf 55530505150469) (lf 55530505150469)) (node (lf 16175194319) (lf 7453367415764194721854) (lf 16175194319) (lf 16175194319))) (node (node (lf 1269899) (lf 981870486713974812) (lf 1269899) (lf 1269899)) (node (lf 10994466657705893576714) (lf 1103512761327796256) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 5436465223) (lf 101165002719252) (lf 5436465223) (lf 5436465223)) (lf 8121139304)) (node (node (lf 14026940553) (lf 1008922871206674486) (lf 14026940553) (lf 14026940553)) (node (lf 11216124835161333678096) (lf 7453115184498247565320) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 5570617367) (lf 6272631660065350516762) (lf 5570617367) (lf 5570617367)) (lf 3309863)) (node (node (lf 120407060603027) (lf 9372062987713613070400) (lf 120407060603027) (lf 120407060603027)) (node (lf 864795044787617948) (lf 8191210127429340741640) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 6913040483) (lf 8191264186018032074788) (lf 6913040483) (lf 6913040483)) (lf 954848892238331932))) (node (node (node (lf 1204359) (lf 1117004867103031372) (lf 1204359) (lf 1204359)) (node (lf 6644080675) (lf 1103475376589717516) (lf 6644080675) (lf 6644080675)) (node (lf 12027736546106338197510) (lf 1071933684510949388) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 62129856716849) (lf 1071967769371410506) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 95118293049477) (lf 8265123215508996046876) (lf 95118293049477) (lf 95118293049477)) (node (lf 26941055082509) (lf 1103492970520854566) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040714439) (lf 828750302432985110) (lf 16040714439) (lf 16040714439)) (lf 140204243271902)) (node (node (lf 12013756563) (lf 1035953265466703926) (lf 12013756563) (lf 12013756563)) (node (lf 16174686353) (lf 6124994647185017716744) (lf 16174686353) (lf 16174686353)) (node (lf 51683154018330) (lf 7674638252865355120666) (lf 51683154018330) (lf 51683154018330)) (lf 3309887)) (node (node (lf 17594132365324) (lf 9371927890719907987540) (lf 17594132365324) (lf 17594132365324)) (node (lf 106115691405471) (lf 6493920523659648335884) (lf 106115691405471) (lf 106115691405471)) (node (lf 1099004218327990436) (lf 7453376409769309945894) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 1008900880973791243))) (node (node (node (lf 4630618117) (lf 1117012563684425818) (lf 4630618117) (lf 4630618117)) (node (lf 15369281699) (lf 1103490770289606676) (lf 15369281699) (lf 15369281699)) (node (lf 50032947060803) (lf 6125012668180596998164) (lf 50032947060803) (lf 50032947060803)) (lf 679987)) (node (node (lf 1187979) (lf 9150422824656682041388) (lf 1187979) (lf 1187979)) (node (lf 846773498580123788) (lf 1103503966308384816) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 15101206735) (lf 7453250300183650320406) (lf 15101206735) (lf 15101206735)) (lf 3227913)) (node (node (lf 116558232961156) (lf 9150566947541339553850) (lf 116558232961156) (lf 116558232961156)) (node (lf 34638307581975) (lf 7453178234893030866952) (lf 34638307581975) (lf 34638307581975)) (node (lf 8523620447) (lf 7453223284083444187168) (lf 8523620447) (lf 8523620447)) (lf 3342667)) (node (node (lf 2214846491) (lf 8855446081551400173658) (lf 2214846491) (lf 2214846491)) (node (lf 4362469408) (lf 6272586616372495335436) (lf 4362469408) (lf 4362469408)) (node (lf 1108016365720846534) (lf 8191210146121038413866) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 123154362794038))) (node (node (node (lf 581639) (lf 1080990361923141643) (lf 581639) (lf 581639)) (node (lf 12416589991) (lf 134700241584150) (lf 12416589991) (lf 12416589991)) (node (lf 44535388872717) (lf 720657311219318804) (lf 44535388872717) (lf 44535388872717)) (lf 2023543)) (node (node (lf 1140957193) (lf 9150611975841031946284) (lf 1140957193) (lf 1140957193)) (node (lf 12819243183) (lf 134703462809670) (lf 12819243183) (lf 12819243183)) (node (lf 680003) (lf 891795196571336726) (lf 680003) (lf 680003)) (lf 3162395)) (node (node (lf 2147663892) (lf 8855392024062220468288) (lf 2147663892) (lf 2147663892)) (node (lf 103916399648923) (lf 7305658325498614562824) (lf 103916399648923) (lf 103916399648923)) (node (lf 9371954918371161129118) (lf 8781559994178788212768) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3285391)) (node (node (lf 14966579355) (lf 8855473108646722584676) (lf 14966579355) (lf 14966579355)) (node (lf 5033730115) (lf 7010501415318493364236) (lf 5033730115) (lf 5033730115)) (node (lf 15235375275) (lf 8781560002974881234992) (lf 15235375275) (lf 15235375275)) (lf 864793392365174842)))) (node (node (node (node (lf 548869) (lf 1035933474257109003) (lf 548869) (lf 548869)) (node (lf 123708011454621) (lf 1103489669972656136) (lf 123708011454621) (lf 123708011454621)) (node (lf 11953940565911115702276) (lf 909828289194442764) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 140203907735727) (lf 909831585313407038) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 24740957921293) (lf 9150422815860589019164) (lf 24740957921293) (lf 24740957921293)) (node (lf 11745468587) (lf 134702523777060) (lf 11745468587) (lf 11745468587)) (node (lf 6375989323) (lf 7674728321559367811092) (lf 6375989323) (lf 6375989323)) (lf 16712130745)) (node (node (lf 7674638256168252833928) (lf 1117009263874179126) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 132503030849709) (lf 5682263782215928414216) (lf 132503030849709) (lf 132503030849709)) (node (lf 64876689539094) (lf 828753601236353050) (lf 64876689539094) (lf 64876689539094)) (lf 3244331)) (node (node (lf 6862900449933387776138) (lf 8486529206778466173004) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 35738356244511) (lf 8191246156226359771144) (lf 35738356244511) (lf 35738356244511)) (node (lf 15369789635) (lf 828759099599880230) (lf 15369789635) (lf 15369789635)) (lf 1026906483658555403))) (node (node (node (lf 1597579) (lf 1035944469373550603) (lf 1597579) (lf 1597579)) (node (lf 12013838499) (lf 1103490769752735756) (lf 12013838499) (lf 12013838499)) (node (lf 1630405) (lf 6124994653782087483412) (lf 1630405) (lf 1630405)) (lf 62129789599792)) (node (node (lf 6346382602072256233604) (lf 9150593952646429409308) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 24741830492172) (lf 1103512761730449446) (lf 24741830492172) (lf 24741830492172)) (node (lf 62127843434573) (lf 8191075027137100775446) (lf 62127843434573) (lf 62127843434573)) (lf 3162371)) (node (node (lf 172051) (lf 1117019159478976566) (lf 172051) (lf 172051)) (node (lf 450611) (lf 7010438362724686807048) (lf 450611) (lf 450611)) (node (lf 122610245066907) (lf 101165405372442) (lf 122610245066907) (lf 122610245066907)) (lf 3227973)) (node (node (lf 103914386186389) (lf 9150593983432754987092) (lf 103914386186389) (lf 103914386186389)) (node (lf 140200551866543) (lf 7305577262904345001996) (lf 140200551866543) (lf 140200551866543)) (node (lf 61029942616103) (lf 909818391173873702) (lf 61029942616103) (lf 61029942616103)) (lf 1144008871808172043))) (node (node (node (lf 9463472261) (lf 1035951066443415563) (lf 9463472261) (lf 9463472261)) (node (lf 1026915284114751620) (lf 1103512760522489876) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12175256455500754599946) (lf 7010456383720266088468) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 2007251)) (node (node (lf 1695889) (lf 7822338316140471222316) (lf 1695889) (lf 1695889)) (node (lf 3288719403) (lf 134703463465030) (lf 3288719403) (lf 3288719403)) (node (lf 132506252353741) (lf 855785094336987158) (lf 132506252353741) (lf 132506252353741)) (lf 3178765)) (node (node (lf 3691241495) (lf 8855464078357723643962) (lf 3691241495) (lf 3691241495)) (node (lf 16711688377) (lf 6493974564656153624584) (lf 16711688377) (lf 16711688377)) (node (lf 8523604059) (lf 8191120068630932701216) (lf 8523604059) (lf 8523604059)) (lf 3260753)) (node (node (lf 2080595991) (lf 9150612001129799385178) (lf 2080595991) (lf 2080595991)) (node (lf 106115691389089) (lf 7305604284502109274124) (lf 106115691389089) (lf 106115691389089)) (node (lf 1108016365720617126) (lf 8191264189316566958122) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 126452897726518))) (node (node (node (lf 1630343) (lf 1144040757645852683) (lf 1630343) (lf 1630343)) (node (lf 11879620745) (lf 1103492969715548186) (lf 11879620745) (lf 11879620745)) (node (lf 43985633050636) (lf 828753600833699860) (lf 43985633050636) (lf 43985633050636)) (lf 8121147447)) (node (node (lf 2214731785) (lf 864793387331960886) (lf 2214731785) (lf 2214731785)) (node (lf 16040452267) (lf 134703731245130) (lf 16040452267) (lf 16040452267)) (node (lf 14295916691) (lf 909809595080851478) (lf 14295916691) (lf 14295916691)) (lf 3293467)) (node (node (lf 1269787) (lf 8855419045659984740416) (lf 1269787) (lf 1269787)) (node (lf 102816351084699) (lf 8781397851398063046664) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332689952801) (lf 7010528450110397169700) (lf 53332689952801) (lf 53332689952801)) (lf 3187075)) (node (node (lf 8191210140627843104918) (lf 9372026978707803340900) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 13356277955) (lf 7305658327697637818380) (lf 13356277955) (lf 13356277955)) (node (lf 15168258218) (lf 104465953521726) (lf 15168258218) (lf 15168258218)) (lf 1035930178205564986)))) (node (node (node (node (lf 548899) (lf 1116998268757737483) (lf 548899) (lf 548899)) (node (lf 1008911880453079196) (lf 1103503963624030216) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 15369674949) (lf 7453340366678639755276) (lf 15369674949) (lf 15369674949)) (node (lf 17114718415) (lf 8191291226307494019142) (lf 17114718415) (lf 17114718415))) (node (node (lf 80999653353768227677749252) (lf 9150449837458353291292) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11745452195) (lf 1103496268921569316) (lf 11745452195) (lf 11745452195)) (node (lf 14027448523) (lf 909808495569223700) (lf 14027448523) (lf 14027448523)) (lf 2089087)) (node (node (lf 5570256915) (lf 1035947767908483126) (lf 5570256915) (lf 5570256915)) (node (lf 12953460909) (lf 7010429355525432049672) (lf 12953460909) (lf 12953460909)) (node (lf 16711950549) (lf 7010528444612839030810) (lf 16711950549) (lf 16711950549)) (lf 3211569)) (node (node (lf 1286173) (lf 9150621000632472748108) (lf 1286173) (lf 1286173)) (node (lf 69823350956079) (lf 8781559980984648679432) (lf 69823350956079) (lf 69823350956079)) (node (lf 1859747) (lf 891813892429758502) (lf 1859747) (lf 1859747)) (lf 1116978477548142603))) (node (node (node (lf 7158066364012550996100) (lf 1117009265149542484) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15235080355) (lf 1103469879568367636) (lf 15235080355) (lf 15235080355)) (node (lf 1630345) (lf 7231799298206673846292) (lf 1630345) (lf 1630345)) (lf 16175186096)) (node (node (lf 7527046286980775231620) (lf 9372062967922403770396) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 103915460059301) (lf 1103496269324222506) (lf 103915460059301) (lf 103915460059301)) (node (lf 12396716473473078771788) (lf 7453223278585886048278) (lf 12396716473473078771788) (lf 12396716473473078771788)) (lf 3252619)) (node (node (lf 172037) (lf 1144050653250650166) (lf 172037) (lf 172037)) (node (lf 3959873587) (lf 7674521149379438624776) (lf 3959873587) (lf 3959873587)) (node (lf 122060489244826) (lf 7453376403172240179226) (lf 122060489244826) (lf 122060489244826)) (lf 3227975)) (node (node (lf 103914654638221) (lf 9150611997831264501844) (lf 103914654638221) (lf 103914654638221)) (node (lf 1144019871287689374) (lf 666609717644263436) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 4353927054535982596134) (lf 8781650069469870669862) (lf 4353927054535982596134) (lf 4353927054535982596134)) (lf 105557411676171))) (node (node (node (lf 11074117765) (lf 1117015860944044043) (lf 11074117765) (lf 11074117765)) (node (lf 10847144912193109417990) (lf 1103473178237517846) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 14698520779) (lf 6125039689778361270292) (lf 14698520779) (lf 14698520779)) (lf 2023603)) (node (node (lf 1302663) (lf 8043735273822407524396) (lf 1302663) (lf 1302663)) (node (lf 3154468903) (lf 16443179112) (lf 3154468903) (lf 3154468903)) (node (lf 15101206673) (lf 999900282413105174) (lf 15101206673) (lf 15101206673)) (lf 3293453)) (node (node (lf 86871553228934) (lf 9150666026733141884986) (lf 86871553228934) (lf 86871553228934)) (node (lf 34638576050203) (lf 8191075019440519381000) (lf 34638576050203) (lf 34638576050203)) (node (lf 123710025195679) (lf 936849888300892192) (lf 123710025195679) (lf 123710025195679)) (lf 3277151)) (node (node (lf 6375596055) (lf 9372026973210245202010) (lf 6375596055) (lf 6375596055)) (node (lf 106115288670369) (lf 693631315408535564) (lf 106115288670369) (lf 106115288670369)) (node (lf 66528037642343) (lf 891813893100847152) (lf 66528037642343) (lf 66528037642343)) (lf 131950724382774))) (node (node (node (lf 1122437) (lf 1144046255204073483) (lf 1122437) (lf 1122437)) (node (lf 96768164659336) (lf 1103478676466827296) (lf 96768164659336) (lf 96768164659336)) (node (lf 114912724033677) (lf 7674611227969055965204) (lf 114912724033677) (lf 114912724033677)) (lf 974951)) (node (node (lf 5436088337) (lf 1116994970222805046) (lf 5436088337) (lf 5436088337)) (node (lf 1450033) (lf 134706147213416) (lf 1450033) (lf 1450033)) (node (lf 46734814781461) (lf 1071939182069088278) (lf 46734814781461) (lf 46734814781461)) (lf 3277089)) (node (node (lf 85231410240267290920763402) (lf 8486511185782886891584) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 846779546229620890) (lf 8191120055436793167880) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 53332622835744) (lf 7453277329477995986980) (lf 53332622835744) (lf 53332622835744)) (lf 774704900767711243)) (node (node (lf 4362346525) (lf 9372063014101892137072) (lf 4362346525) (lf 4362346525)) (node (lf 15235342531) (lf 828755799320117260) (lf 15235342531) (lf 15235342531)) (node (lf 62129856897103) (lf 999907981276201030) (lf 62129856897103) (lf 62129856897103)) (lf 1116994971498381370)))) (node (node (node (node (lf 1204357) (lf 1026932874555457612) (lf 1204357) (lf 1204357)) (node (lf 1335331) (lf 1103464381473275916) (lf 1335331) (lf 1335331)) (node (lf 1630279) (lf 8781541968785162420236) (lf 1630279) (lf 1630279)) (node (lf 9372026984762097385646) (lf 8191291228506517274698) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 112709673787525) (lf 8486457122796149047324) (lf 112709673787525) (lf 112709673787525)) (node (lf 1417261) (lf 134702523793446) (lf 1417261) (lf 1417261)) (node (lf 13893198023) (lf 7453178242589612261398) (lf 13893198023) (lf 13893198023)) (lf 69826907979838)) (node (node (lf 14161191059) (lf 1026943867054456886) (lf 14161191059) (lf 14161191059)) (node (lf 132504104607917) (lf 666607518621007880) (lf 132504104607917) (lf 132504104607917)) (node (lf 1794139) (lf 8191120065332397817882) (lf 1794139) (lf 1794139)) (lf 3326257)) (node (node (lf 18143888187405) (lf 8412697198885266473044) (lf 18143888187405) (lf 18143888187405)) (node (lf 96114251527134608856825886) (lf 5903624713299868942348) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 57181383442468) (lf 101166210678822) (lf 57181383442468) (lf 57181383442468)) (lf 94567328563244))) (node (node (node (lf 2483101701) (lf 1026940571136852058) (lf 2483101701) (lf 2483101701)) (node (lf 6778298403) (lf 1103478675661520916) (lf 6778298403) (lf 6778298403)) (node (lf 1712265) (lf 8191029990041315360788) (lf 1712265) (lf 1712265)) (lf 974947)) (node (node (lf 647179) (lf 981879282806997036) (lf 647179) (lf 647179)) (node (lf 103915728511117) (lf 1103489672657010736) (lf 103915728511117) (lf 103915728511117)) (node (lf 12396716473473078755344) (lf 8191102048734865047574) (lf 12396716473473078755344) (lf 12396716473473078755344)) (lf 3326211)) (node (node (lf 117108525670533) (lf 8412670162993851039802) (lf 117108525670533) (lf 117108525670533)) (node (lf 409636) (lf 6125012661583527231496) (lf 409636) (lf 409636)) (node (lf 6510338139) (lf 8191291202118238208026) (lf 6510338139) (lf 6510338139)) (lf 3195211)) (node (node (lf 846764701413228684) (lf 9150666041026793046100) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1581121) (lf 7453160222693544607756) (lf 1581121) (lf 1581121)) (node (lf 135805726941383) (lf 891813892698193962) (lf 135805726941383) (lf 135805726941383)) (lf 116557561364534))) (node (node (node (lf 13221798021) (lf 1144037459983581280) (lf 13221798021) (lf 13221798021)) (node (lf 1035923583015338118) (lf 1103489670912180246) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1679437) (lf 7010483405318030360596) (lf 1679437) (lf 1679437)) (lf 1108019663920054450)) (node (node (lf 1695903) (lf 8412697176895033917484) (lf 1695903) (lf 1695903)) (node (lf 7449468967) (lf 1103490773510832196) (lf 7449468967) (lf 7449468967)) (node (lf 1728595) (lf 8191210135125922136086) (lf 1728595) (lf 1728595)) (lf 3244303)) (node (node (lf 2214780949) (lf 8043735284817523802176) (lf 2214780949) (lf 2214780949)) (node (lf 34088820228122) (lf 8191093033839028895752) (lf 34088820228122) (lf 34088820228122)) (node (lf 140202699612319) (lf 7453376406470775062560) (lf 140202699612319) (lf 140202699612319)) (lf 3309929)) (node (node (lf 12819112095) (lf 9371981940512506298464) (lf 12819112095) (lf 12819112095)) (node (lf 869299194036617376) (lf 7010483400919983849484) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1621361844068098148) (lf 7453376415266868084784) (lf 1621361844068098148) (lf 1621361844068098148)) (lf 139647037456438))) (node (node (node (lf 221195) (lf 1144050654123114616) (lf 221195) (lf 221195)) (node (lf 1400875) (lf 1103490771094913056) (lf 1400875) (lf 1400875)) (node (lf 112713499443340) (lf 855785094202769428) (lf 112713499443340) (lf 112713499443340)) (lf 16712130791)) (node (node (lf 11879456909) (lf 1080969471201902646) (lf 11879456909) (lf 11879456909)) (node (lf 62126769446929) (lf 5903588682303826657288) (lf 62126769446929) (lf 62126769446929)) (node (lf 5704810516) (lf 828750302701420570) (lf 5704810516) (lf 5704810516)) (lf 3227941)) (node (node (lf 87421711769747) (lf 8855464081656258527296) (lf 87421711769747) (lf 87421711769747)) (node (lf 12685107357) (lf 891813890416492552) (lf 12685107357) (lf 12685107357)) (node (lf 123710025113761) (lf 101166076461092) (lf 123710025113761) (lf 123710025113761)) (lf 837755296490422283)) (node (node (lf 6509830161) (lf 1103466580228128776) (lf 6509830161) (lf 6509830161)) (node (lf 1613893) (lf 8191120057635816423436) (lf 1613893) (lf 1613893)) (node (lf 110621361578709332299202606) (lf 999910180299456586) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 918839882200645643))))) (node (node (node (node (node (lf 90117) (lf 1008911876090232843) (lf 90117) (lf 90117)) (node (lf 123708011454623) (lf 1103478674856214536) (lf 123708011454623) (lf 123708011454623)) (node (lf 11953868503918561476612) (lf 855785093665898508) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 16175194287) (lf 7453376422963449479230) (lf 16175194287) (lf 16175194287))) (node (node (lf 1400971) (lf 1080949679992520732) (lf 1400971) (lf 1400971)) (node (lf 10994520702001000833034) (lf 1103473179177041956) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 6376005711) (lf 1071957876316946452) (lf 6376005711) (lf 6376005711)) (lf 8121139304)) (node (node (lf 11879587985) (lf 1026937269984591926) (lf 11879587985) (lf 11879587985)) (node (lf 11216124835161333661712) (lf 8190984947447971807240) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 6375923735) (lf 6493992588950267789338) (lf 6375923735) (lf 6375923735)) (lf 3326247)) (node (node (lf 120409073885339) (lf 9150539935839179931724) (lf 120409073885339) (lf 120409073885339)) (node (lf 1564735) (lf 7305793433487435923464) (lf 1564735) (lf 1564735)) (node (lf 6778806307) (lf 909817291662245924) (lf 6778806307) (lf 6778806307)) (lf 981870486713761803))) (node (node (node (lf 1335431) (lf 981901273039798283) (lf 1335431) (lf 1335431)) (node (lf 2886000675) (lf 1103478675124649996) (lf 2886000675) (lf 2886000675)) (node (lf 15503843527) (lf 5682272796012252938260) (lf 15503843527) (lf 15503843527)) (node (lf 62129454063665) (lf 999913473465630800) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 112710479093893) (lf 9150566931048665137180) (lf 112710479093893) (lf 112710479093893)) (node (lf 216197523944275980) (lf 1103496269055787046) (lf 216197523944275980) (lf 216197523944275980)) (node (lf 16040845519) (lf 7010483406417541988374) (lf 16040845519) (lf 16040845519)) (lf 140204243271870)) (node (node (lf 14161240211) (lf 1080989262411497526) (lf 14161240211) (lf 14161240211)) (node (lf 132504104607889) (lf 6272568599774962565128) (lf 132504104607889) (lf 132504104607889)) (node (lf 50033282596890) (lf 8191147086930162090010) (lf 50033282596890) (lf 50033282596890)) (lf 3350935)) (node (node (lf 88521223397525) (lf 8412724220483030745172) (lf 88521223397525) (lf 88521223397525)) (node (lf 140200686117051) (lf 828743704692031500) (lf 140200686117051) (lf 140200686117051)) (node (lf 134155788124324) (lf 8191246172719034187814) (lf 134155788124324) (lf 134155788124324)) (lf 1026915282369413164))) (node (node (node (lf 2483200005) (lf 1144034161180262490) (lf 2483200005) (lf 2483200005)) (node (lf 11611185285) (lf 1103492969312894996) (lf 11611185285) (lf 11611185285)) (node (lf 99739700883462732043010058) (lf 6272586620770541846548) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 64877763379250)) (node (node (lf 1187975) (lf 7527136367765052981292) (lf 1187975) (lf 1187975)) (node (lf 846771849111306380) (lf 134701986414640) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16174948559) (lf 8191120063133374562326) (lf 16174948559) (lf 16174948559)) (lf 3260681)) (node (node (lf 954848892909928580) (lf 9371927876426256826426) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 531458844581576742) (lf 8191047997842755108872) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 6510338079) (lf 828753601639006240) (lf 6510338079) (lf 6510338079)) (lf 3178833)) (node (node (lf 2214846487) (lf 9150593986731289870426) (lf 2214846487) (lf 2214846487)) (node (lf 106115691421881) (lf 6493947545257412608012) (lf 106115691421881) (lf 106115691421881)) (node (lf 1108016365720846502) (lf 7453367404769078444074) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 123151745204235))) (node (node (node (lf 1122439) (lf 1117019160485757030) (lf 1122439) (lf 1122439)) (node (lf 11879637129) (lf 1103512760656707606) (lf 11879637129) (lf 11879637129)) (node (lf 43985633099844) (lf 828752501322055700) (lf 43985633099844) (lf 43985633099844)) (lf 8523817079)) (node (node (lf 2214731789) (lf 9150620983040286703660) (lf 2214731789) (lf 2214731789)) (node (lf 16040468655) (lf 1103512763877933126) (lf 16040468655) (lf 16040468655)) (node (lf 679955) (lf 8781541974282720559126) (lf 679955) (lf 679955)) (lf 3195163)) (node (node (lf 1476558856) (lf 9150539929242110165056) (lf 1476558856) (lf 1476558856)) (node (lf 105015911276715) (lf 7453232278088559411208) (lf 105015911276715) (lf 105015911276715)) (node (lf 1144037465621381278) (lf 828753601907441700) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3309935)) (node (node (lf 12819095703) (lf 9150621013826612281444) (lf 12819095703) (lf 12819095703)) (node (lf 5033746499) (lf 7453223273088327909388) (lf 5033746499) (lf 5033746499)) (node (lf 15973761226) (lf 891817192172601406) (lf 15973761226) (lf 15973761226)) (lf 954865381221548043)))) (node (node (node (node (lf 286731) (lf 1035933476740448320) (lf 286731) (lf 286731)) (node (lf 123708011454609) (lf 1103490769484300296) (lf 123708011454609) (lf 123708011454609)) (node (lf 15369543875) (lf 936849886958714892) (lf 15369543875) (lf 15369543875)) (node (lf 17114718439) (lf 7674755370644922777670) (lf 17114718439) (lf 17114718439))) (node (node (lf 42334217707533) (lf 7822284264148849655836) (lf 42334217707533) (lf 42334217707533)) (node (lf 102815948431523) (lf 1103489671851704356) (lf 102815948431523) (lf 102815948431523)) (node (lf 6375989319) (lf 7453376399873705295892) (lf 6375989319) (lf 6375989319)) (lf 136905708437688)) (node (node (lf 1204243) (lf 1144030862041055286) (lf 1204243) (lf 1204243)) (node (lf 12953460911) (lf 5903624711100845686792) (lf 12953460911) (lf 12953460911)) (node (lf 64877494845462) (lf 7453232287984164061210) (lf 64877494845462) (lf 64877494845462)) (lf 3260715)) (node (node (lf 8043492070650799079562) (lf 8855464088253328293964) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 69823350956091) (lf 7674755336560062316552) (lf 69823350956091) (lf 69823350956091)) (node (lf 15369789603) (lf 7453277330577507614758) (lf 15369789603) (lf 15369789603)) (lf 1026906486276390940))) (node (node (node (lf 1335443) (lf 1117009263874179079) (lf 1335443) (lf 1335443)) (node (lf 15235063971) (lf 1103496267310956556) (lf 15235063971) (lf 15235063971)) (node (lf 13356277897) (lf 6272568606372032331796) (lf 13356277897) (lf 13356277897)) (lf 62129386946608)) (node (node (lf 7526974222789667537028) (lf 9150611967044938924060) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 26391299260428) (lf 1103478677137915946) (lf 26391299260428) (lf 26391299260428)) (node (lf 62128917192783) (lf 720658410730946582) (lf 62128917192783) (lf 62128917192783)) (lf 3187075)) (node (node (lf 1946329107) (lf 1144040757645852726) (lf 1946329107) (lf 1946329107)) (node (lf 483379) (lf 7231799291609604079624) (lf 483379) (lf 483379)) (node (lf 122610245001371) (lf 7453340374375221149722) (lf 122610245001371) (lf 122610245001371)) (lf 3342661)) (node (node (lf 103914386186381) (lf 9371954912317672259668) (lf 103914386186381) (lf 103914386186381)) (node (lf 140200551866527) (lf 7453151215494289850380) (lf 140200551866527) (lf 140200551866527)) (node (lf 57731273252903) (lf 8781559997477323096102) (lf 57731273252903) (lf 57731273252903)) (lf 102258474139659))) (node (node (node (lf 10000343173) (lf 1080987063388209163) (lf 10000343173) (lf 10000343173)) (node (lf 1368103) (lf 1103466581167652886) (lf 1368103) (lf 1368103)) (node (lf 120410416455883) (lf 7305604288900155785236) (lf 120410416455883) (lf 120410416455883)) (lf 2007219)) (node (node (lf 1302667) (lf 8265060173910305767468) (lf 1302667) (lf 1302667)) (node (lf 3288719399) (lf 134703731900490) (lf 3288719399) (lf 3288719399)) (node (lf 123709085556881) (lf 882806692101259286) (lf 123709085556881) (lf 123709085556881)) (lf 3195149)) (node (node (lf 253975) (lf 9150611983537613340730) (lf 253975) (lf 253975)) (node (lf 16644571321) (lf 828750301493461000) (lf 16644571321) (lf 16644571321)) (node (lf 105785658228184424664121374) (lf 7453277327278972731424) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3293521)) (node (node (lf 4228112411) (lf 9371972930014716657754) (lf 4228112411) (lf 4228112411)) (node (lf 106115691323553) (lf 7453178237092054122508) (lf 106115691323553) (lf 106115691323553)) (node (lf 9076870067985174806694) (lf 909820590197129258) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 126450682740747))) (node (node (node (lf 1122313) (lf 1144040758518464614) (lf 1122313) (lf 1122313)) (node (lf 12416491657) (lf 134700510019610) (lf 12416491657) (lf 12416491657)) (node (lf 114912724082885) (lf 7453232284685629177876) (lf 114912724082885) (lf 114912724082885)) (lf 8523800679)) (node (node (lf 3288473609) (lf 954865381221548086) (lf 3288473609) (lf 3288473609)) (node (lf 12819226791) (lf 134704133898320) (lf 12819226791) (lf 12819226791)) (node (lf 14698569923) (lf 8781559988681230073878) (lf 14698569923) (lf 14698569923)) (lf 3326235)) (node (node (lf 50031738724379) (lf 9150566950839874437184) (lf 50031738724379) (lf 50031738724379)) (node (lf 855787295844221098) (lf 7010528434717234380808) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 6510329936) (lf 7453250307880231714852) (lf 6510329936) (lf 6510329936)) (lf 3219847)) (node (node (lf 1318945) (lf 9372063007504822370404) (lf 1318945) (lf 1318945)) (node (lf 13624713411) (lf 7453232280287582666764) (lf 13624713411) (lf 13624713411)) (node (lf 130857051963562) (lf 909834889216999492) (lf 130857051963562) (lf 130857051963562)) (lf 1080966172666970123)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116998270033264704) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8265006124671624773776) (lf 134699302060040) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 15369543813) (lf 7453367388276404027404) (lf 15369543813) (lf 15369543813)) (node (lf 17114718383) (lf 8781587036667273412678) (lf 17114718383) (lf 17114718383))) (node (node (lf 81000833945388945089052676) (lf 9150503880653881835548) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12550791339) (lf 134701181108260) (lf 12550791339) (lf 12550791339)) (node (lf 14027448519) (lf 8781559987581718446100) (lf 14027448519) (lf 14027448519)) (lf 69826438225983)) (node (node (lf 10134659219) (lf 1080983764853276726) (lf 10134659219) (lf 10134659219)) (node (lf 11879686289) (lf 7305577260705321746440) (lf 11879686289) (lf 11879686289)) (node (lf 2040021) (lf 7305676349792728727578) (lf 2040021) (lf 2040021)) (lf 3244337)) (node (node (lf 18143888236565) (lf 9150666036628746534988) (lf 18143888236565) (lf 18143888236565)) (node (lf 69823350956063) (lf 936823496263729160) (lf 69823350956063) (lf 69823350956063)) (node (lf 1876069) (lf 909828290939273254) (lf 1876069) (lf 1876069)) (lf 1116978478823964700))) (node (node (node (lf 1089541) (lf 1144030862645379156) (lf 1089541) (lf 1089541)) (node (lf 12013887651) (lf 1103472078591655956) (lf 12013887651) (lf 12013887651)) (node (lf 1712325) (lf 7305586274501646270484) (lf 1712325) (lf 1712325)) (lf 132507124760752)) (node (node (lf 253969) (lf 864785690750533676) (lf 253969) (lf 253969)) (node (lf 95119232770189) (lf 134701583761450) (lf 95119232770189) (lf 95119232770189)) (node (lf 12396644407632502292496) (lf 828753600967917590) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 3260675)) (node (node (lf 696341) (lf 7822284280641524072506) (lf 696341) (lf 696341)) (node (lf 12550824099) (lf 8191029983444245594120) (lf 12550824099) (lf 12550824099)) (node (lf 122060489179290) (lf 7674755346455666966554) (lf 122060489179290) (lf 122060489179290)) (lf 3293511)) (node (node (lf 103914386137229) (lf 8855473099850629562452) (lf 103914386137229) (lf 103914386137229)) (node (lf 9371810785588751483038) (lf 8781316788803793485836) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 131407143526599) (lf 828759099868315690) (lf 131407143526599) (lf 131407143526599)) (lf 112159514787894))) (node (node (node (lf 13221601413) (lf 1117015862219309152) (lf 13221601413) (lf 13221601413)) (node (lf 88859811120685952352403462) (lf 1103475377260806166) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14698537163) (lf 6272613642368306118676) (lf 14698537163) (lf 14698537163)) (lf 1859795)) (node (node (lf 1433735) (lf 8265096202707324796972) (lf 1433735) (lf 1433735)) (node (lf 4228243499) (lf 134706147819630) (lf 4228243499) (lf 4228243499)) (node (lf 16174948497) (lf 101165136936982) (lf 16174948497) (lf 16174948497)) (lf 3326221)) (node (node (lf 86871553228934) (lf 9372062984415078187066) (lf 86871553228934) (lf 86871553228934)) (node (lf 32439015923739) (lf 720650714149552136) (lf 32439015923739) (lf 32439015923739)) (node (lf 140202833862863) (lf 999900283084193824) (lf 140202833862863) (lf 140202833862863)) (lf 3318163)) (node (node (lf 6375858207) (lf 9372063002007264231514) (lf 6375858207) (lf 6375858207)) (node (lf 869299194305118384) (lf 8781343810401557757964) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 66528037642341) (lf 909828291610361904) (lf 66528037642341) (lf 66528037642341)) (lf 136348502523958))) (node (node (node (lf 1187977) (lf 1144050653250650119) (lf 1187977) (lf 1187977)) (node (lf 101166211170440) (lf 134702523744288) (lf 101166211170440) (lf 101166211170440)) (node (lf 114362968260804) (lf 828759098391920660) (lf 114362968260804) (lf 114362968260804)) (lf 7986798647)) (node (node (lf 5436219409) (lf 954868679756480566) (lf 5436219409) (lf 5436219409)) (node (lf 35737416622125) (lf 5460866824533992112136) (lf 35737416622125) (lf 35737416622125)) (node (lf 5704925252) (lf 6051252716781923729434) (lf 5704925252) (lf 5704925252)) (lf 3326241)) (node (node (lf 85232590831888008332066826) (lf 8855446067257749012544) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 855786745484361882) (lf 7305703361494888349704) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6510215200) (lf 855785095276511268) (lf 6510215200) (lf 6510215200)) (lf 774704907143184412)) (node (node (lf 6509830173) (lf 1103458883646619656) (lf 6509830173) (lf 6509830173)) (node (lf 14161633475) (lf 7010528436916257636364) (lf 14161633475) (lf 14161633475)) (node (lf 62129856897071) (lf 108864000032838) (lf 62129856897071) (lf 62129856897071)) (lf 1144016568389681163)))) (node (node (node (node (lf 1335429) (lf 1035940071326973963) (lf 1335429) (lf 1335429)) (node (lf 2617548835) (lf 1103466580496564236) (lf 2617548835) (lf 2617548835)) (node (lf 5302181955) (lf 7674755338759085572108) (lf 5302181955) (lf 5302181955)) (node (lf 1974385) (lf 936859780147445834) (lf 1974385) (lf 1974385))) (node (node (lf 95118293082253) (lf 8855392004271011168284) (lf 95118293082253) (lf 95118293082253)) (node (lf 26941055131685) (lf 1103486373450989606) (lf 26941055131685) (lf 26941055131685)) (node (lf 14966972619) (lf 8191048005539336503318) (lf 14966972619) (lf 14966972619)) (lf 140204310388959)) (node (node (lf 10403111059) (lf 1080987063388209206) (lf 10403111059) (lf 10403111059)) (node (lf 132503030833297) (lf 5682272789415183171592) (lf 132503030833297) (lf 132503030833297)) (node (lf 52232909840411) (lf 765696606027989018) (lf 52232909840411) (lf 52232909840411)) (lf 3211583)) (node (node (lf 17594132414484) (lf 8486484175180238897236) (lf 17594132414484) (lf 17594132414484)) (node (lf 96114251527134608588390430) (lf 6051198665889813790732) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 55531914428452) (lf 1071957877524906022) (lf 55531914428452) (lf 55531914428452)) (lf 864785690750451723))) (node (node (node (lf 4630585349) (lf 1035947767908483083) (lf 4630585349) (lf 4630585349)) (node (lf 6778363941) (lf 134702523645972) (lf 6778363941) (lf 6778363941)) (node (lf 114362498449544) (lf 675621314945531924) (lf 114362498449544) (lf 114362498449544)) (lf 974931)) (node (node (lf 647199) (lf 1008900880973873196) (lf 647199) (lf 647199)) (node (lf 103915460010125) (lf 1103490772168654896) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027448525) (lf 747680008495218710) (lf 14027448525) (lf 14027448525)) (lf 3350935)) (node (node (lf 85771907383428) (lf 9150539925943575281722) (lf 85771907383428) (lf 85771907383428)) (node (lf 409620) (lf 6272586614173472079880) (lf 409620) (lf 409620)) (node (lf 53332690034767) (lf 936833391868379162) (lf 53332690034767) (lf 53332690034767)) (lf 3244363)) (node (node (lf 846763051944411276) (lf 9372062998708729348180) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 35738356162593) (lf 5903651734897633214476) (lf 35738356162593) (lf 35738356162593)) (node (lf 135805726941351) (lf 909828291207708714) (lf 135805726941351) (lf 135805726941351)) (lf 119855827861558))) (node (node (node (lf 73735) (lf 1035953265466703883) (lf 73735) (lf 73735)) (node (lf 11879637157) (lf 1103490770423824406) (lf 11879637157) (lf 11879637157)) (node (lf 44535388921925) (lf 7305631310497920057364) (lf 44535388921925) (lf 44535388921925)) (lf 2040053)) (node (node (lf 1695919) (lf 8486484153190006341676) (lf 1695919) (lf 1695919)) (node (lf 7449600047) (lf 134703328591940) (lf 7449600047) (lf 7449600047)) (node (lf 696403) (lf 7453367393773962166294) (lf 696403) (lf 696403)) (lf 3260687)) (node (node (lf 1543675913) (lf 8265096213702441074752) (lf 1543675913) (lf 1543675913)) (node (lf 32438948806682) (lf 6272640657369000624136) (lf 32438948806682) (lf 32438948806682)) (node (lf 1144037465621479630) (lf 7674755349754201849888) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3342697)) (node (node (lf 14966595743) (lf 9150666047623862812768) (lf 14966595743) (lf 14966595743)) (node (lf 869298094524989600) (lf 7305631306099873546252) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 16040878283) (lf 7674755358550294872112) (lf 16040878283) (lf 16040878283)) (lf 139646432886795))) (node (node (node (lf 352267) (lf 9150359765465805717532) (lf 352267) (lf 352267)) (node (lf 32438747504683) (lf 1103492970118201376) (lf 32438747504683) (lf 32438747504683)) (node (lf 114362968211596) (lf 891813891221798932) (lf 114362968211596) (lf 114362968211596)) (lf 17114783975)) (node (node (lf 14026940557) (lf 1116998268757737526) (lf 14026940557) (lf 14026940557)) (node (lf 11215908654132681342992) (lf 6124949611188743929864) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14295802005) (lf 7010483408616565243930) (lf 14295802005) (lf 14295802005)) (lf 3162407)) (node (node (lf 102815008792731) (lf 9150611986836148224064) (lf 102815008792731) (lf 102815008792731)) (node (lf 12953559213) (lf 909828288926007304) (lf 12953559213) (lf 12953559213)) (node (lf 15101206689) (lf 7453340379872779288612) (lf 15101206689) (lf 15101206689)) (lf 864776894657298443)) (node (node (lf 6510092321) (lf 1103469878763061256) (lf 6510092321) (lf 6510092321)) (node (lf 55530505150531) (lf 765688909446594572) (lf 55530505150531) (lf 55530505150531)) (node (lf 13503584176538181550126) (lf 111063023288394) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 954868683179196480))))) (node (node (node (node (node (lf 155653) (lf 1026926274868150283) (lf 155653) (lf 155653)) (node (lf 106113677893777) (lf 134702523547656) (lf 106113677893777) (lf 106113677893777)) (node (lf 11953940561512599404548) (lf 882806691430170636) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 140203907735783) (lf 7674755366246876266558) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1663115) (lf 1116978477548355612) (lf 1663115) (lf 1663115)) (node (lf 10994520702000933650442) (lf 1103475378200330276) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 7449747535) (lf 7453340371076686266388) (lf 7449747535) (lf 7449747535)) (lf 991350)) (node (node (lf 14027071633) (lf 1035944469373550646) (lf 14027071633) (lf 14027071633)) (node (lf 11879702701) (lf 630578721601978376) (lf 11879702701) (lf 11879702701)) (node (lf 64877494943814) (lf 828752501724708890) (lf 64877494943814) (lf 64877494943814)) (lf 3162411)) (node (node (lf 120409073901723) (lf 9150566957436944203852) (lf 120409073901723) (lf 120409073901723)) (node (lf 35738356244535) (lf 7453367386077380771848) (lf 35738356244535) (lf 35738356244535)) (node (lf 15504023779) (lf 828755801064947750) (lf 15504023779) (lf 15504023779)) (lf 981870490002604060))) (node (node (node (lf 1204363) (lf 1008922873824018516) (lf 1204363) (lf 1204363)) (node (lf 11208532131) (lf 134702523580428) (lf 11208532131) (lf 11208532131)) (node (lf 1035941177349128326) (lf 5903633724897170210836) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 62129789796432) (lf 1071978764487688286) (lf 62129789796432) (lf 62129789796432))) (node (node (lf 112711552835717) (lf 9371927859933582409756) (lf 112711552835717) (lf 112711552835717)) (node (lf 26391299309604) (lf 1103503965637296166) (lf 26391299309604) (lf 26391299309604)) (node (lf 1712209) (lf 7305631311597431685142) (lf 1712209) (lf 1712209)) (lf 140204243140798)) (node (node (lf 7748434236364146507923) (lf 1117018059967332406) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8855301943827497320592) (lf 6493929528659879837704) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 423388398255423514) (lf 909828290133966874) (lf 423388398255423514) (lf 423388398255423514)) (lf 3178821)) (node (node (lf 88521223397517) (lf 8486511196778003169364) (lf 88521223397517) (lf 88521223397517)) (node (lf 140200686117039) (lf 7010429357724455305228) (lf 140200686117039) (lf 140200686117039)) (node (lf 1892455) (lf 7674755353052736733222) (lf 1892455) (lf 1892455)) (lf 1116987273641295883))) (node (node (node (lf 4630683653) (lf 1144034161448697946) (lf 4630683653) (lf 4630683653)) (node (lf 15369347237) (lf 1103496267847827476) (lf 15369347237) (lf 15369347237)) (node (lf 12175202411205714526218) (lf 6493947549655459119124) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 2023669)) (node (node (lf 1302673) (lf 7822284272944942678060) (lf 1302673) (lf 1302673)) (node (lf 846773498580074636) (lf 1103512762401538096) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 15101206733) (lf 828759098526138390) (lf 15101206733) (lf 15101206733)) (lf 3293449)) (node (node (lf 116558702747780) (lf 9150593969139103825978) (lf 116558702747780) (lf 116558702747780)) (node (lf 531458844581576726) (lf 693629116385280008) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 69825498701855) (lf 7453232291282698944544) (lf 69825498701855) (lf 69825498701855)) (lf 3211601)) (node (node (lf 4228128799) (lf 9371954915616207143002) (lf 4228128799) (lf 4228128799)) (node (lf 106115691421857) (lf 828747003226963980) (lf 106115691421857) (lf 106115691421857)) (node (lf 1071983720075411622) (lf 7453376411968333201450) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 123154631229494))) (node (node (node (lf 1237127) (lf 1117019159478976523) (lf 1237127) (lf 1237127)) (node (lf 12416508041) (lf 1103475377529241626) (lf 12416508041) (lf 12416508041)) (node (lf 43985633099788) (lf 7453223277486374420500) (lf 43985633099788) (lf 43985633099788)) (lf 8121147495)) (node (node (lf 3288473613) (lf 9150666019036560490540) (lf 3288473613) (lf 3288473613)) (node (lf 11745452199) (lf 1103496271471706186) (lf 11745452199) (lf 11745452199)) (node (lf 14698586323) (lf 7674755344256643710998) (lf 14698586323) (lf 14698586323)) (lf 3244315)) (node (node (lf 2147663880) (lf 9371900858127027437632) (lf 2147663880) (lf 2147663880)) (node (lf 105015911276699) (lf 7674593206973476683784) (lf 105015911276699) (lf 105015911276699)) (node (lf 1144036915530023070) (lf 7453232293481722200100) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3342703)) (node (node (lf 14966579351) (lf 9371981942711529554020) (lf 14966579351) (lf 14966579351)) (node (lf 5570617411) (lf 6272640659568023879692) (lf 5570617411) (lf 5570617411)) (node (lf 15973761194) (lf 909831590682116158) (lf 15973761194) (lf 15973761194)) (lf 981886982677020730)))) (node (node (node (node (lf 548875) (lf 1080969471201902603) (lf 548875) (lf 548875)) (node (lf 864779649745649808) (lf 1103492968507588616) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 14295867589) (lf 101164465848332) (lf 14295867589) (lf 14295867589)) (node (lf 16040911055) (lf 909835983359918150) (lf 16040911055) (lf 16040911055))) (node (node (lf 42334217674757) (lf 8043645193033766928412) (lf 42334217674757) (lf 42334217674757)) (node (lf 11611234467) (lf 1103490771363348516) (lf 11611234467) (lf 11611234467)) (node (lf 7449731143) (lf 7674755343157132083220) (lf 7449731143) (lf 7449731143)) (lf 2007229)) (node (node (lf 1812111379) (lf 1008926169741606966) (lf 1812111379) (lf 1812111379)) (node (lf 16174686383) (lf 6493920521460625080328) (lf 16174686383) (lf 16174686383)) (node (lf 531476438579724310) (lf 6494019610548032061466) (lf 531476438579724310) (lf 531476438579724310)) (lf 3309867)) (node (node (lf 8043618172539944263818) (lf 9150611993433217990732) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 35738356211743) (lf 8191264170624869285896) (lf 35738356211743) (lf 35738356211743)) (node (lf 1892579) (lf 855785095410728998) (lf 1892579) (lf 1892579)) (lf 1035913683047514123))) (node (node (node (lf 1597587) (lf 1117009264881107028) (lf 1597587) (lf 1597587)) (node (lf 11476983971) (lf 134699570495500) (lf 11476983971) (lf 11476983971)) (node (lf 1712327) (lf 6493929535256949604372) (lf 1712327) (lf 1712327)) (lf 132507191877809)) (node (node (lf 7527046280383705464964) (lf 9150620974244193681436) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 97318390292645) (lf 134702523826218) (lf 97318390292645) (lf 97318390292645)) (node (lf 62128917192781) (lf 8781370837496880168982) (lf 62128917192781) (lf 62128917192781)) (lf 3195139)) (node (node (lf 237589) (lf 1117024657037197366) (lf 237589) (lf 237589)) (node (lf 417827) (lf 7305586267904576503816) (lf 417827) (lf 417827)) (node (lf 120410684874907) (lf 8191210137324945391642) (lf 120410684874907) (lf 120410684874907)) (lf 3162439)) (node (node (lf 88521223348365) (lf 8486529211176512684116) (lf 88521223348365) (lf 88521223348365)) (node (lf 864796144299262110) (lf 7674512144379207122956) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 61029808365607) (lf 8191291208715307974694) (lf 61029808365607) (lf 61029808365607)) (lf 102263909990454))) (node (node (node (lf 11074084997) (lf 1117015860944044039) (lf 11074084997) (lf 11074084997)) (node (lf 10846928735012479320070) (lf 1103469879702585366) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 13893214411) (lf 7453178241490100633620) (lf 13893214411) (lf 13893214411)) (lf 2023651)) (node (node (lf 1433739) (lf 9150503889449974857772) (lf 1433739) (lf 1433739)) (node (lf 4228259887) (lf 134704134553680) (lf 4228259887) (lf 4228259887)) (node (lf 132505178579089) (lf 909828289865531414) (lf 132505178579089) (lf 132505178579089)) (lf 3244301)) (node (node (lf 450583) (lf 8855473085556978401338) (lf 450583) (lf 450583)) (node (lf 1531963) (lf 7305631303900850290696) (lf 1531963) (lf 1531963)) (node (lf 123710025195727) (lf 855785095008075808) (lf 123710025195727) (lf 123710025195727)) (lf 3342673)) (node (node (lf 6375596059) (lf 9371981937213971415130) (lf 6375596059) (lf 6375596059)) (node (lf 106115557171361) (lf 7674539165976971395084) (lf 106115557171361) (lf 106115557171361)) (node (lf 62129454243941) (lf 8781559999676346351658) (lf 62129454243941) (lf 62129454243941)) (lf 126453166161974))) (node (node (node (lf 1140924421) (lf 1117024657037197323) (lf 1140924421) (lf 1140924421)) (node (lf 12416589961) (lf 1103472079396962336) (lf 12416589961) (lf 12416589961)) (node (lf 114912724082829) (lf 8191102047635353419796) (lf 114912724082829) (lf 114912724082829)) (lf 1040503)) (node (node (lf 5435957257) (lf 981886979388424246) (lf 5435957257) (lf 5435957257)) (node (lf 16040452263) (lf 1103512764549021776) (lf 16040452263) (lf 16040452263)) (node (lf 14698569875) (lf 936831192845123606) (lf 14698569875) (lf 14698569875)) (lf 3178785)) (node (node (lf 50031738740763) (lf 9371927879724791709760) (lf 50031738740763) (lf 50031738740763)) (node (lf 855787295844221082) (lf 7305676339897124077576) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 6510329888) (lf 828759099465662500) (lf 6510329888) (lf 6510329888)) (lf 126452897726475)) (node (node (lf 6509830175) (lf 9372026979807314968678) (lf 6509830175) (lf 6509830175)) (node (lf 13624729795) (lf 747674510937079820) (lf 13624729795) (lf 13624729795)) (node (lf 1957999) (lf 936856486981271620) (lf 1957999) (lf 1957999)) (lf 1116994971229945914)))) (node (node (node (node (lf 1106053) (lf 1144019867529101376) (lf 1106053) (lf 1106053)) (node (lf 1008911880453079184) (lf 1103512759717183496) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 125908377247941) (lf 7453376395475658784780) (lf 125908377247941) (lf 125908377247941)) (node (lf 140203773452495) (lf 999907975907491910) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 81000834017446539126980612) (lf 8043735265026314502172) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12550758563) (lf 1103512761596231716) (lf 12550758563) (lf 12550758563)) (node (lf 14966989007) (lf 5903651740395191353366) (lf 14966989007) (lf 14966989007)) (lf 69826908110942)) (node (node (lf 10403094675) (lf 1117012562409111606) (lf 10403094675) (lf 10403094675)) (node (lf 16174686381) (lf 7453151213295266594824) (lf 16174686381) (lf 16174686381)) (node (lf 2040033) (lf 7453250302382673575962) (lf 2040033) (lf 2040033)) (lf 3260721)) (node (node (lf 18143888236557) (lf 9372062994310682837068) (lf 18143888236557) (lf 18143888236557)) (node (lf 69823216705591) (lf 5534689831825006821388) (lf 69823216705591) (lf 69823216705591)) (node (lf 57731139018789) (lf 936849888703545382) (lf 57731139018789) (lf 57731139018789)) (lf 1144000075715018763))) (node (node (node (lf 872488965) (lf 1008926169741606923) (lf 872488965) (lf 872488965)) (node (lf 15235113123) (lf 1103473178103300116) (lf 15235113123) (lf 15235113123)) (node (lf 14027366537) (lf 7453160227091591118868) (lf 14027366537) (lf 14027366537)) (lf 132507124760752)) (node (node (lf 647185) (lf 918828887084285996) (lf 647185) (lf 647185)) (node (lf 103915728511141) (lf 134702523875376) (lf 103915728511141) (lf 103915728511141)) (node (lf 12396716465226540220432) (lf 7305658333195195957270) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 3293443)) (node (node (lf 5704491029) (lf 9150449853951027707962) (lf 5704491029) (lf 5704491029)) (node (lf 12550824083) (lf 8781325793804024987656) (lf 12550824083) (lf 12550824083)) (node (lf 120410617757850) (lf 8191264180520473935898) (lf 120410617757850) (lf 120410617757850)) (lf 3342663)) (node (node (lf 720662262378037388) (lf 9150621005030519259220) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1144019871287591070) (lf 5682272791614206427148) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 131407143526567) (lf 7010555475006696325162) (lf 131407143526567) (lf 131407143526567)) (lf 116557292929078))) (node (node (node (lf 11074183301) (lf 1144037459715145824) (lf 11074183301) (lf 11074183301)) (node (lf 11745419427) (lf 1103478675795738646) (lf 11745419427) (lf 11745419427)) (node (lf 14698504387) (lf 6493974571253223391252) (lf 14698504387) (lf 14698504387)) (lf 1859763)) (node (node (lf 1695879) (lf 8855392013067104190508) (lf 1695879) (lf 1695879)) (node (lf 7449468971) (lf 1103492972131467326) (lf 7449468971) (lf 7449468971)) (node (lf 132506252353681) (lf 1071957876451164182) (lf 132506252353681) (lf 132506252353681)) (lf 3162383)) (node (node (lf 10134634630) (lf 7822338327135587500096) (lf 10134634630) (lf 10134634630)) (node (lf 34088820293674) (lf 7305649318299359805448) (lf 34088820293674) (lf 34088820293674)) (node (lf 140202833862815) (lf 7453340377673756033056) (lf 140202833862815) (lf 140202833862815)) (lf 3178857)) (node (node (lf 10805829787) (lf 9150612004428334268512) (lf 10805829787) (lf 10805829787)) (node (lf 869299194305118368) (lf 6272613637970259607564) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1621357445551800420) (lf 101166881767472) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 136347495350283))) (node (node (node (lf 1138699) (lf 1144050653854679160) (lf 1138699) (lf 1138699)) (node (lf 101166882275464) (lf 1103486373048336416) (lf 101166882275464) (lf 101166882275464)) (node (lf 936861435992506508) (lf 7010555462912068419604) (lf 936861435992506508) (lf 936861435992506508)) (lf 974903)) (node (node (lf 9731940489) (lf 981890277923356726) (lf 9731940489) (lf 9731940489)) (node (lf 35737416605713) (lf 5534653800828964536328) (lf 35737416605713) (lf 35737416605713)) (node (lf 5704925204) (lf 6272613645666841002010) (lf 5704925204) (lf 5704925204)) (lf 3178789)) (node (node (lf 85232590957989897477251082) (lf 9150593972437638709312) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12953559227) (lf 7453277314084833198088) (lf 12953559227) (lf 12953559227)) (node (lf 15101321425) (lf 891813892295540772) (lf 15101321425) (lf 15101321425)) (lf 85765531074571)) (node (node (lf 53330676293661) (lf 1103463281693196296) (lf 53330676293661) (lf 53330676293661)) (node (lf 15235375299) (lf 7305676342096147333132) (lf 15235375299) (lf 15235375299)) (node (lf 69826572574799) (lf 1071965575314260038) (lf 69826572574799) (lf 69826572574799)) (lf 1144016569262653498)))) (node (node (node (node (lf 1597573) (lf 1080976070084001868) (lf 1597573) (lf 1597573)) (node (lf 2885984291) (lf 1103472078054785036) (lf 2885984291) (lf 2885984291)) (node (lf 56630151012419) (lf 8191264172823892541452) (lf 56630151012419) (lf 56630151012419)) (node (lf 62129856913489) (lf 8781587038866296668234) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 112710479126669) (lf 9150539909450900865052) (lf 112710479126669) (lf 112710479126669)) (node (lf 26941055131661) (lf 1103489671985922086) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040714443) (lf 6125039690877872898070) (lf 16040714443) (lf 16040714443)) (lf 140204310257855)) (node (node (lf 12013723795) (lf 1117015860944044086) (lf 12013723795) (lf 12013723795)) (node (lf 12953460881) (lf 5903633718300100444168) (lf 12953460881) (lf 12953460881)) (node (lf 51683154083914) (lf 8781415875692177211418) (lf 51683154083914) (lf 51683154083914)) (lf 3244351)) (node (node (lf 17594132414476) (lf 8855419056655101018196) (lf 17594132414476) (lf 17594132414476)) (node (lf 96114251522628260181950494) (lf 6124985642184786214924) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 134155788370116) (lf 7453340380972290916390) (lf 134155788370116) (lf 134155788370116)) (lf 918828887084204043))) (node (node (node (lf 1409392645) (lf 1117012563415990362) (lf 1409392645) (lf 1409392645)) (node (lf 10773348923200854310916) (lf 1103486372243030036) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1663051) (lf 5903651739295679725588) (lf 1663051) (lf 1663051)) (lf 811091)) (node (node (lf 647215) (lf 1116987273641377836) (lf 647215) (lf 647215)) (node (lf 846773498580123812) (lf 1103492971191943216) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 123709085573325) (lf 8781397859094644441110) (lf 123709085573325) (lf 123709085573325)) (lf 3178761)) (node (node (lf 954848892909928580) (lf 9371900854828492554298) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 3355738132) (lf 7010456377123196321800) (lf 3355738132) (lf 3355738132)) (node (lf 69825498701915) (lf 8781587012478017601562) (lf 69825498701915) (lf 69825498701915)) (lf 3260747)) (node (node (lf 846764701413179532) (lf 8412724223781565628506) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 4362584112) (lf 6051225687487578062860) (lf 4362584112) (lf 4362584112)) (node (lf 131407143297191) (lf 101166479114282) (lf 131407143297191) (lf 131407143297191)) (lf 119852807667723))) (node (node (node (lf 188423) (lf 1117018059967332363) (lf 188423) (lf 188423)) (node (lf 12416508069) (lf 1103492969447112726) (lf 12416508069) (lf 12416508069)) (node (lf 44535388921869) (lf 7453205263087864905748) (lf 44535388921869) (lf 44535388921869)) (lf 2007269)) (node (node (lf 7600842271574581133446) (lf 9150566939844758159404) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11879702699) (lf 1103496271203270726) (lf 11879702699) (lf 11879702699)) (node (lf 6107603027) (lf 7453376400973216923670) (lf 6107603027) (lf 6107603027)) (lf 3293455)) (node (node (lf 2214780937) (lf 8412670166292385923136) (lf 2214780937) (lf 2214780937)) (node (lf 105016045559979) (lf 828753600028393480) (lf 105016045559979) (lf 105016045559979)) (node (lf 1008928926708908190) (lf 8191264183819008819232) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3162479)) (node (node (lf 10671579287) (lf 9372026976508780085344) (lf 10671579287) (lf 10671579287)) (node (lf 1597507) (lf 7453205258689818394636) (lf 1597507) (lf 1597507)) (node (lf 16040878251) (lf 8191264192615101841456) (lf 16040878251) (lf 16040878251)) (lf 139647305891894))) (node (node (node (lf 614411) (lf 864776894657511452) (lf 614411) (lf 614411)) (node (lf 32438613270563) (lf 1103496268653133856) (lf 32438613270563) (lf 32438613270563)) (node (lf 1695823) (lf 909828289731313684) (lf 1695823) (lf 1695823)) (lf 139654621749478)) (node (node (lf 10805715081) (lf 1117004865827602486) (lf 10805715081) (lf 10805715081)) (node (lf 11216124826914795126800) (lf 7010393326728413020168) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1098995421161226388) (lf 7305631313796454940698) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3211559)) (node (node (lf 120407194837147) (lf 9150620994035402981440) (lf 120407194837147) (lf 120407194837147)) (node (lf 12953559197) (lf 7305766411889671651336) (lf 12953559197) (lf 12953559197)) (node (lf 123709957996704) (lf 7453376408669798318116) (lf 123709957996704) (lf 123709957996704)) (lf 864776899690758172)) (node (node (lf 87046201075363972919820304) (lf 1103472077786349576) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 55531042086981) (lf 828759097855049740) (lf 55531042086981) (lf 55531042086981)) (node (lf 16175194343) (lf 122058139566174) (lf 16175194343) (lf 16175194343)) (lf 954868679756480523))))) (node (node (node (node (node (lf 286725) (lf 1035933476472012864) (lf 286725) (lf 286725)) (node (lf 123705863938193) (lf 1103486371437723656) (lf 123705863938193) (lf 123705863938193)) (node (lf 11953940565910645915652) (lf 891813890684928012) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 140203907735759) (lf 8191264200311683235902) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1155085) (lf 8043618171436002656284) (lf 1155085) (lf 1155085)) (node (lf 102816082665643) (lf 1103478676735262756) (lf 102816082665643) (lf 102816082665643)) (node (lf 5302214727) (lf 7453367392674450538516) (lf 5302214727) (lf 5302214727)) (lf 991336)) (node (node (lf 14027202705) (lf 1080980466318344246) (lf 14027202705) (lf 14027202705)) (node (lf 106114751783085) (lf 5534689829625983565832) (lf 106114751783085) (lf 106114751783085)) (node (lf 64877494943766) (lf 7453223280784909303834) (lf 64877494943766) (lf 64877494943766)) (lf 3195179)) (node (node (lf 120409073868947) (lf 9150593979034708475980) (lf 120409073868947) (lf 120409073868947)) (node (lf 35738356244527) (lf 7453376393276635529224) (lf 35738356244527) (lf 35738356244527)) (node (lf 1876195) (lf 7453250308979743342630) (lf 1876195) (lf 1876195)) (lf 1008892084880637963))) (node (node (node (lf 1335435) (lf 1035944471588290644) (lf 1335435) (lf 1335435)) (node (lf 11476967587) (lf 1103486371706159116) (lf 11476967587) (lf 11476967587)) (node (lf 14027382981) (lf 6051207677487115059220) (lf 14027382981) (lf 14027382981)) (lf 62129789796400)) (node (node (lf 112711552966797) (lf 8486511165991677591580) (lf 112711552966797) (lf 112711552966797)) (node (lf 26391299309580) (lf 134701315325990) (lf 26391299309580) (lf 26391299309580)) (node (lf 53331750412365) (lf 7453205264187376533526) (lf 53331750412365) (lf 53331750412365)) (lf 140203706269886)) (node (node (lf 1220629) (lf 1080990361923141686) (lf 1220629) (lf 1220629)) (node (lf 1466419) (lf 828744803935240200) (lf 1466419) (lf 1466419)) (node (lf 122610245066955) (lf 999900282681540634) (lf 122610245066955) (lf 122610245066955)) (lf 3195205)) (node (node (lf 86322065875085) (lf 8855446078252865290324) (lf 86322065875085) (lf 86322065875085)) (node (lf 140200686117023) (lf 7231790286609372577804) (lf 140200686117023) (lf 140200686117023)) (node (lf 61029942616135) (lf 8191264187117543702566) (lf 61029942616135) (lf 61029942616135)) (lf 1116987274916986924))) (node (node (node (lf 4630814725) (lf 1035951068658057312) (lf 4630814725) (lf 4630814725)) (node (lf 15369281669) (lf 134700107366420) (lf 15369281669) (lf 15369281669)) (node (lf 12175256455500821782538) (lf 828747003763834900) (lf 12175256455500821782538) (lf 12175256455500821782538)) (lf 2007267)) (node (node (lf 1433745) (lf 9150449846254446313516) (lf 1433745) (lf 1433745)) (node (lf 1433647) (lf 134703329247300) (lf 1433647) (lf 1433647)) (node (lf 16174948557) (lf 7453277321781414592534) (lf 16174948557) (lf 16174948557)) (lf 3326217)) (node (node (lf 3691175955) (lf 8486529196882861523002) (lf 3691175955) (lf 3691175955)) (node (lf 531454995955236886) (lf 6125039683181291503624) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 6376087631) (lf 7453250305681208459296) (lf 6376087631) (lf 6376087631)) (lf 3244369)) (node (node (lf 6375612447) (lf 8486529214475047567450) (lf 6375612447) (lf 6375612447)) (node (lf 106115691389105) (lf 7010456379322219577356) (lf 106115691389105) (lf 106115691389105)) (node (lf 1108012517094375590) (lf 7674755355251759988778) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 125353654517814))) (node (node (node (lf 1368199) (lf 1117019160754192486) (lf 1368199) (lf 1368199)) (node (lf 12416589989) (lf 134702523695130) (lf 12416589989) (lf 12416589989)) (node (lf 42336164282380) (lf 7674584206371291693076) (lf 42336164282380) (lf 42336164282380)) (lf 991351)) (node (node (lf 5435957261) (lf 9372062976718496792620) (lf 5435957261) (lf 5435957261)) (node (lf 12819226795) (lf 1103503968053215306) (lf 12819226795) (lf 12819226795)) (node (lf 14295916739) (lf 8191264178321450680342) (lf 14295916739) (lf 14295916739)) (lf 3277083)) (node (node (lf 2147647496) (lf 8265123235300205346880) (lf 2147647496) (lf 2147647496)) (node (lf 105015911211163) (lf 8191102041038283653128) (lf 105015911211163) (lf 105015911211163)) (node (lf 1843297) (lf 828755800930730020) (lf 1843297) (lf 1843297)) (lf 3252619)) (node (node (lf 14966841503) (lf 9150666049822886068324) (lf 14966841503) (lf 14966841503)) (node (lf 6644392003) (lf 828753600296828940) (lf 6644392003) (lf 6644392003)) (node (lf 15973564586) (lf 999903583229689918) (lf 15973564586) (lf 15973564586)) (lf 1035930175722176523)))) (node (node (node (node (lf 286739) (lf 1116998269764829248) (lf 286739) (lf 286739)) (node (lf 1008894837821505680) (lf 1103496267042521096) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 15369609413) (lf 7231979437793722482700) (lf 15369609413) (lf 15369609413)) (node (lf 16040911023) (lf 8781560015069509140550) (lf 16040911023) (lf 16040911023))) (node (node (lf 42334217805837) (lf 8486367050803601473564) (lf 42334217805837) (lf 42334217805837)) (node (lf 12550774955) (lf 1103492970386636836) (lf 12550774955) (lf 12550774955)) (node (lf 7449862223) (lf 8191264177221939052564) (lf 7449862223) (lf 7449862223)) (lf 1999036)) (node (node (lf 1812127763) (lf 1026940568519524406) (lf 1812127763) (lf 1812127763)) (node (lf 132504104607919) (lf 828743704423596040) (lf 132504104607919) (lf 132504104607919)) (node (lf 1843413) (lf 828755800259641370) (lf 1843413) (lf 1843413)) (lf 3178801)) (node (node (lf 8043618172539877081226) (lf 8855473095452583051340) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 69823350956087) (lf 909801898499457032) (lf 69823350956087) (lf 69823350956087)) (node (lf 1859779) (lf 882806693175001126) (lf 1859779) (lf 1859779)) (lf 1116978478555529244))) (node (node (node (lf 1597603) (lf 1117009263874179083) (lf 1597603) (lf 1597603)) (node (lf 12013854883) (lf 1103464382010146836) (lf 12013854883) (lf 12013854883)) (node (lf 14027382921) (lf 828744804740546580) (lf 14027382921) (lf 14027382921)) (lf 16175186128)) (node (node (lf 7527046286980976582794) (lf 9150666010240467468316) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 97318390292621) (lf 1103492970789290026) (lf 97318390292621) (lf 97318390292621)) (node (lf 53331750395921) (lf 828752501456273430) (lf 53331750395921) (lf 53331750395921)) (lf 3227907)) (node (node (lf 5704491029) (lf 1144046255204073526) (lf 5704491029) (lf 5704491029)) (node (lf 417811) (lf 7453160220494521352200) (lf 417811) (lf 417811)) (node (lf 122060489244874) (lf 7453367395972985421850) (lf 122060489244874) (lf 122060489244874)) (lf 3211591)) (node (node (lf 103914654638229) (lf 8855464092651374805076) (lf 103914654638229) (lf 103914654638229)) (node (lf 1144019871287689390) (lf 8191020978444014092300) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 61029808136231) (lf 999890383721447462) (lf 61029808136231) (lf 61029808136231)) (lf 105562176487478))) (node (node (node (lf 10000375941) (lf 1117015861950873696) (lf 10000375941) (lf 10000375941)) (node (lf 10847144907794593103878) (lf 1103472078725873686) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13758980291) (lf 6051252713483388846100) (lf 13758980291) (lf 13758980291)) (lf 2023635)) (node (node (lf 1695883) (lf 9371864818334892130348) (lf 1695883) (lf 1695883)) (node (lf 7449485359) (lf 134705074077790) (lf 7449485359) (lf 7449485359)) (node (lf 16175079633) (lf 936849887629803542) (lf 16175079633) (lf 16175079633)) (lf 3260685)) (node (node (lf 3691241495) (lf 9150620990736868098106) (lf 3691241495) (lf 3691241495)) (node (lf 34638576115739) (lf 7453205256490795139080) (lf 34638576115739) (lf 34638576115739)) (node (lf 140202833862875) (lf 909828290536620064) (lf 140202833862875) (lf 140202833862875)) (lf 3162463)) (node (node (lf 4228112407) (lf 9150666044325327929434) (lf 4228112407) (lf 4228112407)) (node (lf 106115557105825) (lf 8191048000041778364428) (lf 106115557105825) (lf 106115557105825)) (node (lf 66527500755045) (lf 855785096081817648) (lf 66527500755045) (lf 66527500755045)) (lf 131948911968267))) (node (node (node (lf 1188959098322862084) (lf 1117024658312331376) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 101166882275492) (lf 1103473178908606496) (lf 101166882275492) (lf 101166882275492)) (node (lf 112713566560397) (lf 7453250299084138692628) (lf 112713566560397) (lf 112713566560397)) (lf 8523800631)) (node (node (lf 3288604689) (lf 1008908577555300406) (lf 3288604689) (lf 3288604689)) (node (lf 16040583343) (lf 134705073422430) (lf 16040583343) (lf 16040583343)) (node (lf 1744981) (lf 999881587628425238) (lf 1744981) (lf 1744981)) (lf 3211553)) (node (node (lf 50031738707987) (lf 8412724209487914467392) (lf 50031738707987) (lf 50031738707987)) (node (lf 855787295844155546) (lf 7453250292487068925960) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 53332622835744) (lf 7010555471708161441828) (lf 53332622835744) (lf 53332622835744)) (lf 136348770959367)) (node (node (lf 53330676293663) (lf 9372063008604333998182) (lf 53330676293663) (lf 53330676293663)) (node (lf 14161600707) (lf 8781397853597086302220) (lf 14161600707) (lf 14161600707)) (node (lf 69826572574823) (lf 909835988728627270) (lf 69826572574823) (lf 69826572574823)) (lf 1116994970222805003)))) (node (node (node (node (lf 1138821) (lf 1144019866924613643) (lf 1138821) (lf 1138821)) (node (lf 1008911880453062800) (lf 1103463281961631756) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 8412670172895966150788) (lf 891789699013197836) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 140203773452463) (lf 8781650087062056714310) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 81000834017453136398098442) (lf 8265096193911231774748) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 6862972516324592599178) (lf 1103478676869480486) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16040730831) (lf 7010456384819777716246) (lf 16040730831) (lf 16040730831)) (lf 69826908110910)) (node (node (lf 12013707411) (lf 1144034160575987766) (lf 12013707411) (lf 12013707411)) (node (lf 106114751766673) (lf 8191020976244990836744) (lf 106114751766673) (lf 106114751766673)) (node (lf 16644833492) (lf 7674611231267590848538) (lf 16644833492) (lf 16644833492)) (lf 3309873)) (node (node (lf 15944730714125) (lf 8265123246295321624660) (lf 15944730714125) (lf 15944730714125)) (node (lf 96111964126363120197550110) (lf 5682263784414951669772) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 57181383442500) (lf 999900283486847014) (lf 57181383442500) (lf 57181383442500)) (lf 1144000076588236828))) (node (node (node (lf 1409359877) (lf 1008926172627337306) (lf 1409359877) (lf 1409359877)) (node (lf 1351717) (lf 1103475377126588436) (lf 1351717) (lf 1351717)) (node (lf 1613961) (lf 7674521155976508391444) (lf 1613961) (lf 1613961)) (lf 16174940336)) (node (node (lf 385035) (lf 954857684640120876) (lf 385035) (lf 385035)) (node (lf 97318390243469) (lf 1103486374122078256) (lf 97318390243469) (lf 97318390243469)) (node (lf 12396716473473078771728) (lf 7453232285785140805654) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 3318163)) (node (node (lf 117108525670547) (lf 9150503897146556252218) (lf 117108525670547) (lf 117108525670547)) (node (lf 102266595197074) (lf 5903651732698609958920) (lf 102266595197074) (lf 102266595197074)) (node (lf 1826911) (lf 909811794104107034) (lf 1826911) (lf 1826911)) (lf 3162443)) (node (node (lf 846764701413228692) (lf 9371981933915436531796) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1144019321196232862) (lf 828744804203675660) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 127008828350631) (lf 7453277332776530870314) (lf 127008828350631) (lf 127008828350631)) (lf 116553870131211))) (node (node (node (lf 13221666949) (lf 1144037459110920203) (lf 13221666949) (lf 13221666949)) (node (lf 15503515811) (lf 134702523662358) (lf 15503515811) (lf 15503515811)) (node (lf 8043708269824413548682) (lf 828750302298767380) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 1728691)) (node (node (lf 1433759) (lf 9150539918246993887276) (lf 1433759) (lf 1433759)) (node (lf 4228243495) (lf 134702925938750) (lf 4228243495) (lf 4228243495)) (node (lf 8855446076609906966672) (lf 7453340372176197894166) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 3211535)) (node (node (lf 10604437638) (lf 9150503900445091135552) (lf 10604437638) (lf 10604437638)) (node (lf 34088820293658) (lf 7453223270889304653832) (lf 34088820293658) (lf 34088820293658)) (node (lf 140202699612367) (lf 7453367399271520305184) (lf 140202699612367) (lf 140202699612367)) (lf 3228009)) (node (node (lf 10805829783) (lf 9371972933313251541088) (lf 10805829783) (lf 10805829783)) (node (lf 869299194305052832) (lf 828750301761896460) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1621361844068098150) (lf 7453340386469849055280) (lf 1621361844068098150) (lf 1621361844068098150)) (lf 136348770959414))) (node (node (node (lf 106507) (lf 1144050653250650123) (lf 106507) (lf 106507)) (node (lf 101166882259080) (lf 1103489671583268896) (lf 101166882259080) (lf 101166882259080)) (node (lf 114362968260748) (lf 7453277320681902964756) (lf 114362968260748) (lf 114362968260748)) (lf 17114800375)) (node (node (lf 10805715085) (lf 1008911876090232886) (lf 10805715085) (lf 10805715085)) (node (lf 62126769446957) (lf 5682227753418909384712) (lf 62126769446957) (lf 62126769446957)) (node (lf 46734747664404) (lf 6493974574551758274586) (lf 46734747664404) (lf 46734747664404)) (lf 3195173)) (node (node (lf 85232590957989897410068490) (lf 8486529200181396406336) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12685107373) (lf 855785093397463048) (lf 12685107373) (lf 12685107373)) (node (lf 15101321377) (lf 909828290805055524) (lf 15101321377) (lf 15101321377)) (lf 85771235541020)) (node (node (lf 4362346513) (lf 1103464381204840456) (lf 4362346513) (lf 4362346513)) (node (lf 8338874188302428700867) (lf 7453250294686092181516) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 13503521126143398363182) (lf 936859785516154954) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 918839882200645639)))) (node (node (node (node (lf 1138823) (lf 1117004865827602443) (lf 1138823) (lf 1138823)) (node (lf 3422855203) (lf 1103473177566429196) (lf 3422855203) (lf 3422855203)) (node (lf 6912860231) (lf 909804097522712588) (lf 6912860231) (lf 6912860231)) (node (lf 62129856913457) (lf 999910174930747466) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 112711552868493) (lf 9371900838335818137628) (lf 112711552868493) (lf 112711552868493)) (node (lf 24741897609229) (lf 1103490771497566246) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966972615) (lf 6493974572352735019030) (lf 14966972615) (lf 14966972615)) (lf 140203773386943)) (node (node (lf 14161207443) (lf 1144037459110920246) (lf 14161207443) (lf 14161207443)) (node (lf 16174817457) (lf 6051207670890045292552) (lf 16174817457) (lf 16174817457)) (node (lf 51683154083866) (lf 7453277323980437848090) (lf 51683154083866) (lf 51683154083866)) (lf 3277119)) (node (node (lf 15944663597068) (lf 9150566961834990714964) (lf 15944663597068) (lf 15944663597068)) (node (lf 106115691405487) (lf 6272559594774731063308) (lf 106115691405487) (lf 106115691405487)) (node (lf 134155788370084) (lf 7453367402570055188518) (lf 134155788370084) (lf 134155788370084)) (lf 981879282806915083))) (node (node (node (lf 2483134469) (lf 1117012562409111563) (lf 2483134469) (lf 2483134469)) (node (lf 11611185315) (lf 1103489670777962516) (lf 11611185315) (lf 11611185315)) (node (lf 50033081294923) (lf 6051225691885624573972) (lf 50033081294923) (lf 50033081294923)) (lf 811059)) (node (node (lf 81605370723245044590002182) (lf 7527109346167288709164) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 792728653582860428) (lf 1103496269726875696) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 132505178595533) (lf 828755799991205910) (lf 132505178595533) (lf 132505178595533)) (lf 3211529)) (node (node (lf 116558702747794) (lf 8412697184591615311930) (lf 116558702747794) (lf 116558702747794)) (node (lf 294932) (lf 7305604282303086018568) (lf 294932) (lf 294932)) (node (lf 6510338127) (lf 8781650062872800903194) (lf 6510338127) (lf 6510338127)) (lf 3293515)) (node (node (lf 1302559) (lf 8486511200076538052698) (lf 1302559) (lf 1302559)) (node (lf 4362584096) (lf 6125012663782550487052) (lf 4362584096) (lf 4362584096)) (node (lf 135805189808295) (lf 7453340383171314171946) (lf 135805189808295) (lf 135805189808295)) (lf 119856096297014))) (node (node (node (lf 319495) (lf 1117018061242564708) (lf 319495) (lf 319495)) (node (lf 11208532105) (lf 1103496267982045206) (lf 11208532105) (lf 11208532105)) (node (lf 42336231399437) (lf 8191075026037589147668) (lf 42336231399437) (lf 42336231399437)) (lf 2007253)) (node (node (lf 1187857) (lf 9150593961442522431532) (lf 1187857) (lf 1187857)) (node (lf 11879702695) (lf 1103503967784779846) (lf 11879702695) (lf 11879702695)) (node (lf 745555) (lf 8191246163922941165590) (lf 745555) (lf 745555)) (lf 3326223)) (node (node (lf 2214764553) (lf 8486457142587358347328) (lf 2214764553) (lf 2214764553)) (node (lf 105016045559963) (lf 7010510420318724866056) (lf 105016045559963) (lf 105016045559963)) (node (lf 1144037465621479582) (lf 909815092638990368) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3244399)) (node (node (lf 12819095707) (lf 9372063005305799114848) (lf 12819095707) (lf 12819095707)) (node (lf 4765294659) (lf 828752500785184780) (lf 4765294659) (lf 4765294659)) (node (lf 16040681643) (lf 909823888732012592) (lf 16040681643) (lf 16040681643)) (lf 864793387331960843))) (node (node (node (lf 1155211) (lf 954848888547098652) (lf 1155211) (lf 1155211)) (node (lf 90067113590792198824411146) (lf 134700912672800) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5436465227) (lf 999900282278887444) (lf 5436465227) (lf 5436465227)) (lf 2039929)) (node (node (lf 11879456905) (lf 981901273039798326) (lf 11879456905) (lf 11879456905)) (node (lf 91882494649641645491191824) (lf 7305541231908302716936) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 6376022039) (lf 7453205266386399789082) (lf 6376022039) (lf 6376022039)) (lf 3227943)) (node (node (lf 102814874558611) (lf 9150666030031676768320) (lf 102814874558611) (lf 102814874558611)) (node (lf 12684992669) (lf 7453340364479616499720) (lf 12684992669) (lf 12684992669)) (node (lf 1859683) (lf 7674755351953225105444) (lf 1859683) (lf 1859683)) (lf 954848888546885643)) (node (node (lf 106113677910173) (lf 1103473177297993736) (lf 106113677910173) (lf 106113677910173)) (node (lf 46734412128261) (lf 7010555458514021908492) (lf 46734412128261) (lf 46734412128261)) (node (lf 17114734831) (lf 130854232637544) (lf 17114734831) (lf 17114734831)) (lf 954868683447631936))))))
set_option maxRecDepth 524288 in
private def p29786 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3c340bb46e385ae072c03c8f8d1e1622cc7c88eb9021e05746a381db0aee084410a8191019205cc2b186e30d221dac38d839a91672dbc5808351053a23a44598fa386ee0dba785c05f039601e41dd8eb9021e3c2c5b78bf71a8e03ac01a8577042206440b98f970dc93c2e16b805f039601e41a88f0a9d730b5c02f807919822ee41a88e8b053a3ae41414f8d9f1a17a432686a49f4317fc3534f9f9f3e342c1a08c989f3f01e40e58f9b1f3b362c6c38cb717d60b341a8810f053a05dc1418ef79dee1b9a7cdc07900be0b5c1a08cc7165e33045dc80eb06a2088c01a82851f331c247cbc7670d8201ba7c9cd251bca3e2c7c98d929f2b1d4c3904f9185ae017c0e58f211f223a2a7c9c2d700be072c03c8dbb199a0d440878f0b9d1605dc78587009f231bfc3b3871c9f1f193c3524f8d8a6623d448b838b11da0dcc32a85e89f17364c7c4c34119991d0639187409f0f131c23946e18ed21b827c2c07701ca0a8401f80909f071d9c3b586f90dfe1c4411e824f1f03173417e4f7f805a105a7bec08103c23d8a7bdc5ab1d193de619586429eef075c0a84f7583ae03727b9c02f082d3b4e76982849ee319bc3214f6f893e172a7b6c2a101ca3a224f0c59513c13dae02f824e9ed303cc24180be9ecf09ac15e46db8db602fa7b2c107092603727b1c1071ec3125406e47318e6202527afc21b04993d7618580dc9eb70c3406e4f598c4212d27abc0fb03793d561a08e8a9ea71cb435e4f51832208327a7c29905f53d361f184489d473a8c05f4f4b85a23a2a7a4c1071e8d1ce63b587389e8f020c16e80dc9e8b03e406e46d580b602fc36a87690d7a01bc0038e8c86370c6c06e4f438206083a7a0c3d104193cfe03382df01b93cf601a80949e773b1c3844f3981d6121c3584f3788fe016c1f184209e6b016c2104f338e8612d2798c0f90c6d1b7e36f80be9e5f02fc796c6d50ed21af40374f2b8ad23c1a794cec70e8d1ac602d86b09e4f0a6c17d4f258daa02fa746ce8d049d3c6678c80be923f14e448f4f2380aa04ea790c351072d3c7e76387129e3b0eec1804f1b8ad212da751cea304a13c6636d871f8ec21c7a74ac013017e3a543564f178ea61c3278ac1131e2701940f281529e231d9c3944f0f82263b62786c7211e171d4c37447318e6202fa784c6d7017d3a5e1a880bf1d2e05c2720c0bf1c8212ca783c0bf096e390672086d49e0b0b8c3174f039d8e1b3213fc35104fd3c0626f85390a3d3bfe29c89d69dfb01ec13f4efb87160ef277cc0bf0a7607f277bc7610e153bd63a687230da53bce0488ef18e1a1d4c3684eef8502110438680130ea61ad2776c4dd09e93bae36e80be9cb30cac19d47058e0a396417d4ee984463aee75d8e8a9dcf13243194ee58cda3b8e2a086989dc30cc41ca83569dbf03dc7424edd892e037276dc0f50d753b6603281e302a13b5e1e480fd04193b5619583389da702fc74a87069da31da43824ecf83ce0372766c2230b5e094a765c0bf1d463a2a764c7670dfd3b1e3b386c09d8b159c0fe4ec3820a3b062bd82149d4f1c1c75382fc8d971dac3654e879d0e0bf275fc05101513af603d805f04463ac475dc2811d731bf475bc76b0e0d3a8e75186fe9d43017c75847358382065405f80930e631b543b486c88d7701fc02480a88d6f1cd405f86bb0dbd1aae37d87010d561adc35e87331d411b6636c80be8d6302fc36a86d90d561ac435e87311d433a840374eb58ece1cc2759c7010ea61cca758c223049d3abe0f18ead80ca055a755c1ad04193aa604882fb0d963a9e3b587109d4b021424880dc9d471d9c36c47178d6e1c5a750c00908413a1603f81ad1d093a7e3b086e69d233a4437d4e9d8ed21bea74dc76b0dc51cb63b4872c9d3305cc05f8e978dc63a563b586d6831b02040c64e9382260542748c7690d793a3e35b87009d1b1c0405f86b70db9063e040818e9d17088c126418f8236063a744c2fb1d0f02fc38787690da93a1602780a899c713ec0a04ce1894a11ca1d8c081031d0ebe1d880d7075d08c630286a2845f08bc1188658996b338c65a85a919c13a0e33b868b8cb60d243454e8183e615b204ec09d08f539fe0b5819a9cfb136c27a4e7b8cb61a2a115c22b006139e633786989cef07ec1df4e7589be147a739c1f5077d39c6252862e9cdf05341a24e6d8cee1a8a735c6751cd305342834e678c8e38da732c2e7052d398e20a84729cc3100c00987250ed21aa272fc66f071e0d0a72ec4db09e50ac611382b1052d38ee24f8e4693230e8c1b6498f822e04ea4c6c3ed1c75262e089813a931326244c585cd0ba626424c5c9930b9e263a4c4c98d131617444c44e5b85fa1bec72cc7690e1d395e1bb83709cab0314064855c9ca70dec3474e51819203641074e4f819e0354018422b845208ac32c4e4d81fa075c1064e4b8c5e18dc1718e4989460372723c1db0ab9391629e856e8e9f1da43a74217822604f2108c217018a0842721c3cf02060c92720c7690e8538fe17186189c77021424c84568abf02141f58e3a8ab7157c06c855a9c7b076c2bc84950ac138ee235849108ad38e61bf868e9c6f0df43474e35845a0a5a719c5bd1c55130626084d101b938c633386849c5f048c0c544e98cd21a12273c4e709d200c2716c331070a0d52715c22d05ca0962714c53909be1472713c2f70549) (ReplayFast.packedGroup 6 0xa1220dc07b00ca075c0a8802b004a0064085811318d6106c5f580e5053a00f40cb85479de60a0a20dc0fd1542106c7268e530d75106e07e807b032205c437286e70ece1d84394870b050a0a0c0088007043a0a646b280ad08b209242c9840f080a367a1eec3dd083636746eb8dbf0a8e34aa35ac29b04d635ea2a3c0790596379413585471af63824079829b1c0a3af421785ab1c05151e11182cb04d635ec704829b1d7a16ac1408e030e0e10bc3b58e050e22188c17e441b8836347c6c58db7198e01e40e58351021e0b5c1118341050a1b8c383870d0ed61d4c38d86e91e420e740b883b903e215240c88d4b1bba03f40ed820c88370b342a38e8b1d7634546608bf700f2072c0878341083635ac1358dba8837039402f821b054200fc12687010df61d4c3b486dd0d6a1b4438780bf0026025417e841b09523afe6e2842f1b8d3aee166807b04463aec64c8bb906a20a1438487070ece1dac37c86ff0e22333414e80e50446017c1358cb1007e3ac417e823d0b9a33a275dc341044601ec02f82cd1d7e2f2c14e8eba9d7f0d04111807b00be0b341a88f0a9d170b346c38d0b196e2fac03d81cb06a2017408780e5053a0a0c383870d0ed61d4c36b87110dd202fc0b88191032a351407e82fb077208340ed8da71ed2122c2facda5085e36822a3c2cd0bea017c7458d15198201e40e583410a8e351c0778dbb04d610e42188dcb1ad6371c6e2821b09023dea2a3cdbb0a8e03cc21c8dc68a8f043c03c805f1d7e372c38086fb0ea61da436e86e90e1e02fc23e8f19032205cc28c85471b9215dc7234f19809203d403f86bb01560a6417d82fd0772188c10884c51b8d3afe02f826b1ebe35aa745c2cd1d7e32641a0822300f6017c74586ff0ece1c24140829b1a0e09ac6924ebf844601ec02f82cd06a20a1438487070e1a1d9c3b587530dfe1c443748ebf01e63d54111805f059a3394674842f049e3b162d58cdc9d7f0d440e5805f059a3a2c7c583411d7e09ac6538cb107763c9a75fcf2d01ea1aec024807f01560a6413582bd19d20dec17e82110c46131467245f59a1617d407984391b4917d665b810f0396361c1a8807b059a17d40c881710dce1d843858285043a3a166b2826b1b2517d602480f500fe0b3435d80ab1d7e0a64383876b0e220bec17e83b9077635141088da9098a188c6d243dd87ba17d46ce8dd71a5636fc5bf8cd700be0b2c03c822301d607240ae815b1aaa321407b8e849d731a3c1bd820c9d0b06b474288e90532381c14087070ed61b5c3888f6905f638141dc8e3d8af60842371c0791d7117d61ee85f51b16361c5b18d0b196e01ec1a881cb021e1b8c0bb81711d8a38f2774c6910ab53b160c8807b059a03dc75f8ec511d2369a762c7070ed61b5c7cb4ebf80f601fc1428283043a0a6475f8d648dc70d4403d82cd0dc538f60ae8d448e4315242a38f1907391b8e37387610e160a0c0ae815b0532351476f8c6a8beb0f7403f805f05ae1b8c1a08c99198e2cbc6608079039603ac1a88223050a1c24383870d0ece1dac3a986c10dfe1b5c37787110e361ba412780bf0b4a11f439085191c7a339c7748ca707763c741cc82fb0c3617d43488299053633ac658861900a2031c06b80a90ac206447624ee9839603dc0ed8ee907720834796c079032206b40b8810d18693ba60ed82d707321a442bb85609c7b03ac05f8f690916339466e842719b600ec037472180f205dc0ba810b021a064461a804f02751b8e16b805f0dc62d0468a8c9900f6088c0ae8e8b19fe1bfc0ad8767189a1c2476f829905011b8e16b805f00f23cb403f8db719822dbc0ae80eb1a8e03dc6dd815b18de06b402780ab11d21b8c39082110af611cc27d814491d3076c2bb820e8dc723a47c643dd9f261b8c28c83dd1dd2362c6c38b631a162fac166807b06a2016c07581cb006a0a7414187070e1a1dac3a986d70e221c6c36880bf1e7a02440c881951a8a3e5c6d38e3d0772247a71ec2cd07320bfc34884a91c7a36927cbc0eb00b60b347cb4ee986823e6c64c43dd9f263ba47c986e300f2072c1ee8d8b1b0e2d8c65b8beb059a0d440758035053a0a0c383870d0ed61d4c38d86d11e420e74048815d0a920ee40c88d451b4e247e2bb821087bb072c03c805f05ae247c5ba8db7198e30041a88223021e038401a82850e121c1c3b3876b0d5e1bfc36b801304a602fc1ee841d0b4a11f46ec842580d2109248fc2d700be01e448f8f2d86a2088c785c2850e121d9c37f8e8a923f0b5c0e580790a3233045b78bf702ba03ac6a387211e1636ec01a8dc9123e1a9433b834a923f03ac0e582d702ba351c02f8079123e15ec6e38f2d1ed11c8616b81cb00f214641dc87211b923c2e0ed85771e161572390c2d700be072c03c854907361c843a986dd1f2f151c05f491f8a92247a7c9cd9d1bae34ac6df8b7f1822017c1658079044603ac01a829d1f320a02371cf9f0dc63ba66858d1f1796345402f82d700ee0a7477446e39f3e3e4c03c81cb1f3a072c03c82d70dc636dc66383510446043c75cc17711673bdc14246e385ae017c0e580790dc60ee445980eb1f223ae45fb815d006a351c0ad88e91e163e94348839b1f2e1c727d2c57703b6158a785c05f08fa127c2518ea31b8a16bc6e648e9879a0dbc2998e5911d922ce0e5807916de2cbc1a88f21021e)) (q (ReplayFast.packedGroup 6 0x151a38dc2851d6e1c6a75fc10d0dcd3af675984208e43074c390424f8592093a754c0771d511cc603b87309d1b017c7464ea380be3a8a39ac0e30e693ac603e8f388d57018435546e785a61b9a13fc07b04fd39962418f1a9c770b3478e4e3580fa3d323b5c0611d991da60348f648ecf120479a476580ee3cf23b1c2d11d7901be02d806e82e301e40b8424d80be093204ac07701290a0603d828082e701e40b9417780f205da210c0610841024603b8090888b01f4222417580f205d2129c05f04a5094602f8250888701f4221444780fa111a049c0770125025e03b80968ec312b4231428580f60a12224c07d08910a0e03d82828eaf1d9c3ab46f98ece1be23aec7691e491aa63b486a88eb71da43ae47378ed21cda391c7230ec91d66391875a8e9b1c8c3a6472b8e461caa3a9c7530ec51d463a987588e4f1d843a846f18ec21bc2356c76b0d591bde3b587268d731dac37b40138d72004a359c6b300251ab635680128d531aa40094e3386a2072c16983969c5f017c7a54e2b83823afa6ebc1d91dad263e0418e648e1b15dc71d470780aa263a158c0830561115e0428456816301fc05840ad80fe02b22cfc65d0b3d1c160338e3284b3019c12c429781060a5a36bc0831c6902ae03f80aa815301fc05440af80fe02ba0a9c06502a5167632e859c8b4719742d145a18cba168227ec65f09f91aee0408e2e831702040c541898102062235ac0671c5517d60248547835a1aea20dc61f0c4636ac6d283dd85de3b720aac06308fa03741778dab090a12342fa40bf87ba05546ce86fb1aaa02fc5bf815f0dba3212127c705050102fe6eb86fb1aaa03bc69581c11b7e088c03c82cb00be3ab40f28e07017e1b5c3b5870705021ad46f240bf817e3da42458e05085e380a0abc6730c8505561ee8157049e055468f8d8b1b6e300403c81cb05ae0d4411182850e1a1d4c374841b0a763c620aac2cd0df605546858bcb1a2a33fc03b829d04463c2a0aac54702aa3ac45b74155859a01941118ef302a9151e03c82cd1b0e2d8c6a28beb06a203ac0ca8035053a151a790c1d71d270194749424f87ba093c68f8d8b1b6e01e40e5835105ae088c142870d0ea61ba40a88f199a963afc36e8c769d7f01e4086819302e1054603281d702a200640858d80849f055c1ee824f16de1bec758cd4702be1b7463746ff8b1e00c236ec1130d8301940aa424f82ae0f7436e80651e32093c5a08cff02be3afc626424f80ca1b0475f824e8d830b3403d822306a20a1438487670d82017c08686e703262d3c075803700dd093e166807b04460d4414287070ed61c6c38886d70e121d9c37f81cb00be019458a8c5d01d60eec05f8eb11e3a0e6423e85a50c3617c43488c930c32031c06b824f02a13c660328b631a8a057c6358ebf8226055235dc0f700fe02a410686bb06f60af26c0c0f700fe1b9c0c880a9041a25ce1bd868f0c8e17a236ec6fb07b91aee07b807f01521abe15d868e849f042c00c835100f60b3403f82850dce1c1c0c8876b01521c447a7415787ba093c68f8d8b1b6e01e40e5835105ae088c142870d0ea61ba40ab8c01083614ec6a580e3032a360414f8d7104d6374a29dc0651eed106e03c810b022605c40cb8c7682af36dc16b807904460d4414287070ed61b5c38487670dfe072c20d8d4b00be01947588ddf0b5637642178ddb01e202fc2418ddd03ca055a20dc06503ae1b740a8819102161b9a127c3dd059a106c29d8d1503961bec6a383bb049e36ec5fb8d1500f2017c03286af022605440f2826b1b9235ac20e8f6c8d5f2fdc637803d1a8e34540ca80ef00f23aa4150826b1ad5093e6a383bb1a2a072c1668dbb1a8e03bc68a807900be01941358d6b1b96086c127811302a207946e4841d1d1a16ac2188dc4883b120c2458ebe849f01941358d6b0436372c07a8d4701de345403c8c6f021a010c12782990d7606dc1be815703ca10e46e48dcb1a8e371c31b857d0c4615a44b9424f80be0bec74487130ece1abc37c86ff002608f4127841d0b2a37142158dc28ddf017c3848f830e0d14ee166807b04461bec29d86ef179633fc14e8f0b85021c1c3b5871113151bbe11182cd0dde30246a780e5053a06546c04ef9853a3022779c10b02261b9c75dcebb032a064c5d54ebb97ba065c62e46ef84461bbc14e829b1d1709ac5f146ef859a01ec1a882850e0e1dac388898b17ba03946c081970dde012c62e4d8180f60d44142870d0ea61b4437380050121262e1668eba8ddf06445ee81971316317229dc53b1a4a088c03d82cd04d6341c14d8e8b050114ee111807b00be0b340e58351050a1c1c386876b0ea61b5c37786e91de61b9c0ba810b1b020b340328d4f01de0eec0fe8151017e079429d8df89b031c1c3b586ef0dae088c03d805f059a01947458151053609ac0f28d411b0203bc1dd8ef89de703d411181910d760a647454ebb81de0eec17d4e8b8e0e1dac38887090ece1bfc02f82cd049e3a2c07980ef1ab6357c21785ab1ab13a2e16682fb05fa0eec6af88b38b56188c6ac842f1ab51ca614087070e1a1dac3a987110da20bec04883b91ea11c0614e829b17c51bee03281d702ad1b9e03d81cb06a222cc0b846dd81fa393435d837b1ece0f4a20dc2cd1b0e342c0e58351083635141dd80ef06a20b346c9807b04d6359410e829b0e0a) (ReplayFast.packedGroup 6 0x35fe7758f1705020a647d980a89afb11f42418481090a2e345c38b911923079c0348f4a983b3c3c02780ef0382088c164826b1ed206447338ef7069a10e403f80ef0446017c164807b1afa3a8460e8eeb0eba3c5c3a1828105320a6c0568d7f1922386a6bec0ef05921bf43818e9d1d6e1d34387828105320a6c0568d831afe116431184b903f60c0260ece0b00c603bc1648ea1183a12042428e1f086235f270fc2230536367c75383b91c3e0eba705c483091610c47054e1f983a188c710869f1c3d399e11182c9000a043c6588ce905361bbc1404e1b88b212d270cc29b1d4d307670d81e71c310d4e34f8b8c8507088c164828305020a6c1a98c1c9c57399c1d6435384d60d4a141c283183b2c540ac8eaf165d0a0e1c1826b05060d4e63281591d5e32c2141c2c90e123b247508223049a19cc3858e9f01de0a6c753828302b238ac1a983448e5317a42c3859104910aee1f48424816b0554111807b017e0e0c05a80eb05763e4c15d80b502aa02fc39480c7020a03ac11182c9183a302414e80351e773cec1404c1d9f6a03ac11182c900f60e0c1e48f0f1f1a0764111805f18362ee40e4810f148601ec142870b1d6e3a7c78481710906064448f8c1c9f6b088c1648fb718120a747da8ed105013ede0ec82c907923eac7da8bab02b63ab45dc4fb58d7a03ac7d8c03500dd3eae1118ed11ecb0a14521c34d07591ca615d80b502aa02fc52181d901d6088c164872918120764111805f00f60f247878215177207242bd8577183630742418eeb1d1e304e0a6824c9487055411180b5017e076439482bb14863022394c0eb059201ec14e80350e51290e0ec83c9042a08340dd8379075e0eb41a582ef0cee15dc35042bb816a03ac0aa80bf05763ec462e8f65018e031407d8d5b1e1e329c08781c90446017c164807b14860a6414d8d411cc606447da8285069a0edc1d683b918263bac38b8fab06013ed63858eb71d3e3c240b88483090a0d346ae8d610d3e0eda521c22300be0b2403d8281049e3a9c75b83b90c423c2452183b49ecb0aec05f8155016a3ec462e8a7b1eca3ece0d9868e9ecb013c53d80eb04460b240548f250532350414080391ec93ec60ad8eaf194d3ebe2d284249def05c477b82849f57188c6af4fa9869a05c2792c6af1cc53be66ad8c13890a290e2418d610d3e357215dc0b5017e290c075838315963eac6bb82bb0d1d290e07b81d9079208340d681b11d5a290c0ad8f4c9487290c3474a8f83923c242418577191d22ce34787018cb60d2a05ac155044601ec05f8383016a1c045ee829d01ca3c92380c8b301e603945808c1b086a304c6048223059209ac3808be30502011c38486f9047a165460f48b3844601ec1c188b31f1a2c02459c8b3151e37dc2178ef91f3b38743b14a8f9df2088c75386231bf522ce1358dd703223e0a05ac15505922a3c5a788b3016a03cc6ad8435085e355c6af8d5907be3b162d58ebd1d4122ce6a7822304d635046af829b0ec622cc7534a8f82aa02fc7ce80f3151e2e2c5bd80f703b20f247604e6785de1a82547c0f301ee02fc0ec807f00922a3c1358ec505323b6c0568e671f513b1603181d90ec6386c2178e1d9bf616ac6f74a8f9c3a0a6c5474e1d81ee076403180f300fe088c164876305021c24764824d1c3610bc756814d1d8a33a270dce1b0b5616a47058f771c393e7605f83831f3a3eac5ab82bb1f5b28343474fab877e367a7cec0bf1f563e72733c4c5042a399c2f44fab857609ac7cb4fa984d637da7d3c22300f637dc6fd8ccd039210c46f785ab1f3f12047464f9d84de03dc0ec83c9042a14541a54f9b8b563e661ef8420951f0a6476d81b1151e1a3a7cbcacb0d1d3e4e5ee8f8d853a3c927c1c2230e023a9c16482810ec6324479e8c1f0dde188c0238c1b086a304a7bdc4cf0c6d3dde1778f6d894203727b4c0f5009e02ac0a2840d087211ca7b3c4c70c6d3a9e1648ea705013d963778d5e8577014407b82bb036202a27afc69f0ac53d5634f82ef07693d3e01582489e9b29743474f4b85de0372742c2ef075932466c186230b5635fc2178d7c8507324431185ab191a10bc64541558506351405f815516c6057c6358f0f02ba32da731c04f028a04ec05480b1005603ec731824882ab0a0c6a280ef059202fc0aa8beb053a06547428f3d807e087420dc0911de20a020aacd4501de070420d8c6b02aa364a793c1911db5367e03d829b043a093a0aac0f500fe0b2403d826b1e1e35946d48cb70536087402e82811d6e1c4478482fd02aa188c0f38da51b4e10bc2458da0883703bc6c982c904d635946d4829b043a010c14087091d6e1be4388823d05fa16546cf4283817e106c1418d929b3f188c6cf428387062fac7938d6501ca0a740ec82c9079209ac5b180351e7a031c1d6834d05063cee79d806e9e7b00d4072829d041a064479cc0910d9a3cd6763806e9e4f039414e81eb00f60874792c3bf049d17d60e6875c8837106c5b180bf03b22a842fa854718d517d60ec815b1d5a32da20dc0bf03b22a842fa8c6b0836364a78ec6f90e11106e03180f700fe0764164826b1aca36a414d821d0086106c14087091d6e1be4388823d05fa16540798d9f9b3e10d46d24f1b832e3afa78cc0e5007e0a847544f0b849a3b5e74786c500dd3b362bb857b1b92120c6e34547809e))) (q (q (ReplayFast.packedGroup 6 0x372141c26d016b0a0c05a8dd2983b122c7464c018e461c0a1eec1e300ca0f7205ac283016a36ea5bacf6b0022108220ec4a3083912a624f842488370b2c2d4861f0bed0d4e1778e4882ab161c2f440bf8b1a171a05ac2831a4a055411182cb017e0a741408f170da2039403d805f050602d40e081951b9a3bac20d809700822dec6f584351bee12a475340bf850634941418c09016a0a0c05f835316f6057c0ae8c7d1e1e33322a3c22300f610c421c8e1d1bde3e7c6fb441d8d3e30721a9c0f506a60a0e05f8283083a362c6db85471a9630046488b74980330046c582d11a3e352c0ca80e30dde09ac6b846ef853e3cf22a3cdb718022af41e4854716ea038401a86ef18ee307c663c1af0d1d307e0ec82d1041a031c5c2cfab1bb11bbe0ec815b1d5a331a20dc03501c2106a2a3c3c903b236dc1688c0101fa09ac6eb82151ae2064414f8f3d01ce15ec6ed441d850602fc0aa82cb083a2e1468a8bcb0446151c6268f0f19321bbc0ae8b408ddf03bc68a822305962f2c14e828104d6341c01f86ef1a6d151e0778199007a151a5c2cb85183e057c0ae8c6f1e1e33026e5c32b06a9307e1658223183e00d46e64c1f82be2eac787815d17712e160778b8517ee2dbc0ca826b183e00fc6b54d7d88c2024a60fc2cb04d6372c6b5821b0542024436686d10df23b2438b823d1f023daa5c2c1c100f203bc165805f0446382c5c28de1183d2e1670580330446070403c80ef03d60b2c02f81591c3e2c0458a829d00820a045c28eb709f63c240a08025086604246be8b8a9c3f088c0e0807901de0b2c02f8de19bc20a740ca804105023adc78480ef053a088c16582811e2e1b4404b8ea70952118a705c2230596373458082cb044637346f0ce8b01de08dc6cf81f11f05377e06380c50759307e5808b2f007a3c3c58a4c15982a16ac60f4dcd81de06542a3c29d083510760aa82cb050602fc20e8d15179633fc111829d01ca0a043848ec70a8e3ec45a0454784d6375c68381911e7910760aa82cb00be0a0c05f80b517ee351c07281d9083a2dbc2a383c903b201e40e48ec317ee00d46e38dcd1e5d376635e806e9b9b076423e8ecd090a120c6e68f5f1b91151e7568cc0883b0394165826b1bae35ac0c8821b054200fc04886cd0da21be47648717047a3dac17e85cd1b95055668581551b0d0a0e05f841d05062dd42a38d4b1923057c0ae8c771e1e331a2a3cabd0962151c663815b18ed0a0e20e80bf05062abc5b78c9118de3c3c660854702ba351a6e2c5350ac9151e0ec8546992332440af8d46992312c40ad8cc0896307647564283883a02fc6e28de11922371407784b1017e0a0c6ec8f0f02ba33a4787804f01f6377c14c80a903663d326efc22305920a043b187090b563b1c66e806f084e00ec66d4c91992203dc20e80bf1c16378464880f71c1612c405f828301be088c70f8f0f02ba29746728ddf1962396c14c8fb31cc5396e1118ea70c4633a270fc0c502be05747568c349c1702d467f4c91883a02fc6e28c911bc32d040af8c4d1e1e057464c4c919b8a12c405f8283192200640278ed902be057461a4ddf85920a6c01c8f3a992337647878c9102ba33a2648cf0f038203bc111805f059201ec03f815d19ca188c7538299015a116470c847d090212142418cdd19d632446734ddd8cb61a3a6ecc15f02ba3abc61a4dc5883a02fc05a8a69168233fc0ec8547189a3ab40ad8c98883b10e420e4dc3859616a430f8e5b1ed535fe2d5876289630554685441d817e10746c58ddb00fe018c07a8dc31a3e01e46db82d10446017c0248ddf0962352c0e080f11b8a0a6405684591d1a1d746bf874303ce12cc2b48ddc9b87120c6e181e71bb93716168822300be0a043b18eb71afe3c240f384831bb912c607a80491bbe36dc16882231a3e018c03f81d90792375c10a81ad0322159c7568c77198e04340e48ef7069a35fc3b18ea105321c0c056874d08b2370c258861d1d0a37826e1c47d090a03741778de09aff16a42d58de11eee376220ec0bf1afe361c6e380f31a2a01e4165805f009203d4031807f04d6372c6b586231b860a6405480ad08b237146a381c11c32107470581e71b9138663ae8f329c1711f424280dd05de37326e2c1910436188c0798d15059607641e482151dbe159c7568c6f0972330408687470e8a1d2c0e48ec91d361c5c0b8824d1c5a0c026e1c21b05960bf438986f91d923dac2d58dc50856370c0238595047935fe6bf8d0b1a66088c079826b1a6e341c3118e189aff01ac1414c1d85de18621a9c15500920d4c217826f1f3a0a643944353809202d407781c102aa088c02f82c900f60d4c7758e8d1e2e0a0414c80ad08e610ac70e43539bee12042188dee850702d40aa80bf0506307406380c501ea03ec5c58f0f165e043c02780ef0382088c02f82c900f6382c775875d1e2e1c5c3768281050a0a6414d834d1afe2d5c1d683b91cc60c040c8862103fa2e442b483529c173c3c597810f0382088c1648483090a2e345c8869f1aff0edc1da834d06ea0dc477b8335032204ea60ec0bf02aa02d41418c1d141a013c07781c10446017c164807b1afe382c5c58a0d1c3e2d5c79281b31f59387e23e822305361d8c75385a50c3617c45c882ef0c321a7c5c6848b1c3710b45c34e0b941a013c03f822300be0b2403d8d839afa) (ReplayFast.packedGroup 6 0x387a5f1c22305a20d44142870b0e3e072c1dc83971f1231f40eb8153021a00646c04b5782b631f2547c10307a22a3c0ec821505c20b442588b57186a00dc5c24b5783b207240ad8c8d0aee3cf456ac483191d2a3e168822300be2b545478c851822065c550c26717c52a3e1e8810306a20a1475b8a8f1f3e3d040c8826715412a3e03d815b0ec632340c88a8f04212b561e8810315aa00645ab8c8502b614ec66b4b5785a2088c1a881cb1b060a1406b87090e1608347648e9f172205447964ad587a2040c168822300be2d5c6c18c8515aa056c66b8fcd1e81360e168822300be0d440e58ed3050a11f4384870b1d923a7c5c88c6b03ae076c6a5cce50906339a635c07f041a03740328f2c97230d047174b578206035c171820d03622d5c56a868e96af072c7698d81021a32342428c928ec7043c0ad86e71909151e14182d1044602d43b1854716822d3c7018b7b16822d5c16881c118d62dfc6c183c7171e2834168822300f6382474685a91a962e42704ca0d1a962e442468e1a9a970b84083862d1a960c92635ce090dba2cba5abcb7b171638745bf82d116ae03e46c14b5785a22d5c0e08c6b1b073e045804c6b941a0b44111805f00f601fc6c14b57809e01545808c6b16ad38760e0822300be3b4c2418b8d1c123c545974e0984460b441a882850e161c7c08783410dce07c47194e03969e070458a8fbb02b23bdc7de4d7f97ba35046af8d59053e35fa60ecd5f1ab235742d581cd1839376e16882231c3a379475083511fae1bf22a3c0b50a8e0a0a635c1950ddd151e733826d05a2353c0e085468ec70a0c1688223016a040c3b18c6b196e2d046ed8e091c0538f617083249c130b44111805f00f606fc0ec81d703b62dfc5978b8d1bf70d446b2c10f068234be39086e2996f0a0c05a826904da10d42178cb7035a34bc7008dd31bf6341c14f8bca9a5f040c17083cb03b20854267832505323e7265bc26905a235946d38bcb1a0e34bc69b803f053e3f2a635c103044631ac5a08cb703223ef41e58fe0996f38f45bd4c6b9cce040c635819104da392417083cb03b208547e2806300fe1302635c10304da31ac106821103b23f0402484c5015531ae1e58e0b1f811d8e05a810305060b44111805f196e1d8c5a08b8b18d6376c701c20d032206b458086ef16ae099c5bd4ddb87962dfc38dc3510e36376a3b1c28305a202d41348e0314d2341c69b8fd5179600fc14f8d710ec616542d58d2f085634c2701c0b504da09a414182d11b4e06440d68c090dde35da6e9c2d11cc5369e1368269020635946d38dd31c01369e168822306a2369c14283b90e1239347648e5a9c030b446088d7b1c1200fc14f8d710ec616542d58e010856380a6d3cf931f163e426b2c04b028a197c7ea4cb7816a0a0c65b8b7b016a0a0c65b8d25016a0a0c65b8d651b4e3f0417083cb03b20ed40dd837f1c863e9e2ff862e9b4f02d41418cb71aca064408182d100fe3e9c0eb8da505c20f2c1da8fad042a11f42a98f3b1e79369672482829acb040c6b28dd31f8135961688e0b1c9a3e9a65bccb71a8b09b45a04cb787a20fc4081822300be09b4635820d042a06447de82e11d5e2cbc0e48577171a120c79e4c6b837e07640ed8b7f1fb62e325f1cc110dde35ea550c6e717c604343778baa87e32e2c1368df685070a0c5b18aa11a8a057c0ae8c6b0dba32da1f7c3f107de1962550c28316c62a8405a8d6501da03846d28beb1b4e3f746354da78206056c6c98cb707a236760eb8ec09acb364c05a828316c63f64635810307a23f7c5f58da71b4a38f40c88d651b3a3f860ec8ec09acb0b4c3778d649c7b0f4471e4da785062d8c05a8d0b00b63f646358fdf17d60f440818da703b208340c88d65006a0a7c79c4da79fbe2fac1e881031b3a35940e582d3043a1bbc7698191090608340ed8da69fbf2a847eecd4b1dbd3f6e2418ed29fb3056c37d8cb69d2f01ec1698e969da701ec16983511da53f5e75b82849fab06cc3474fd39d223daa7e8cf2117713f3e7c58de491670f444594a438322290a1e7c3cf0d1d054611181509f9b06c43474fcb8b2a35c27e4c1d91d5506ce15c81b31db53f1e0718c089f8b06ec1bc83ac9f87353c0788df69cc7088c1a882850e123b247908e629f8337941118f8c9f7f09b47decb7f1d7e2c527ddcb1503262d3a7dcc6070d413ede1368dba9f6b120c3ae4fb183b20eb27d6c06503c603727d5c6fb19313e367c68c089e83075c7a04be397c63c6c6324f9f97723c6c61a4f93844630247908f8d9e3631f27c1c6110d413bde5978b7b1e1e3d9458a834d021a3bda7c0c1950dde099c5ab4f758d1e0ae40544f698b0e16727b2c1e305c20f1c1d64f5f8bfe179a7a6c1c10392329a7a5c1b103b20eb429d811d06e13cf6168822300f6017c7758f171ec93cee0e68df89e67088c792c1c91e3b043c521ca431ded3a2e7338b409d0b0f446924e6784da3492731c26d1cb73e2c7174e499bca088c70fc6e7021a31f26fdc2d104da35dc6fd8deb0b2a011c6b84e0b86223b6a6f7c0651ee937860e581c11aa9376e1dc83d11c663c847c54dd983ce0eb26b2c2671ac9375e1a881cb02e1374e1e581d904190a0e1418d929b9b0e8406e4db785c2079c7b14d8b83ce0d4a6b8c21d05023c7411e4d4b85721a3a648c61918ef16342f44c1f8c02)) (q (ReplayFast.packedGroup 6 0x2c040d68fc911d20a12371c0b5170a044405980df05060b4411180b50dc61c2417083cb199a076410681911e391c265bd84311bb51b8e0598709151e04345dc81d903b609b4142c2d104462dfc5c6835106820a14371870b0e3e15241ce4bb98e1204341e880b301be0b441118547041a0b845214b858dde353a58acaa10796076410681ad15ab37dc0738c0895432dec1348da7035a374c7004a8f84da2cba384c26d16291bbe1368b4e8a8f037c11183d1041a04f60c88fbe8223151c377811119fe057c626815d0dba3262088c6ef0a8e0a0c05a8a8f022204f43848f0f05a2088c03d8f4d154205746738ce9177232147464aa185a2088c03d842d18391c2678a81e705c23d34384815d199a0f1c79e8b850d3e33ac2468c6a8e13079c56a8575092a079c2b1869f1ac212342168d58827b02d414185470dde0444547813d0e121b740f447099d263784111805f15423b4c384815d19ce2ee62458c6a8e130d44168822300be01ec6538d651ab904f63778de1016a0a0c2a38111151e2ee40f28aa10e1204f2645c0bf0c311c260ae81e504460b441a882850e123b246748ea1190b16ac635c42d19b91bfe2c886fe97733a4c24a8de105a2088c5508351050a1c2c74f871f027a15d45c28691073207c40ba8b918a3215725c2c5750e4312542b1413d84460b441a882850e161c7c653810f06821b8c1ce85190aea3ba2088c2d10446017c03d811105c204f406281bf03c6079c390815d19ca33346a58ce7078e3bac3ae8f170e860a0414c83250c363992390c07b170a353c36c8ec704ce35042dcc03900dd04f60888a8f027a3a4c1708f4d0e4205746668d4b0b711c861708b850e4104f65478f1502220b8416882231e9a04f456a815d0b72333256ac2e10e43353c2dcc3c71e7904f6170813d02ba333463583c70d3e0ed209ec47d1e9a0b846538ef9021e353c1e383b30aca0d3456a4111951e1b74547811101b23784168822300be2a840f483511da614dc14287091d8e3b2409e815d19ca120466e8ea100de169401d842507d2336a2d9c5b30b72196209ec22305a20d44142870b0e3e356c6538481021e0d04371839d0cda137c28241119d263784168822300be01ec55083511da604446a5810f02ba0d0437187211ab9044611182d115420d44142870b1d3e378402f8ed30a6e04f45c881f10dce05d4088851c9723088c1688351050a1c2c38f847d194e043c1a086e3073a14643488564954335540ae8cd6827b0b44111805f06a23b4c142847d0e163a7c38f8e3307320d043488ca70aca14640bb81750a6a042c0c8819509ca04f40278bb8951f1c6c5508eaf0e360b44111805f151e0d4414287091d8e2e440f28c85006e01ba642c22300be32125c8cde1151e3b4c23e8351020e1c6c0328c8b02be3c6c5ee8b9100fe357406e848f05c63582645cde1151e3b4c23e83510e362e44642c42d19152e462ba8f130aba042c56ac5190dc52a8602f822305a21c6c757871b1bc22a3c7698ad503ca2a840af8b859ab6120c6ae4ad588fa1c6c0328ad502be3c6c6ad8bdd090a01fc07c8d6105c6037256ac47d0e3601946468aa1090a324c78982e3004a3d147794aa195aa3232547cc8502be355238dc71b194e057c61a471b82b6057462e46ef8a8e0a0c16880b50e362a3c6268b851a663a1437781d903ae076c6958c991a6a2a84245842d1a612e165478c4d05a23a145c28d2b03b21bba5c2ce8505a22e14377c6ef1a492e160ed8d3509062a840eb8c9895430b4402f807b039e0d0476546ef820608340c881ad04ce2f2c3778d06951f056c7d5471b816a040c2a38283151e2e1438d8fe1016a0a0c2a38a8f0e362e145508d81037e075c0ed8de505a2088c02f807b06a23e2c6fc8d2f19992a8608182d11b02035c0df81d703b62e442bd8211032206b45504b9185a2088c02f8ed31722339c674848f091633ac66e862d064a109c14c826719b632c401d8fca9723088c1688351050a1c247648b908e370b4411183cb0e352e1605a82830a8e2a3c1688223170a07646478d7b1d2633326bdc10307960764106819105c23c92647ca8f03b20f2c17082d1020608340c881ad1e1e3ccc6474b8582062e146bd8dfb037e075c0ed8e091bc937ee10681911bca088c373810b021e054c6664d7b85a2088c02f807b1bf606fc0eb81db1c12381470384831dd63c5c14082991dbe3044133829f1af53826168822300be0d4476982850e123b245c88d4a9bf7040c168820d032206b455082d104461b9c0878f21191f2ee43778267196131ae672848519d52e1616882230e370f4438d8de496af06b402781450cbe0f3a547c103191e360c0eb8a8f05c20f2c1068215076a38247e24a8f991e360c0eb8b57151e040c168822300be37941a881cb1da60a1423e870b1d3e2f8c5c28c6b1f192f8e1118be31f19323e547810307a23f841e88d81044606fc0eb81db191e04340ad8cd70dce15ec0c88210991f0b44111805f00f6321461a8dfb191d34be0878d2e9b03040c7604c8b990a323c64581cb09163b4a5c2c10301ae3b02547c10305a22a3c6c082e10796076410a83b51c12302401a8b849c13360c170807f1f5a11f42a98f3b05c23cf26c1cb571999360654782231bca3e345478de502062f8c6c080d71b0536065478de517c6088c081820d0322) (ReplayFast.packedGroup 6 0xeb26a0ccdb01ba02041b84d3588ba116c5d34d3385ee0ef2697c10501ee2eb2696c51b088533ae14e8cea9a4b01540a04ceb81223bc477e4ce99d3e1b3c0494ce78392043c0b84ce59e5212d266ecf030121336e04182e701b9335e10e829f1df932de18b837b013e0b02658c2c9043a0a6c1404ca7891a169c2104c9b8c420c0264cc1dd1927046c0a94c8f83be0d9c17383ac991b0d9c4c74b7b811e11a2432c0f90159212605381bc90531604321478d8b0216620a2c115031104fe0a28019027d0d7e03b8b7b0f1a01e40ce819f06be07cc424435f96f61e341af88650a2204bc4144c85881e1672637c1fb0ad92dee637807900f60de45bd4c6f86be37744324c6b81f6135a62ec0fb015921a6194833886bf0d7c3318868983b139427e4be387160d625a0c07700f61a1a58ac18303752abe18f863090c30ca41c7834490b70a3c72b483b8b0e178a40dc64b0d1d1f2e10483d48edb060c29845218a7a1482342c07900fa1c6a331c6630d0918ee27a863b0d091d8e0fd85728b13162c2c4803086370c2418d452586ee1a3a1afc35f0ec62124292876d0c9e20223b6c35f0ec62124292876d00ea01e403e87cb1052206c3c6871b107614c4430817d10b61a9a430c38310361e343b188490a4a01e403d853103062c5242dc6090c0e03743f384d50af9206e1af87631092133c3b188490a4a01e403b885a901317fc35047e7840e080406e47cb8f96197c1af8763109214943f3868f0bfe1a9c404857d0c6607641e281030419202603e8077094a1324232881a8fcf197c347837d06f22d0440483850fcd1a1e17b82a68a4b01e403e85370a9e20ec26f852486bf1d8c4248bdd1076153c1af881b0d0e14bc324864f0d4a0e0c3b18be310911a1e430835f10361d8c424854f155e1a9435083830bb61a1c432865b17c72f8c3474c1b826a067a5f1c07900fa01dc2328b41094a1e3442dc57d03d60672343c68700fa01dc2e9885b0b3a0fe4233435f8ec621242a7835f09971144297435f88a21d8c424854f0eda01d4299864f0d4a077c35082ef0c92184434780dd06be132c08882070af92f7603c807d09be148a5dcc383077d2dbe14785e48ec7159c5b7880916fe1f9c3b1868f1717197c32d8516970b161c2cf4b7f80f201ec5804b6f80f201ec5b78b7b96021f9a5b7caaf06ea0e8c34786a30cb619742ff886510b621845abc6670ba61a0a5a7c28f06d52d0603c807b06f22c561ac87e696030cac1ad4ad580fa01dc53d4aaf8cee2194550c6610d092a3e18883d294f712b42324a438d3a0db2459c07900ee1c7a3b1c07900ee0de43c6871f83ea067238dc4dd0a451c2e02f87331d6a3a3c36c800b1ed51c2603f80f701b90e761a8839c8ddf1c240e486ee8e131c2464b81d11a591c260e781cb03a6326a377c1cd03963362371c3e30d7710847a9806e8367127c0ea81b30a52081c2ae45f783b604147b04547807612c6075806e87e316342f14397859a0eec7758f95072d0ae60ee811b031106ce29486ba82a318742d385f6822306240c681230a5d02d614d821d1d4d01b605a806d1b0e3edc5b781111a8e057c0ae8c6f0dba3302088c1111b7504f60818b571d5504467db8b6f022204f455780e11fba2fda09ec111027a3c84660413d9f6e2dbc088815117ee00d41e88103155e06cc09e8dbf03b20a0e663820c827b0b5c09e41b38436099c6b5415187a2040c76f81ad1f920adc7a08dbf1ad6330416b821b007204f61a08f0a82233edc5b78c6f02b6330468a810307a2075c10a85771b9207342bd8dc701da3d047668c6f006e01e402f811103760de47b28dbf05ae3cba088c1031e822abc7e6406d816a0a0c08880df027a03a4076806d01c205446ad8bdd1a9e088c0d9804f14f60b441338d5f1a823ecc05480ab053211c46b885951aad06ce67f871b18ba06cc6aa8ed91eca006408e8e5706e20de405441b3821a04b4373415182a206cc69281b307e2302476f81ad009e0ae40a2842f8cbe1a3a1f8c1b31b0630240eb83f11bca2f8c76043f180fe075c03282e107960f746db820d03620ed435082858c8a1a3a0d9c3d103662f2c1428c4d02b6367464c41b387a2088c0d982851fa2043c2bd8215042207640c886e718210a1676f82b9116506ce1118d9d0af6085410881d903221d8c61a8ebf19ad054660d8ae502a233940ad8fdd1919054669982d109620544702413d816a3a2c09e8111050602d414283f10a8e2dec0888283016a09a421781b31f8e35fa0d9c0b503663e5a2a3c0df04da2d3c0718b01009e09b45068fb31ee90fc616882230872380a142c13d022202d47e186ef04da03c45c5413d822202d4142813d14d22d047ea8cb71796039c699413d850a04f41f88cb716f50fc605a8283050a04f455081d91d260fc2142c13d1a4a04f4142843916f50a1609e8111016a0fc414280df15aa075c1e582e11e960832142c111027a2b5405a813d16f60fc414281911b490a167058e4c827b02d46a2813d1e4202d40888283027a075c7578546827b0fc408880b301be0a0c1688223016a0f4409e8cb7165e043c14282e103b2290c1064285821e088c5bf82850dce076c7a8413d87a215ec10a821103b204f21f8c111016a1b8c07883f08dc702d45c286e30222037c14180b5162a02cc06f826d07a22cbc5c5810f01ce)))) (q (q (q (ReplayFast.packedGroup 6 0x1f040fd87ae8ae319dc34585130ae130c633b868b0a2630c42b8cc370ae2209261bc021002a050406880c3042a01a4033813318b6318462885ab100e172461ac06700ca317c6128c510d3e31641a0856d0f8130c601080150a26050406880c30cee1a2c10a80d500d201940748e6f100e399c0ae815f186e30cc61c843309ae1574618845900761b8c0378c350d7e14ac23686cb172a374c0494e6f80d2019c032815d02be30a461985ab187530de0ae815f186d201e423880703f615c2733c06900ce18142e44e638746396e1ba83d68ff720940fd87fa9c9b16142e34e49826639f2721c5df0bc2170270fc2cb1d1938763558f6a9c370ddc1b64e0b85b23daa704c4b31c0f3cd43a34e058b1a17aa701c0d901920852700c60d19d716342e046e987d6115a294c529076100161a8829d0dd205c4002800f19d51ba63748e9f1e2e1b3c13f8007012137ee1bc868e9bf3146c0bb4ceb859233aa6f0c05d03a23baa6edc52b1319094e16882529b93015c27d84169b07047c0a94145834e05126bbc7e70af935be0b5851e9a4f0dd43474d0f8c0a341633d86a09a031994340463d83b2336a278c63d09e2166a63bc45108f1303e2c2859c97e316042cb4bb586fe029c16048378816104c01847b980323dfa3b7c053016115fe042808318ed10fe042808302a909f633d860b0d4505be7e9806e8117022c0b78bb50fe109ee6de8c0d053a37520b7c35b011b05b473d408b81161454046416d810a020c32685e8811b022c3c287b91c620d6c3d38793188a021403f8083010220840478155011a3404420408d90be208406680cb00fe00a400b8dc71b4a20c420b83b710f20ff41ca8c0e811738c441b835b0afe2fc44108dc710821e9c3b7808500fe01d400b8083004e02040aa885f049208ec6828bdf1aee359c0b6816f011a022c13d827d087d34060b58bc497e3021403f840d08f115fe71888370f720cc44188bf1010a020c2f4857f0b1a190c3398866846319ec1184cf3826a1e4a5f8c0850102136426e8535108121161508bf0906f0d6c42285371986330441b4cc3810a0204299484586b61ee44228cc18cee39ea422c35b1b02033c06680cb076e158c42248598cf239ea422c0830102349c6f38351029a330a41bc859106e150442248598a72152442c47c5829a33423dfc4ad0ad51ee61ad8085010233043e28cf30f7e371c3dc8d010a6e14ca680c07f0102136c2b681eb09ea049c0da87770326360a679c7c500fe0204679877706fa06e40f58cf78a7215b2679c16b1e021f12660c35b19e61e143bb816b19821e62679c085010602043df85350ca617a2660c08500fe005c04180811a1e2f1414f87291a093116042807f188931d629b85ed0d4d313e1fe8596988f05ac780497398ae311c0ca8ba286b70d24680835b12e613a43cc4c45898a11da61fc07f01060b025ecc37b00fe020c18c82c088830ca42204bbd86520cea5ddc07f010206ea1adc3491a020d6c5dac4e90f591e161be807f01023782220c12d06750d6e1ad837d1bb639621adc2991b02021400b8083004e11041e883c906b61e145da8025002e04ec03f8351025a2e9414e8c748f0b0f3401280170276020c0968a370d1d0d6e3bb83310f0a0d6c14c8085002e020c0138bb59ade37245de4785810a020c0a6878506a205545da4785818202140418081198223a42998cc30a361e125dac29900fe005c041802704921e2c11d8be11ad111060428083088205543c5883984763b52220c025002e04ec6c0807f01022f542208c3f188a2ed40ac8bba8883009400b813b17aa0334065807f06a22f641db83c7078611046d28df8888305ac012801702760a64042807f0106009c0aa812d049220e411d8c4f032a2e6a21fc43f08823a52622c29d053e066467b826719e530fe03f8081172e0a7414f8c4504ce30fa5ffc29f05362ffa6fcc0cf0196021404180810a6a14cc32985630bd61a7c1eb4d6f80fe020414f829b17852f865f0829d1add3796042807f099211da6d2c0850102153c2994bd5810636945ea8195032e314a5eacda500fe020c5cf819317a9378610481b89bb701fc04081270375371e04280811b8d1e0609681330f01374e6118b95032a30926dfc3311b7719d47374d018fe234046dd879302d621043eb8085010214cc29a853709b239aa6ddc7d706620df46d3c07f010206ec093833a9a0701fc04081b89a0301fc0408da70f260df46e98dbf0f4e36ec0428083177a08ec0aa885e977b01fc0418081177a340414e8d029ba7021400b8083004e25cc6e4c1550491371e27285349b7f0df403f808301020afc6ddc3d10371369e6d38dbb032201fc01280170106020409d812d172e30fc14f8c429b77064403f8025002e020c0408267027604b45cb8c45053a310a6d3c7a700fe020c6d387a706f601fc04182670581369e18882be92e7021404189729b4b01fc0418081178233d40cc8c429b3b00d4371c4870dc5361e04280831ebd35ee334834497b335ec62c819717b1360e03f808119f22f140cc8c469b03009406581529aff17fc3194d7b832606545d24d7180a602b26b5c233046a19626b2c2d703a61b626b0c0f9055e02b26afc1df06ce06226aec66b0d2d356e0818d5983b203726abc1031aab076c06e4d4b85ba0ab46a3c227052d35160ec82e10796) (ReplayFast.packedGroup 6 0x10ea800c33d2002166a801c12d033d162e2c582410b3d40061fc812709f93ffe02a84fc9ffb0e3c1de4fe385e23f8a7fdc7530e6513d609984f49ce31a54738856a9ff321a448a4ff787fa13da054c0f701513fd632286470b813fce32886550b813fc62818bae9dd30e8c7744fef8ea21cca7f6c5410d293fae133863682af0ca40ab4f059e0a18da771c66f071e3b8a7f4c2370b3d14b629686589fcf0de46ee4fd586f2060c7ea4fe582d20e0c1b94fe383d60f027adc3211eb53f86263862e9fbf19dc3504fdd84760ce27b8c3291ee13f6e11d88689fb339ec13086309faf133c3174fd58a623f4e324868e8553023c1544fd1811e119a7e5c05101553f261948fc49f8f0bc415e4e718bda39c27e2c23706713dd62488f749f8713b40c385309f83136c1fe84f29f7f15042b64f3b87d63cea774cee90d493ef605282c09f7701e403b8c1a9eab0dec7aa4fb78cda152434c4fb382d22c027d6c32906793bb60998eec9f5719bc1c786969f3f00b400e81409f3b04140dc4f93899218ba2e5c67b0b950fd61fa8f929ea308d47a84d018ba234027cbc3830d2d3e4e1f5859c9e530e8c7944f918c3a15ca7c6c5811b453e2e2a4851c9f1307d40d045978b0217342cb4f818cb614927bfc0f31c313dd624e86329ecb19c43214f6187163b927aac311058918ee09a863a9ea3089c2cf4f4d898a11ea7a5c05908f53d1609a84f49abb17bc6ae4f4183aa037279ec237067d3cee12285a09e6709142cf4f2d83ea066a794c5df0d4d3c9633b86a49e3f04540a14f1d83ea25fa78dc3f91cb9084e0ea82129da70c5431b4e0981da3822002c2cd00093a5e0e58e969d53072c7694bff81ca3aa2127c07b049d2f865ff8be0993703cc64d4d6580be35921cec2d307390546246815086a701fc1a94c37807e30da356c05f0d5937e60e68df89afb039c6be4d5b85c2356a13fc2d304fd39960788e649c7703bc71d4f19890e38d23b5c2d50ed5389623f8e248ac307842b04f0b83c232a261cc03d18711e362e6878c9e0f079c7aa476581c21d924c8c375132114a60f0852885630b9c15846d785ca1b5a77ec05104913be62d78e1c9def060c2994ef38a62195c1b84ef189460ba406e4ee98ca20daa766c6670d053b2e093833e9d8308242be4ebf8306399a755c23b05513a9e33686949d4319e43454e8b8caa171a742c29b1315387635d8e1c84a7088c1294e6f80aa050a4a3c5d30ba2251a2c2c5850b8114a6091852886a7018c07a83529ccf13942984e2587c2116c2214e23876e0ed41ba83709c2b011c2ca84048ac3126c29585609c17046c76c4dd3844a0962639c28f0579318e6398b0f04d2318a6d8c2cd01e6188c7834daf80a602a26d6c079021e072474a4da38652190a67ec5af1c151be636686f9047932b626e84f299571bf47b54b918aea2e42654c52b03150ac61ae82b0994b0b2c78c8ca387720d2a64ec2f7078131b6133859e9873066461c46ad80f6088c3564c3981c6024a61bc2a1012930d61118e8c97b70b4466b4bc984760cfa5a9c2d11d412d461508e86966f0eb45be4b0b8b0a167a39ac0790e69172639c86fc8b8b172432685c4960f2c1c67e819717b52c1e0cc819317912be622885e295ef086c70f48278cf6399a1d9c37907651fee1f184428d571aac5858af3032a2c22355c6ab15f2065c59b46ab8332064c57b40d38a261aac0a68b0702b6034c252806900c610ec1fc8b510f691aae58380d1104e030c10a80d3094a01a403186ab02be144c21d87fb07f22d4626d84f68d5703b406a80d100d2019c0328ca91956329464e8563090216ac35586bb16a23daa35dc011000e1aea5a8c2d905ae32b434f8ca2960f034441380c3042a01940318b07163a144c3fd84db186e19d42834b07829a034441380c3042a0354034806700c6008400a8b0716a22d4c5a38b4d1862158c2d587c90a2617243da8141026630d2583c827186d1bde20286f70d7d0f6e1bd831907b51f1603280630f89209e28983491cf6198433c8c31160e31b461c87c9104e136c7344c5f9e3e0bf2618c0d501a230c261cc5ab1bf930c633b85628f8b15c43e28b0f00ca018c588c159164d1f16032857100c62d2a2b8c57102ba057c617457198ae056c65040d38ae2035406880c30a26158c0698b110f8a0d2410a4b1181a203542b18021002a0504032806316222ccc0ac8b169623019462f815f18711f16032806316a2317c65440d381a6144c068857101aa158c636806900ce018c42c87c5186236b431682748f8b034406a856300ca1f12069c0d10ae203542b1806501a62c4442c87c58f8a1f22588c57101a203542b1851300c6030c0328021002a2c445998349042a32a40af814118712c460a68b1098bf03440618021002a056c0ae8349042a050462f4c6d80ce01940318021002a2d9c65c815b028231b2069c0d501a601a403385a50c3236b46d78da30b4e36c26d6cdad1c2a16a470b4dad8b5616bc7124c3180d2019c7118e110b5636b2588c56b0f812c1e0348df090930e3c73c480786fe21222b8c571186219dc345806900ce018c0108015186e374c28981410ff62c445838133100e2c5c34f85c89ba7019c0328063029a2c82588c06900c6008400a81410ff604cc58985ab16312c1e0328063004200540a087fb02662c1c1a08b10986f)) (q (ReplayFast.packedGroup 6 0x32845938cb3024e13ec19481fb03da07e4665880f007635ec72c82d707323cd438e4023804614dc41e402381aa19f43e08021004620f429c87af0d42407c3dd833710c6144c3dace490f69218e28b865f09ca14bc2ed86588f5f1ebc3e08e7701aa19f48114847824e307241ec0d31c621f4a06ace3101a920ce7888404902b08dc13947ed8b1a2dba06ac7c101aa034c2a085131c9220ca06ac815029a035406885630f8221d428b87ed002920563e987c1108e034a3f6c66d1dca0e543f68ebf1cd220f23ecc1830cae0db233ec67d1c6220543ec80d310c5290e328864f03061db41bc8a4290c71f4c3e080d10186019443147d98cfa38c440a87c101a2030c03287d90fa6218e10a834b20e91f6633e8e31102a1f042a086770fb203440618065042a07ec0a68689194120563e0880f01a619dc2a08814909f0e141ab484383060de41b6478f891a086c75e467d954219f21abc32b06ad19f633e851701a619dc618878f0c8a193c427478f8f821504421467d8a2619f200ac7c101a2030c0328021002a1e3c09d820f03e604b4612467d8fa605343e0806700ca19f433d8863185230ec65a8c33197932d603380650b4e16bc65d4c3b80d2019c0328cb4986701942d785ab19e130a633d88630fa60534322864f0d3630a429c883d109f213c2984c2980d2019c0328cb919be16ac677467d8f821984034806710ea30a433e85c50bda1a52614c54110e9213e06880211a4e1a3c1be8188908f15043ec48258a06365a3e0c7c11c62213a3e0c06700ca008400a88470f82144c4128141026630a23e0c14d0f81211e3e0814d0a26008400a8825028204cc034806700ca30ec61985ab108e19e405f50e58bfe20ea871c3190c612d3e1bb8b4ea1c32dbc147900699370b3c64d50df814e11e21a9c1e706a531ce1bb8c72986f039461b4397838a0e5a75ec5af1d7a33f27f6cfed07810c1e18b830701b9437633b86a105de3c9286dc67b0c2e1a8a86cc59d0b1620da86bc1051db9435610590d0a1a70b8c6ab50d1874e0e9406e50cf8a9e15f2813c375204d433604080850a6906ae0d5868ea197114429a50c98c9e194409250c781ea02b2002c0e5000943160708d9c964b057c0ac8b24a187032c2b145bb8b761962860c37d041206f227bc4dd09ed42fe0ea83b0a17b06f40dc81151a4942ee02b8140a15342a44c050b983b206d25a5c03102fe40aa588cd79181a0a7c6de4b0f8ae22d2c5888b0ea16f0a6c1de4db38bfa17926b4c08101060dc2422cdb3108a359a5f9cbe11b6a2fcc1508d68a15b021485650b583ce0db26e6c1811b9942ce16e82e30bc942c616e8296a15f01642ce4d7d808235f2856c3eb00610fce1f98456a10f15242a089c29e1b0314843439d821a375c786839ca15705e40db81d7024921863378860a153254c1c28930a14f0e2c1df509f8b0e20ec2f48227213d429626f84db133d42760be8530a133426484e50a38a822512850c11f0cb1427e2f48603052d42561768258a04b4254812509d926a0e5447d49978a82265a42ac38b0d31210e42a85391085265e2a48996a13724cc1ca88f2a1330e3c1c588f0a12f05f429a4119822e046432c509583b606da477c32b065223ba79dc5871e653bce04d81b89b9b13b4298424586fe161c14785e51e7609140c18ef31e0e0dba122cdcd051e0dfc053824505853cee32e8e529b9b0a3c2c385e90bca127479d8456873f0e7c6e6509386fe026c18b82c0a11700948455091830614d2847c0c7018a0ed2734c5491cd1423617083b49cd3137c734508b802e05045dd508984762392843c0c90ac942161c78d5ca1070ea430486a2a10339244cf5021875240841b5507f810e06f283ec127177941ee3118e869f0f10347c35061a0c23c0283cc23b20b141de29b856ca0b30cfc19c81270c7e416427e507583f6053465050738846171a838c3b505de0bac2e2506f90d22422836cef50965343e3028d0f0c6236dc31746b382d21aca835c6051fc141a680b80dca0cf24341c789c4a0cb0ca433a8642a0c708ec3c6506182d206da7a7c0551e9d417e2568572a0bb0e0c699505b82660cfa82cc3f90b35415e28f86410671415624d855c9edb01a47b6505383f62ee62b6853717723c92816c183205941461f784249fd73fac73d504f836e06e4826c04f02813fae2ce859f08663faa825c11f0d81412633d86a2a08f041410a904581b2135a670c43d19c1410e17b86289f7f07ec7df4e718cda150473850418a6e0e0c792503fa06a014c0dd4e6b89be14e4735503d865240e281dc25d0b8d40e6099833a9fd33fa471350378192158a359c127036d181e30384c30c5d05c608681711d3e1aca81ac1b7037603dc0565033848e168a334c66f0d2d0d0e19486690685387e2d78e1ea0630ccc1b5502f893612747ef46838cd21a0a816c379204a0db40ec81b6a0570db41b78083066540a6040808306dd0cce19983350061409e1d183d4a04b06dc0dd80f70429408e1c186a4a0430ba4351501f87461a9280ec4ad0a7215aa80dc5410ad53a9e2a08ea6a03319743475017840a0f5a80ac5491d4d404e0b485229f17137c7c5501185ee403e0fa83c0a01b15047404fed85420cfa794c66b0bde3fb2774c3751e523ba2805c65f1a4d400611d9000a013023c80150078caa0daa802c47b1db6) (ReplayFast.packedGroup 6 0x20429a86571c45022630285a508f2033c065808500fe00a400b80891b022bd459786ef0a32371c2b1827f1656311420b427f87c6121c22f827e8ddf181457f40899b02169423c808501022c6c5998b2f0a36122c1f1808904ff110c39d81759d6a1082044cb33010a2cbc0408b1b0a360224661884081130214597807f15ea00a400b845908be2cac2898416801f181423c8061010a01fc03a808301022cdc6c08b2916aa1bbc3978b1b15ea2c8c5998b2f0a36122c1f1844905a6146c1a8873f0e7a1d0478b8e9f0dbe37e40ba8089001e09fa397cd811652169403f8025010602042818b0316862dc41a882d316c21cbc75b8e9b19ae339c5ac8191032e3c8c58b4b61810a2c945c64b2996aa2ca42818b8096ab145459fc0cf21852cde59b8605167e21e25a6c7c7223d2cfe3eb835b10260e3c3eb8d81029a2ca259bc60510f21f5c59b8b1310252cde1c78b7696271f1c547808a8f8f020c04087c6951f0dec54747d1810602047d1435b810602041ad87c786ea0dba3ccc2d1044600fc62f46058cf61634877447988f21e640408b3f01062db450580cd01821f443e3867b19d61a7c3028b7d10de0d443f88d270a4a204c19287a705ee2dca3e3c7d10f8e433457fc0cf019615923e3c0cd0196020c040864f0cae33ac3e3869f1c451f1e0408b3f01062db45be83730f8d1f460408b3f010a39a23e3c3510fe11e6633c8e7b0cf23a843cc85a501022cfc0418b6d019a032c00b802716c2171c1118b530caa1bf475b87c716aa092414c8e5704fe2cda3e3c08316da088c0408b3f00fe2bfc06680cb053e2f6c13f834d166d1e66065802502a62cb40418b6d00fe098412e8b73057e2d5414d814d0f3111e606580c1004a449c5c4808d08f21f1c1a48153165a1f445a690e904291f46012801702b2338c58947c7819600943e380cb004a17340a991290fa111e603f8aff010a2e1c5c1845f08f244aa3e3c15322521f1a895c0cb004a054c3d99129829a2cb25c4c85f0b9a21bc8748d87171143a60148017099e3794874843a971321e406780cb10a6158c2a08b889cd314cc7348840a24f032c0128153165a05343e6506986fe41a2892c28f06ee31cc16180f9015504ae197812b0675448e1578edaa243196c32f8133137135a6325868d010601fc6b482c10115447e5ec808aa23b1274297511b8a56391a88cc0ed01d62afa88bcf3f0b85445624d84a30bc518fe31f8338a0d30c1c8345113862a3d9a888c21b05963daa887c72d0e4911be2378416a21b089c41e510b88ba3822884c8a9026a26a2883c65d0cb6197c4d94cf3826622724d9c9b1135f26e42e689b4935b197432f89af0ba2174c4d649af8cba197c4d785cf13652eee093868d0cb6197c5dd8cf31061441645685cd115d440e869862e8cdf19bc1ca8696a20316342f250ff8bfe18bc7b18630a1fb366466983411bd143ee1a48a8e9f8f0e1471683bd04f23f1a87cc65f1c7143de17b8d6ca1eb149c2ae50f38c16163433d85c2a1e30e8c1e94639847618e2877c60b0b81434e25190d2a1db114477b50eb869609ba85ac1e1216943a62878416a18f016c02e806116592c760e481c116393dd62b481fc9ec73f7c6db8e6c809301248634331872a0cc41aa452d8a5a0dc2785c28f06de0dac32a81211e1617a26d9c58d1b652f167ba8f631789439e236804f18b941de2fe83f0a0eb020c17490d6a0471a340db4f7583322f127b9cde30b56363277cc2d704a13ace1658e218b561c2a707ceb316a5346e03d80791a3538362468ef88def00ec1f0845f0dee36aa344c29f08be1a226d5c0e100dd36a686886a48c830d1432085089b4336846d48e0d0b5e38826d0ce0f1b42169c6d54e0f8b5616a47074c5b98b62ea2620cc411739316e62d819518953106620819518a12f165eb819317893d8e0cb8cf89eb3217c11d87a68f471e2c3d1829f17a91be601f82a10df230da5ffc03517fd1c560fe86f10e293b3e2c38ece9e5f043c0b94ecfa1663d8a75fc37d037135ae6b582969d7b077c1b381109cd32e2428d8b86984735ac4c74b2587c6121c2104b0d83ca3ab238ec71d164a2c32584cc2302ba2c225e0c07b00f22f026bdcba11736367c5cf4cf1846a179a677c159174532f603d82c905363a2265dc72b0da5229e1bf8ddc911f229c0fd888e996b012c0a04cab81fa0852650c49907da1092385c70b084200340088e8c98bf1ab465546818a9e14c231cc6810c721662467c0eb18be01ba465c2ed1ba51a2634488c99c622332461c0591ee6092245fc47f096922d602c82488d131a24464903d11691a26344851111951a2645a88bf0d120d2446181fb1dc6233c635ce77070641dc35248bf8cb6330446788b51c92232428888cb1dca0e541c788bf1a4e230a61dc49b08ad30ce1c18d5c986316342e14c2d84f2372a614cf750c02178a612c4cd1d9d2c9e71888a890eb03cc2418e8890c70dec18c83d6907b0164856480f88da31aa3e2c5af0b5237ca3e0c0f31eb11eee02d8f2e8f5f03cc17e84b50e9a1c6211ac297046a178a38ec15f02ba30b233ec5870bc90e662ff863081ab17fc2f24023881a35c200ac02301aa00540a6867d01a614dc35283830cea0ca41a2401581aa1a4401185170732053432f8e311c6e00521ccc14d0f820344061806700ca018c10a834b0f8a))) (q (q (ReplayFast.packedGroup 6 0x19e42fe8c308ddf395c0ef836a8d1322ec11d89188bb308dc639457f89ba147210ac575020a0f340ed82148ae304840c44475921624f41c2896486b742cc13fc6030c6106be1338b8481a7361c2ff90ff1fbe18bc29b857501a5003e718800e8053005c013802882eb0f241ad4029862a0922007c00f019e00a42bf8424828f0c54318408d810a020c702406d806a17646d587590d8d007e64885e6801f003c04687d7003e11043c9401f801e02343eb80cb004a054c066806d10260d2c00f8d0306f21fc41d68385017f35340ae8cc8803f0d2c40987d7019600940a980bf003e0de40d787f1070a33240ad8c78803f007c0148017010240ac3f88385029a332205fc7d701960ca406683ad06f2369a036c191001e02343eb80cb004a054c03580cd00fe020c01383b900da0df468183c9079609d412c85a5017e36e46e88c0705920a745ff40bf801e021403f814d199a43145db408d84fe02fc04681470ae20de46814147819600940a980c1002e020409d820d00d61cbc0ad815f1929023634480cb004a054c05f827f019a030400b8081075a023409d820d08ea1e040a381750dde056c64b4175802e009409d87f502ea1e5a23ac08500fe01d40408475172e31346248c4b187a038401a82d3038a121c3dd408d819a09fc06583ad0d1200940a980bf00fe005c0408571036a049c0a08dc7028e2bfc04687f50fba0e140a68c968d13032c0128153017e09fc035807f01021cf42b88d03036a0de409386888e7b032c0608025002e020409d820d0efa04b4397cb0918791bbe1c5838f0f5902fe13f80cd019601fc0128017010202fc2b88d03036a0de40938141075a371c0a38aff0d12023472c87f4811b3964065802502a61eb43f2838f01191a2672c87e0828f051c792457184fe032c0608515042902fe13f80cb0182083405f427f819a032c04180810d1601b432886771c4502fe13f8017004a04ec042807f01021a2405f8ebb0ae21bbc2898e490ffd1bbe066807f004e07c45cc80e1006a1b8c2d285ab04b23142344cbbd0eed15c606580250692054c2b844758106314c0ae8c2a82eb032c0608083010206440f8812d041a30f4629835118b1051e06780cb1b8e14442ae400f887e003a05fcb0718b502360a6854919b1022e13285c680db0d6c589400f819a005c013800f00da217c3eb808b10ce09642e6886f011a02fc5a68813028e0e143f887d10d11051e03f80831ee609ac23a40bf90de033406580bf075a2f6423c40bf80fe005c0418027017e09241bb82c0817f009400b826f21d60f241ba8d030f2604ec09680be811b01b442f808b10ce173443780cd004e0964134831504da3d646ba85ab1ac5022e065802502a601b43eb808500fe020c04085a50dde022c134826304da02347e78b1306e6204c3f883851c5a378c6648c031b1a35cc1f181470f31022e03686ef02ea21bc03f808301161f4415f87f10bf708dc76a408b8fae01fc04187a70bf61fc40458813070a0bdc6da8dcf04d62f822fdc7a7002e009c3e3834b049217ea377c0cd019601fc04180810c0a388c046826504c6097c15f87a71eb2359c6b6829d17bd1a2612490ea8bf73d6487b881288f30334065808b075905d604187d700fe2d34118881310f20e3c0ba826304be11d615f8bf30f4d05d62e285ed1f5502363288e8a80db0234036802504da0d240ba84750a2632d223ac0cb00fe02040da8f7b195505d6041826d00fe09ac15f834904ca01b4060861b019608340ba827f8a261e020bac017004a04ec0658153017e1ddc3c587730476053461340bf80fe02045ea8c4118b616ac5a985d70eb21c0a036c0cb010a01fc0128083010201b433b8cc10d1609b413585150a2610e421b82bf195632d423a81b50f0205d405f8bbd0f6505d603f8081036a02146328c870b2a1e8c5d540bf80fe34d405f416d973616545d340bf810a01fc23a808302e901b60b68e7b0d16033c06680cb00fe0094041808104da09ac13282bf017e322c28a8513087210dc6558cb5036a1e040368bbd0f9901b6042807f08ea020c6d0806d1a6a05d66338c71175a1a24644406d9032173440e400f801e11e40ba85fb0b5609fc43587cd019a009c12c80cf0196021403f80750106020430c808900da19542438e23169a0dcc40587e9071e429c57e8b3d16d6070407182d1186917ee066802704b2033c065808301022d6c59c827f0c32022432a8e2316be2d341b983510fc21eb41c787f484ff021404185e682eb03340138259010a020c348827f0dde2d6c5b18b69090e0f8c2d382d50bf605d43af46ef8d22032c0428025010616ac3e68153029a2c8c5978b3505a2121c1f185fb1ff6329a13fc27f0b561f340658085004a020c0a9814d16462cbc24383e31c1e108213fc02501960334013825904fe054c590427f819a009c12c808516c60f8c243807f15f6020459c808316b6018406780cb021e07242818b670d3e2d7c1a8827f0aba14640bb86eb0e82112213fc5750aee2d945a380e7032a3a5a044c085010617a2007c0cd0196020c0408605001e02243288e228113003c30280cd0196020c040808904fe1702044c6050112033c06680850106324213fc6551c45022613f86ef0112003c30284790196005c013907117b23a847ac82490a062d6213fc605001e033406580850106) (ReplayFast.packedGroup 6 0x2e7416b8ba5058e03445ad83b705b22ecc24e8bab09422ea41f184a3175e0b445cf82d7174a02f4085834d06ce2e5c6fc86e51d6a25ca5adc2d90c222eca57dc2d91766034424b8afa96271a8432685e290d7071c58945458b520b647b587030e9a1c8c2a2473396060374579870b82062d9236dc5a50b7a1d9c5d446d585c63b7216dcb9f05ab01ec14d8e8681a31c2c5d680d109062ebc16a8b5b15e503460688af305ab1b6c43540d18e662e640688079172e07745ac40d18e162eb439382db01a22e740df82d50da91cce3858bad0e4e0b6c0688b9d037e1ccc0ea81d915e62e5c5d2807905ae1b52393c0ed01e22df216dc6db17520b6c2188af285b70b6c0688b9d05ab0b5c16a8ba485b7169436d8ba9037e10a45d3803b0f7601f416d46db81a22e745af8b9503c62e9416b870b175a075c5cc80f116e62bcc2408e1d0b5e2ecc3858bad16be2e540eb8b9901e212040ee8b9700f206fc0688b9d00be078c5d282d70eba1d0c0f28baf0ad22dcc57984b308b22c4c30d86db0e4e036406b85a50c321a442a585190a362eac3dd86e900762e9a5b9c70b175a12045af8b9503ba2e5c03c81bf01a22e7402f81d7173203c40f18ba505ae1b6475a8b7296bf1c2c5d6848101a22e7402f81bf16be2e640788503175e079c0f08ba5172e0b5c03c86d91d6a05745798b73886e2ec47cd8ba696bf076c7f8470b8e1610e4579470b97621c2c0748b9903ae2e540ed8b5f175d1c2e5c180d1173a06fc2168ba90b561c2c16b8b7317492e0e5ad8baf09161d7a5b3c5df17552d6e0f281db16b50b6e6508baa81a306fc0688b99153e07540ed81d915e62e5c5d78ba500f22e8c130825d17422e6c07582cd00720b6c5c140d181a22d9a5c1cbad085a2ea424587ba81a305745ca8ba304ba2e6c01c81dd172e01e41308ba103c62e9416681e5175e03445d980e9037e2e0c7428b9f0d6a1c142d28ba909161ac25c1cf350e252e0607780eb16fb2e6454f8af296e7078c0f38ff1172918f6167863c96e310a45d44b6d81da0b6e24187ba81a32dac5d881bf01a22e7416c85a905b62e540ae8b9903aa076c0ec8b97175e2e9403c83411d4603b45d68b5f8a061d7e2168ba885b70b640df81d7173203a43af40d180b601ac0df82db01a20b545ca8ba503ba075c5cb8b9900f203a43ae8ba30e1e2d7a5b5c48d090a2ea45b4c42d17590b6e16d81d9173205745b3c87915e50b6e43c8af305b601e45cb81d516cb05745cc42db95e62e9416d81bf02ba2e8c5cc826104ba076c5d08b9b175e03ac01c848f0f752d8e5d08b6184c22e8a5afc26117420eec31ec61f06010b560ec8b5e81a3036406280d115e60b5416d8b9f174a18f45afc1e316b72e645acc15d17292ce6034800f01ba336c16382eb05c22e7c5ce8ba104462ce47b587030e46106a2a2c2d908fa127c24984990bf22ebc5d68bab01da1fc42a284b696ab03b43dd4b4d8b7a2d1e2508424967b040c6f7444588fe0f84222416d974e0f7c0b6484184c621045d04a9f8e6621e61328ba28e671ccc435c43117511cce54f8baf086e2e9c43c8b9d1762003c07e80630b560f7c24584210e663ad4747874716a62e7c1748b3d172a075c6f790d7093a2eb45d5886b17422d0e07986230ee52cf654f8ff090f32ec421c8431175a21e45d44b39801e16ac2d48ba91eee2eca59bc6211efd2cbe0a9811d21412cae0ae8af296530f1c7834b1b82ba1d6a58bc5030eb52c4e2418f2a9613079c34f85df1b892c1e3f48b9a9607018c07f80dc95ff0714166875c95fb01ec16986d88c1f120423f8483090a2ea45d58baf1766021465090d30c1e2e8257dc2cb05a22e847a48b9e95eb125c34f85750ac52a7e03180fd086e076c5d3843108722ea45d683df09022ec400788790946037416382e905da2e7c7628b9c92e7108448cc5ab17611ece0e881cd0f662e5245fc039117703b4037481d903a108243cc437174e0f7c5d981510c3a2e84134816c90df2e84435c26d1745219e0798623096d217e2d58f6a908305445d8416d8b4e05b4653881d9fde175240cc07b1869204e5cf8c8f172d202e07987ff85b238323fac00f17611d7e2d4816f0ebd1fa61358ba28fc32eb42d282cb02de285c36a8481090a120c5d48bb3175e183c5cc815d172a07943f0416f8006002c0b7460f83b6127c0348bb1001e183c3f480dc8fe301f423f86d48fd303f457985bd173a16940ed8a170fd22e943f08b9508520d045d38ef91d22151a3f4c49f0fcb1a7c7d247e182a6360c08e85b28eb7054c5ca47538d22158a0f7cc011ed505463f08c9b0b4e0b3c24081ef08421ccc3a9815083df003431082cf01e6120403081510e461d6c36f8743096e07bc2a1856c8fc30b3c387875b02a11f5e5d082cf01e638345ce87d70fbb09745d147d797422ec42d3862101e62e6c01c806f0fa31b143a887cd9c62175a3e3c48d0bb62eca3d9cc99172d1c564c583bb038a1c523d6c37f013606f23d3cbc512e51e8e6e982768f3342648544797949e0a7c50c46ef86ee1bba15fc01b01560afa3c9c0ed1c0e1dca3c5c3df194d1e062a98fb88efb2bc457085af154d1dde02c841688df014c32e865f08dd050e02b814288df0fac237477388b622fa3afc2d90da900a601482c28e7f1cfc2d485ab15c51cfe55485a7153d1cf677a84b48e5f)) (q (ReplayFast.packedGroup 6 0x20647468b9f04360d9c6468c8f1736352c14c83b91d122e82128c0b31752111c5ca82df173a0d041288bb30786246408f82df1d462e72128c25105be2e740598ba9023e16bc751839b81662ea416f8b9d0b5e17b42248baf02ee2e5c010802501a201ec03e835f173e2eac24d852b01ba3c342f085ca84a30b7c5ce8449175e05dc5cb80b31752034406d825100f601f45cf8bab05d214ac5d985650bc216bc2e5835e84a30b7c5ce8447172a017408f86d91d9209445d982e91c5e2e7a128c0b31752047c2d7825085bf11245d785b505ca2e7c03d811f05be2e845c08447172a01741758ba5039e1b7c3a087331dd63e5406d80d10b762e641dd81cf0aca1a440a6839a8e6705dc5cb80b3175214642958f19175516ee2da82e5173e01ec08f82df17422e042238b9500ba0bac5d281cf0dbe1d0406d8449175e05dc5cb80b3175215dc3588e471756146478c45b582ee2e5c09181210056285c2da85bb0e662bcc0598ba916c21f5a2dac5b517651cce059884117511bf625187e48d63126c88d45bb88922ebc2238b95004200940688bad092a2caa2dbc021004a034406f872701ba12545d643c380f601f45b38b9e872f140c5d4417781662ea42238b951fe21ccc1e185b7088e05a486480b3175205dc2438bab0f8e171a0bbc6b117660e5c5d2869f004a1ccc5d086fd004203445c085bb01ba111c5ca81c900f2017408f810b1e123a6c1db834d02ee146478643978e662e842db8b9d088e2e541a083968e671ac45d98447172a008401280d105c61ccc2ddc6b11766111c5ca80b30b762ea21e1c6b11766111c5ca80b317520f0c2ddc4a31fe111260598ba9088e140c5ca43c381662ea42238b9501a205a43588bb317421bf422485b7173a0d045d28ba31fe20094010802d00321a7c78383b707860ccc57d837088932e841cb8ba50d622ecc2238b9501662ea40688503175e107457a8636872f1bf45c086b11766111c5ca81c900f202cc5d4805d023e008401280d10ed63c2477583970e723e542818b9f175e16ec06e85df17560f8c22485191e1a1574348857707360eec5cc476b81662ea42238b95004200940688b5a8dfb2e043588bb30b6e2e742238b95039202cc5d4811f0216034406d82ef05d22e945cf834106a22d341cb8177091614645d786130ac91ac62db8b9d088e2e540e480b31752047c2d7848d0d621bf45d08b8116be0d0443c8ba48dfb1ac406d80b3175216dc5ce8447172a072408580d105ba0b845cf8ba506a20d04281876b16be2ebc37e87271d362eb45c881768d631ac42238b95029a2d7e0598ba9091a111c5ca81c9023e01e42db8b9d0b5e3a8a358c0b31752111c5ca8021004a034406f872701ba2eb424a8ff08b6f00ac2db86b117022e844b9c2df04b11ac62db8973088e2e540e4807901662ea408f8b5f17662e8c1328bb115e6169c3584b5f8b6e00ac84a497381662ea4015848d212a2eca48fc69f1e190e5e0598ba9088e2e5403c81c90216047c2818baf00ba3bac7ca8f091d36375c1a88e3303220e5c1dc891f173116de0b480b31752111c5ca8021004a03444b982ed0b6e2d6e23e848116572cac06e45b7888e02cc0b4897305da16dc2d28447172a072403c80b31752047c5d182650d622bca4b9d0c91fe61704329812490f30b841738ba1173e2e0440c475390f22e72391c447172a008401280d11b6e041c5d28f3f06822e72059c447172a05342238b9500ba047c059847d093e126424984a1175e2eac5d68bb303a201f439386df0e9a10a45d38bb10c3a1dca2fcc4b1000e0932059c447172a00b40688a1717062e945be80b3017607440e181c9175e2e645cb812102462d7c5ce84250bf216cc697870392e62eca2fccb5b1742047c01680d1142e10942d285b304a22ecc38186210e9a1c8c25b85f90ace1d4a5afc2eb16bd2df65c18ba5088e2e5408f802d00420094218842515e616940ae8429085a2e645d38bad1762356c01d87270c1e2df25c1c447172a047c0168021039e10942d2843115e60574214842d17322e9c5d68bb10c1e00ec3938b5b16fb2dcc5d08b9d0c4616f43dd86350f9d2dce0b78ea296b7111c5ca805d023e00b45b982df05c20b745ce8ba5173e073c03d8b5b0db21c9c5b44b73888e2e54010802501a21cca5afc0250042034406e8447172a00b450b81d1038607245d78b99172e06cc0908b5e96c72d845ce4b5f85a210925adcec91f5e094a5a6c6e51d92088c59cc341049925ce59c8bb08b7711f425084a3093a2ea45d78bab0a3638d22dbc021004a034406f872701ba125c5d645638b522ec2223c0d11d590b462db85bf0cb1047e0158a17058e0b442dd8bb304b2158c5ca811d023e111a2b1c025058e008406885bb176600ac16882590c1a0374305897317522d340688503175e158c2bb857516c204225a6ca9f04ca33bc5cc4b2b975a34bc0808b0996562e624b9c2d112e616ec5d94973805a2d322ddc2d1059e2d8a2dac259088f16d42dd42d1973a0b445cf82d7174a2d6c1b3897305b22ecc0688447175e2bee34f8b0909da1592223cb9d05a22e7c16c8bb30bbe2eac16b8ba516b60d9c5cb834d00422bec5d680bd0216146c6fc86eb0e82112422383e316e234d25adcb9d05962e840688025058e25cc16b8ba5004203741688b9f0056263c18b83ac92e7) (q (ReplayFast.packedGroup 6 0x22ea034c00300c62bcc2238b95174605745cc83c900ca037c02d8a171d3a00343ae81491c5e2e7c158868e801b01ec03c88128007111c5ca806500c62bcc001870b1741000e03280df00c62bcc02d8447172a2e940e780030db23b243ae86bd001a2e741a085f8801b111c5ca8ba5039e018c579805b00ca037c001875d0d7a00345d38069006600e45cd822500ca031c06180c100c62bcc01082590b4a00c485683e917563ac45d44069888e2e545d281cf00c62bcc02d806501be000c3ae86bd00d1000e5d28447172a0194061802100f601f40058b9f1756000c5cd8227107a2e9c00686bd1d3a2ce43ee8b9c801b01940318af3004203440c08d2f023d000e1788063046e09c403280bb173234bc082806315e601ec5cf800d00060bc406f86b50b4a2ec4311806f0d7a1b1439687510db6175c31a84e90f9d02ee0318af3088e2d62034c06315e6019e03280df00dd01960b68ba900ca019c24f87b3175d019e0b68ba900ca111c5ca81cf174a02ec06881c9172e020403481d1175e362c381406584262e7c04180bb02da2ea4034806500ce2e74165806315e62e0402d80d102ee1b6403e8bab093203741748bb3042a16940b7421580ce2e742b1835e842702ec0328067173a0b2c0318af31702016c03d86d902ef018c5798177175a3b1c0c08ba702da2dc20c0c03b117505de0b6875e817705b45d48b6900c62bcc05d816d175201940338b9d08fe2eac0c08ca082db0084068816d0176054c0bb4149804203440a4875a82db018c57980651702019c5ce82cb02d9052e01080d102961d6a0bbc06500ce2e74165806315e62e045ca8ba30426169470e8eb109162eac5d78b0902ee2eb42bc86b1042a06ec4744213972a01940338b9d05962e041098bb30b5e12341af814d1d45084e0bb8bad00ca019c5ce82cb00c62bcc5d885ab1d622eac2ef8b9f16a63a7435e854708662e9a0bbc06500ce2e74165806315e62e04240816d923238720a8c7d7175102d601c806f0d7a3b44658406780ce0b945cf82ed176601945c08bb10c3e1f7405a8b9a80cf019c0688151175a3a945d5817702da2ea20bbc151175a019c068849302ed05b60a88bad00ce03440b68baf092a05de3fa80dc82db05445d68067176201940318af301a2003c06e84971766169c16787b31d610546033806505e203445d8800f01ba0b7c0318af3176201945c0802101a205445d485bd093e12645d98baf1756095c0a9816d04a5054603281510c1a2eca0b6c1d11729048e01d879280cb2e840328bb0823f2c6c5cc406596c6019400780d10b5216ac5d98ba905c63db2032c06315e605b4032806700d22e540918b9d1752047c3e48341174a2e8c1338b9b007201bc35e821302ee2eca163c0391dad047e5d1816d023e01a403385c5175201945ca817796523fc208fc06315e6019c5ce80691752048c01080d1174a0b5c70e848116362e8c5d6811f173105b60b68bb3001e018c57980d1076a2e7416c82c701ba05dc1708ba5088e2e540e7834116d62dca1dac3b5001e018c57980d11e7e108c5d4825b1736048c1e143b5876a2d8a1e1c06315e600e401080d10dc62eac24d8b17175d0ed60b68bb300c62bcc06882d9058e3d1c5cf817716a63a7435e83b51752123470e43b580c62bcc037803b05762e9a163c2d9001e018c57980d101b611f41638e1d17521da424f8499175a2ebc5d5861d0fe215140e681d304462e5c5d28b9f06ce352c10d8b9a858f018c0bb416d801e018c57980d101660b8c5d680dd0e4e11f4250849d09462ea45d58baf1e6e01f475a86e300722e6c12d8b9d0c22018c579802101a235945d28b1b076a0f2c5cc406390de1fa45d884351766003c03183c3175a0404068816d092603745cd87531762187c1638b81153e2e642d4821b1ed6370c764829b0e262e7c71d82e7174910d65d8800f00c60f0c5d6810101a205b424980dd17020bc454f8b9905d20bbc5d283bb0fd235ea0b6c3c3175a04045d8800f153e2e6403180d1175215740b68bb3092e037417682e905de2e745cf8ba516a63b243898e85160d05b65d483c3175a2ec430f87e9086a05b22aec1011762003c03180d10b56169c5ce8bb305da3b721e1c753004203441e1875a88930b2c24085ab10ce1d1c75a8ec916e90f0e1658b8117622a7c5cc81c308622ea42408e20873712047cc42df9742188c5c08259044a08b45cd80b5173d094e02d807d059e11f459b87bb1a6a00cc1f48e4e84a310a45d38ca100762eac5d88b611742188c3c942139d3a1cb467e8011194d06062528b810fc105de579812381d22e645c08ba10e4e2eb40688ba3023f0f4476140b3820e1b52010ca1701662ea40bb8b970242048c010848d0916121c2408bb3175e2eac5d685db0cb21a6c2ba856080430b7c5ce8449175e02cc5d480d100421c9c5c085b7175a2e8406d85750e460b8c16e855d17662e7c2d782530b921cca010c0b31752111c5ca82df173a11245d78177172e0084012811f0386073c5cc8ba5153e15dc37e8af3176606042fb8bad10162e846ab83cb1c0506062bb80c701b63e9472383a50302084a08fc2df173a02cc5d48251174a047c17082e705de2e845cf8bb300f6088c70f411f823e0f0c1cd8bb2823f0b7c5ce8251174a02cc5d4891905be2e740bb8b97088e2e5402e811f0056) (ReplayFast.packedGroup 6 0x194c326852f0bb62f6a58ac37916292f7e19a813a8dff005437f47ed8c161fb25edc54f0d412ebe0bb85e2905b163c61d47d3a03e193c774852e8f6b182c682418d86ce063200acbaf002918e62e986388f1f0f7c3c740158fa600543da47d389d21f4c1948015207220b2257c4af1d292f560ae815913e905ce087851902e52f2e1c290b71c592f161bf82bc97830dfc05382c4976730bc63d850318fd00562878014976310447b44baf8a2a00525d6c2051de52eae32b8b83052a0dc240dc81b10b52ea632c83691ad518d68688634974f178c2f482e91ad52e9633a814d04960d1a5d1c1f118c1142e820850a974311743b24b9f9bfa37cc5cec50319a52e6e0408f4097330a6c5ef43b78d420eda202c46100820f7c1cd910f08092e5e03b807d17952e56293849b07e52e46458854911452e361bb836a971326042a4896a89cf139c27e4b8789be25625c1c4ed09d600c25c0c92d12fe0e144a845658d4615925bec4850c4212da5bbc10307960c920a1ce6f028616825bac11f093a2dba2ecc2f10bb1135626a8632851b164414685e496e71ad42f24b7180de21e401b800296d7061c276812496d3020c77845f580f217d25b3c0791d31217e10d885e86cb077c1b2857093af15244eb4b6587460dd41b549ef81ca367a4f5c9ef13e217344f54b6391c623942e688e096c31a8c86986a496bf01ec16486d896b701ec03b8bf496b311dc6d7847296970dfc5a58e4911392d4e2678ed296a3032406c820c969b12743744b4b8a1e0dfc5a5837b11220ddc1df8889070a22125a5c37f06f62c2e58588909673103c7b44b3783f631aa37ac6a90dea08f2595c3f90b452ca630f83bc963704cc096889e85a3049c72c4243847e090c018422f845e0cdc1684b17825a33ca585c1fb11512c266698caf0b2a332a583c1f1214d2bee16b82d31b092bd64ed8f1d115d2bce35a825905da19f254fc11d1db1141626f85490a09285e33686751261274684389d28f8f04143e349bf85ae2ce24d6c3771e1524661be901690270dec87d47c1890a1f02118c813046100160e580048ff7121c3fd4063820e018a466c9ad220d21e601a8daa901f1244407454583461512437c0771781063e0ee818e90830de45a548278cf2170a40cc05d1b590e760e5839c9027209c687480b81d61b8a3d1c7a304e905de29581768457015411547f581ca2d423f8c40f08e51fa61c28dbe8fcb17bc31247e186d23ef419947dd8aae3ee23ebc6791616097472647cf86fa10ba3e5c3951dc91f2685e82c48f8f125c057416d86f605b205fc0bf16ed1ece3d980dd0ab236a23d9c5571f050aae04782aa8f27182c1f8476b899e145a3b4c5e90bc60ba430c475fa20618da3adc14d068d1d4e0f9814d09250cf6195833c8e83350c659815d16b91cce17582588e4f160462746358c6a1a92391c4ad0c551c361ca88c08e170dd48784705890212d2381c041080632ec04946fd8c7e1662375c0d10ca6432a1cbc061072d1b6e37f85e887670bbc0f3869f07661a7c0f382ef094615940c183b6876706e475f83b28dab04b4099888a8d6f19ec2a986150d411ac620785a28c6b0f541e990d30d45183e043829d108917e61758dd88b9719ec35245c99c561a922e2c49108ad16ee16b8b548913122469645b78372013c0db45b580aa01440dd456386f610ba2aec1150315151608a81d5031502ae02780aa892704b40b04447a10e277a21ac55121390f0e2288f5e876b164406843978f16123435b40e38082038c0ca8ce902e50b0e147837705850b7e2ff86a285b743642c58589106e40ca16cc3190c6d0b563018c1e856307c41df425386fe06da128cde91b7a0d44694424d826604b444d421591ca237c25688cc8427021424d8d54839f04b445741c98a8226fa0d9c9c10a8227420bbc1e120a905be1be87ca82db0c641e941518b9a18920a5c3291f8a2e120a4c43309f9047e14785e881a311442f440c386f210ba05dc48303a61d72057c2ef1ab101a61be83d680cf120c073845d0a3605cc3758e9f0e821b3c2218009012501960ef90b880c70b8c3168324804303c47da400d88da02ba001c447172a018c5798b65000601940818ba1059a2e941678bb3088e2e540068ba90a061bf45d7400d80060b245cf82cf17660b2c3828b9c800701940618003001a183c697400d888e2e540318b088007111c5ca8067175e0e5c0338003001a2e740108065088e2e540318af302ba2e640818ba117460f24847825d173634bc06f805b06963f7c5d887050c460b6a033c003001a2e740108065088e2e540318af302ba2e640818ba11746031c06883c9075a09745cd8d2f01be016c2bb8f0704222ecc31082d5173e0d8c3eb902d0e1a2ea2010c06315e6111c5ca8ba300ca031c068815d17320f241d681031a5e07240e88b97175e0d94783802102a22eca010c0651a5e111c5ca81d1175e07245cb806315e6285c12881b305a100362238b9500422e6c10d80670d7a3a741268ba30006019406f806315e6016c0ae814917321d741e4800c80cf00845cd806315e600e40334021888e2e5403280c300c62bcc010815d173234bc03486bd03022e9c05d8ec9023e01ec03e8b9f221a2eaa08fc06315e6019406f805b02961b6205dc065088e2e540318af302ba2e6469780690d7a304c0318af3000e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x251e6ec86a08e3b1c7462a8b4902b6327a36dc9470111115601884550db5312e2ff8d8717e70b7c350862f18960e625f0d0b1073116c62c085b0928f194c86645f98cf6182c2c685c30c1619ec3da85f90d45248e49185d11241173e4a385ce972717fc1898b0b8c9a03542f185ff073218bc858802f0b890c4e2ff83130d410f0e2a78be107862fcc7c74967a0ce259a4ecc9d916150a9e04782a6971f10d406e4b4586d6077c1b84b19829a24c24b9c01b12e51e66718879889d7060c27584550a6913c627c84f109e52c1606380c90c3127ae171832488eb11d44f2d09b07160e3c475497384ee25cc139486590ca27aa4ecc1f303e225d24ebc14d1259219643285d10ba627924e5ceff139507260e481b293a310b42be444f889e17a24e6c43704e907264e881c90b9a150468241c9839214e44e649d193a217344eb49d183922762223c4470a722742355cb1917262c145a286ab171e0f6e086806682db05b41ed4d6f932a15244c24c0b96aa1eec0708c0a9acf359c2d485ab1be9359e6c885a71b35356e174829682db2f640b64d4d818e035c10741b39a9a06ca6acc14d1249355e7578b0d0d4935564ef81f3116127760a6891c836727742a481b29a9b14e40d94cd59bea366c2d58dfe970f33546678621198912be2648c290af90fee17686a2871b0fec2574029810601fc01482c082af137c0ab414f871a053c1a2458989b62e1a09cc139026e1622635c09b01b92e5e269863696fb1b04756811d215511e61d18478942f03cc5be46678cce285a282c66d0a092dde0788c6a831b077c0c6476f86ee1dba170c2e116ed1f8603c8b968b7700e42dd436186c21f82307c2f10c1d2bfe0778afe8043071c010471581de1c52033c1cd00cd31ae0e38f7498cb10fc6354c51a052319202bc057082d1fd603b87f493db0bdc77d4641829a19024a6c3ab07523142045c08b0875252610490c1022a3afa2e7c94d0b9e25224f4c5370f7d21964f485cf13d9101e0a68860856f0adc43243d59d5a3abc0eb83d48027004c3958406924f248c2e789269a83125424b83b69a6b15044eb4d2f8d6a0af2696c1850ea214cc32b90b48ea3061429a45d58ea21752694c34b0f4507262a481c896d70cd45b54d0f863e09dc13a8dd305da18c22a8c55119190b6616c82bc9a0b14e44e54d039b9a091a67ec37f20312d1e5a384a90d41091e1238241006133ce06380db09ad20de00788370b121672677c6010dd133ae5a3862e99d307c444742d99f960b020b6d0e305b21f1c0b644bf899a12fc06e4ce7898e3e1c206911319424012671c0190159275e4eb89bc99b716dc0568ebe99b3031481b44d38986134c06e4cd79b9a413a666c4df0a9235ba2a6c54d0c2f114c29746158c2e185406e4ccb859a02ea19ec127067932fe1bb90e0802b16dc00a460d86fe029c0dc4499872a152473c4069841201a20ddc12703750fc63068e0109320fc2249c1f109250c4e2ff831305bd2ebe2ff82df1f4219443268baf06d930be2c081569853154c6144313985e20b2182c30506260372657cfb10d4d2e765ce8dfc976f2edc657829f197d30261e58b60980b332c604845d08b63012604cdeb08c23022665cc0b1bee117c6f64cbb85923612655c01b052d11e623c8c60994f0ec475f4c978a7215ba64ac1831035322e64587e71eae037263fc31d18fd1f4e2a787d297570d744164015802a2eaa273c01509cd2da600a8b68973700545cd4635802a18d25c1c015170508ae00a822a96c300545b04243802a090a3e3c0150f8d1ece00a87b28ebf00543af47e1802a1f82646c0151eb51b6e00a86da842700541094c8b802a35da16ac01505a9322600a8ea4907b005441e40b3802a02ca057c015015d321e00a90688b1300542c44c7f802a3d7263cc0151b5131c600a8f6298d700547674c67802a41d2632c01520610c1e00a830698c300548684c5f802a435262dc01521a50b6e00a82da90830054420439f802a0e7a199c015066520de00a883698b300546ab4c53802a336a628c0151a81313e00a8d5a8637005418d4709802a1c223f3c0150fcd17de00a85f6989b00546c54c4b802a36da624c0151ef92f0600a8e4a81bb005406e44c1802a1302018c01500612eb62ff828f105a1a825b7c1f10781201e4348bbd046e049c5e08fe3100d1bfe37f8b6e8787153c26542358bfe11441e18af9046a193417382de8fbb00541be85ff1b0e1a3c32286470fba0b7c35085e321a214ac191820520462eb475f90e70c6531162ff8fa10d42193c3268531191e0352620c5ff0a9e2f6c5f08fa10c9e03546478680977307d45dc4c3d825a3962088c1110a6530a600a8de50992155418d8d7e984b08ec82d4bb5802a0dfc71c8315187e2ed432386450bfe0b7c61482890c66309435041bb86fe029c86f81bb087a404a61ac37d1bb930c611d86fc985f0b9c11a8c1f184520b67af882d01a930ae00a85ff0c5e0e646c38b130bc636dc32682de984f0c541cc4c1f8c9e0fcc5ca8f8298270cac7b24c039c622d2a40dc3771035300600a90cb030e132c22883670db6179c6c584cd0133026423b476f851e401c08f40b181621dbc02885a28fb30de43ec909097ff42cc07c832481a303441b390ca81a3114406885e70b1a10725fac4cb21da194c5f9c45101a23af42994be18a9e) (ReplayFast.packedGroup 6 0x364c4a68b5d01fe291e6c482cf0592291c6cd494d82023654241894d1b12040c6a1851b02be31a24a6cbc50e8e219e76388788a3701ac062851a831b04046ca8483018a219c3a387451d8e1ce4365818d1b1203e408180ff17ce350c22e8c391299146e7498740831b04046ca82cd059236346c28ca917ce06346c7887908562d720c6ce251afa146428d8191031a3422654c0f501ee2d746a1815f0e823c3c63448678202365406f84b308ba2f9c07c88671b1131960808d951b2e120c0398be701ea03e407b8d8910ce2d7402d81011b2a120c06f87430bea1d0460fcc991a112f1608088671b2901ce0808d951b2e120c06f807700e632cc02e81d10eba2f12039c1011b2a365c24180df0192031c06080731a8603f459e8b5d1b1200d403786c70e9a219e4338d9897db2d7401a81011b2a120c885407380ee04046ca8d9709062fb4010805b00e62d725f6c1011b2a037c5e2c743096611845e24bcb80ba32ca582cc69160a364a5e2c4291b1d2d3e6848c9919652c160c881951a1204546544a478bbe3612080c101020e09d24f1c74102be3c54634494d929a1d024dacc3918d126b66a18b5d12fb1d044a7c15f129b3a4c6344929948e1a3a456c4bf08ed1dbe75089a48acb314c5b485648a3f1dbc22ac65f08aa253c29289e287cf07c40b8cfed0341010e1948da3067614741f383390a3e0884021817088ab2fb44be88ad08aa24a41c288e28c530e0c35286a30a6e17b42b783bb0c51238e76a8237077a372c1788279178922b64718bed12fa3b545e589288edf39244da4455987a22b2227c94d073d02061bd8b4f051e32fc3b789ad089e19441b78cb7093a31e471f808085b30dec1478cbf0ede26b4774849d160a38fc16c4187830e11525f6c9e317da158c4da4beda07a24a24f1c8e31252278c0a5892893c73f6c4f14b158a7215b40f5906084873d547cf824292e338c458b475f8ce619ac498470d8a5630ea092c6530caa04922d0c4fb2175161620885a087670d4c1d944f9989a01fc1d944d38c3a12d222bce3112590e0641d898d0b090cce1be901882db0d240b641379a0a25d205fc08509f20fd405f84570192036460f40bf89f218dc18f8137017e25c4191856107ea02146818315066619741c0868e866704dc05f8971064615841fa80851f86091a09bc4f90b3e176c31740bf8b0e167c1fa8085017e04da15ac70d117904de29884ed048d02fe18f852b170a13e480c862f0bb60ad42ef8085064616741f58059162a079419983f90ebe0adc1c0824704d2099c0da8127026e134c05f433386660dca58ac49b010a32324b8c4f9010a18dc31785519e0a12742ed859d0b3e1ba402c85510a562fb42be45518aa214c41208b82911f352c31846d9926e222480488c089f310cc7b444d389f211d2191cfa10bfe126c7b4862f0c621ba42ac8c6484ff018403e84870db1028e0de81b9022a32d2032c88f064607cc4b8405580a2131c0518b3919d101466778ce900aa014413f8b15052600741bc804d00b208dc0418d3520ee33ac269817b00ca0db4193833899d733ac21d44c38986307a6a3cd35185533be32e8cee9a6b177c6bb4cef9bf609fe11382971a9609fa674c22704912d7e0728b5e968f00dc37146af81e63a1c70c829908b201222dac6af0b69272e69a89ca87df0fbc5a34c718c5a31c2671c4970c3133862d590c489cf10dc27341b396ae06ca66dc4a31edd335e015801904911f261bf87c88273104409c859c98a314e46284cad8a72141a628c4dd195a15ac28e83f919c1312612488b51ffd307e16a862e982f235c09a887a980304b443d4bf580aa09225f6c1031735028e0518f4a8e530924113872897273c0c43c494986f23f4c4a4454d8c9e15325c7c2131a8d2d2624f84a10d4d2d160f381df19ad252622890908d67044c82744139cb21acc1ab4015830600543b643b19292104c1d8494d851e424a161cbed0b5e305a052c377051e0b0c052809f089e01fc1998c51168a25346d5844d0bcd21ae1c1827c81a3114408f876f0ca6034242dc653183d1e163f68d728b1f160411d8598889f163c22746418cea19021b0c0f110d50c8e1dc8ce881a330040688bf4810302041b040e38382038a05ac0eb01690c3e61583990bfe0c6418783230c5e32241d386a31f4219443228c490ab226445c9418b8f0a15345c74053851e44940298b490032007460e8cdb0caa062c42d4cdb823e2dd422b45a182721682653c5870bd233bc33e4c1f983e178a09cc653027213f2209cce308252526104837d19b5050e08c8142882708244a48ca68817104c20588409b8717fc33e4baf86ea0e8c5d74db987460dd42c3902718da0f5a029d12500a60b0a6dbc1e101b936d604788d69b5f19f441d829701b61ba26d6c0c5208935d604d8f9c975b125c24a86a68ddf0a3c6ba8bac83171bbc0c545b58b6a40d26d5c6130c22037215bc051056d36a61d290da9b4f09e421e81549b43126c3c94d9f8cea19c44944d8b874e06222e2c4c50b8935ce30591010f6a41241448d729b0717fc7f044d5864213526c0c5ff1f2535ee71e86a6928f17fc4a382de9a8f127435047338bd2178c3098d4687f7096439983fa9aef17143174d758c9a03526b9c555075934164a283851239327e2f285e70b1e115a62ac55921392d26892804f0585)) (q (ReplayFast.packedGroup 6 0x3ea44c7409d822a04ec0a08191034e13bc5f3807388c21c0a01fcc9900422d7436e8b0d0d8200642188d9100c210e46ca848101e236640168025005610dc6c78d0918d204340c981c11b2e15a408b8be7007e3abc6c6403f80f20e0c6d88e971b12361416e82af2246210414b403d8d8e21e2010c06b03d6057c63486dd0e81000606280c100022f9c07a89ac800302746cb80c11a8604046ca85690906037c03b80f709661d143a187490d961bc401e8b770126000401f80350042358c5ae82691b120bcc04b403d807a31a40608d4300e603140c88195023503de0808d9508c203dc6c7403d8202365404e8d970182350c2b4848301be00f40cc81171b1e03dc836809281ef01cc0808d950192116422e86e91b2503060608c6901fa2d74084815b02e632ca060c073013a365c2a28d09039a04240608229018a031c064870917ce01dc07e8b5d006a040c6c481011b2a02746cb848310f2302c35f82cd059e0b243658d8d1b3636141b182970bbe0a645d08d928183031406380c90e122f9c03b80fd16ba00d40818d890202365404e8d970906358c43c8c0b05421afc16782c90d96366c6c28ba10bbe364a039c09d0212195c28c8531018a01cc5f380f501ee26b2039c10900e6064409080c503120da46c2807b06ca363457d809d1b2e074c0608b5d01fa350c0cc818d18d103060808d95013a365c241803516a901ce0808d95013a365c08480df01822f9c03b80731a8603f40818b5d1b12016c01a812302e632cc17f8f2f1a120a0411580911b1a332c36442ff90ce1b92115c0fd16ba04241b281a302b631a20b9c11d0a75048e04e8d97039a2d3a039c0c117ce04046ca809d1b2e120c08480df0ad201cc6c68a9f1966045c0918d8e822f11848368d7c80e702746cb81011b2a07ac0608be7021203140398b770776362407f8741023a054a039c09d1b2e071c0808d950ad201dc24180df0dda1bcc3a7874d0a9612cc349845d1b36364c2ef8afb00e61d740308d90818304046ca809d1b2e120c08480df01ea03e407b8b5d1b12350c02d80c1153e36341dd82cd16ee1bb42fa8c1e818303dc07a8740813b045c04e80c11a86042406280f517ce05cc0ca81991a1231a42b8818d80962f7a0b9c18d1b1e04046ca80f517ce118407f8d89013a04240608d43045635f436486d30dc21d343e08d9b05fe2a7c1b2891f196605cc68442ff81fe362404e81090182350c32a8651018a2a646c683d907762cbc659814d10f902760c68d8f0182350c0808d9503220bfc684811701fe03d46c48be7008211846be809d0da61d343e08d9b076636341ec83bb059a1fdc39a848106cf10c46c842ff822e06440c68d8f021203046a1822b0caa19440808d9501be031454c80ff01ea36245f3804108c235f414086cf0da21b4c37887170e9a1f046cd83b31b1a0eec16681fd05fe12ac5978bcb0e6106360c6843716b908ae0e281c31b1a2a7c659418d80d6045e65480c18212195432880c9018a2a6407e8b5d0182363c5978cb302b63e942bb8c6909f6330428b40c1818a031c064870917ce03f45ae80c118b2362408486550ca2195c54c8b2f1966056c2bb8c691caa045c0c6829905420a746b18d85045208ac38384eb052d06360808d9508c20632140c1090caa194432b80c715320a6414e8ba91b09048e084812301fa0a046a1412382122d740ad812285030564091cc69022e168208dc55d1a11042608d81011b2a037c0848d9100c212041b38be7024603fc07e8d891a860a046c784610082110c6c68d990c461c143a387451d6a1ce4365839b07c6359c28c891e888703f46a180ff1b1201dc0808d9501be0b340e28a471c310a0621b812386ce2f9c0808d9502123644240811b0192031c0608b5d0246350c62c8d890502046c1b38be7020236542308d8f0182032406381231a8631644e6412383d6048a1f1c0df018a30e404987fb16090d9e08d80f501ee048e6a189e316b90426084894d17cd042654c80c9023636642148d8f0202365406f84610212362408180ff16ba0d9c1f18d9b024632848288d930d361dcc30d8e3e87c7121426941239b1e04046ca8461010e046c06f8a990b66048c6c9847f0966159c3058cd886cf350c3a286cb0a3626d2091c47b1729042608d84291b1e04046ca8461010e2a640648d9905e2188c2188b5d02120a042bb8e47024612146c98d9b1942149c2d942818202365406f8d9910f2188c672411b823604046ca8d970ad2350c07e810304e906365c987648237365c0c68d91129a2f9c1b38d4301fa046c5f68d92823703f45ae8035129e04046ca84831c12040c6c480fd16ba01dc03081011b2a120c06f80c508c2177c6c78d850592046c75b8f171e1237840e68cb31926342208dc29d059201841408cb10432358c41e886716be07340e88d09023632ca1b3c07700c204046ca836706c225f45ae80ff148e36221b3c94f02023654241897d16ba03fc6c482cd059236346c28bc50e8a1ce42ef8d9307c6117424484430a06342428c8cb306ce063a4bec06b03d603144be494f9b3631946c481031a8603fc5ae80c50a06253c6594ca9818a26b2632c07700c204046ca848301be0b3c50b87430eba17d45a7c1d1169d291e3118d98929b03e407a8274831b365c632818d1b2625345f380f9148d25366cb8c65031a) (ReplayFast.packedGroup 6 0xa422886db0dd60ed42f38187030a180c16a84bf0131027e11d89248053114401484c708ed00a6014809f1bf603442638b5881a303e42668636813f020c324868d0c9619143a8852f013e034423b409f8c9214bc3a886450c961a34041809f01a3132425f90210e41027e324909100523cc45ac402986ee03440928d2d203200a418a813b058a0af404f828716d212fc319413b824a0ddc3479019005234b4068813b050e0acc456413b862a192c1bb802905822e3404f8c4d0c6104be4c089df03ea22c2092c0d106ee14ac225812f0d1e0ddc3258315216a386c1b88c53013e1334092412f81a2112c0428377066a42d418d8f6681a3330c068412586ee0b04162847b051620f2091c20b040636a435b80dc82431b748258b7c82370edc1d881098c9e062a080c04f022a069c09d40f7810a17a2017c02f003a092207ac10101ea256c75083490212234c0b68cc11cf603dc3268f33134503d608d8897077203d4108813f025a2e8a08dc10911a60dfc6ee810081eb040432d810911a603d44d586770d16256c480814d092638e444b40f581ea256c08d838f120103d6080810911a603d43b7411b920219a408488d30bda051c59489a6821b17ec5c24109920221a47ed8237170a268a07bc9a51356269c83188d301ee040671889a881ef26942f7866b1f2e204a07ac81302da0e0c6ae89a6807f3264586803e81c71f9c06fc54f17b60bbc35240c18cca1d7a054c0010f8a335204ec0cb03c204940184073818e0b8c88b404b9c762bfc387403fa09614c2010cb4d1b5d004e03e847f08b63902002c113196900060028d950026350c000857b0042083c47481d71b2e32cc21685031b2100860098d431532331c0098d430042012c5ae4021800a10e46ca4005800200840098d43007e0014106403f80e63644009803f1a85001604e8021000a004c6a180011532080c0608b5d01be3b7c0548c690032056c0a98cb281bf2a6400080131a86008404e82031d71030675c8eda813b01cc6c880131a860004010820f007f075c65981db1049008600280131a8606b463480210026350c0398d91007e32cc04e8577104902760398d91000a004c6a181ad013a00fc65981a503624094412409d800a004c6a1807315320f3c6cc8d430772364424080611b1203cc311809d1b36359c31e87190eb21f3204ec1a5036206b41378d8901e631a4684810d03222a641e985b506a611646cb81cd018101ce21880050026350c0398c69009e06b4000809d03ae085c287820e813b00140098d4300e631a476f8299035a2d742148d8f007603b402d8001153232cc4748d971b32120c0e88eb903aa07646848d8d00f202746c482cd20f502761578afb16d901ce0098d43004300845ae404b98d200860ad86fb196500160028d8f0852004c6a1802103b6365c6c8803f0a0632ca010c0051b1e00fc65980131a86000454c843716ba056c6348283153200040098d43000a363c010803f196610dc5ae815b18d2012c27d807302de04fa039c0131a862a640008e37041d012e1e58d451bf6083201fc0130df6350a01ec1130b41008600289cd1b1d0046073873d012500165f38461008200140088021007a02146c983e1080613bc0128017028200fa01ec2f116ba016c230804101ce004c6a1804b0302382435f86c71d8e159c365874d1afa1d9425a81910532186c7a182e1037e363457e8815054900860028b5d17ce1cac01e4011800a2d746c48be710ce1184366873b0e8e1d943e0829d1b3636142ef84451b2500165f384610082001400b8019009a358c6cc85950042362461b86f90d9a0044419402186ce004c6a18419080a359c62d8d970a0614ec6594005802636640028be704d2358c0108d0900d611840398f111c2a0f7c1b340738d9a35f40cb8166809712142418d9b18b6365a010cd99001e004c6a1800103aa008423e8485060a323463f89eb1b3500860098d4303aa36642ca84610082039c01081171afa159c3668f431e22068c204803f826631a2010c0131a8607540008191041e159c28784b31e3e1d1c6348f11025e1022002cd9917ce11841fc80e7094a004c6a180011b1209bc31180051a12075401084b50e8a1b2c6be8191041e143c78f8637049a31a2010c4a5090211fc2418d911b26365c1f6847b0e190016311800f08c2039c0098d43000200845a187c1097212d46c98d9b0ace11f424180af1b2e36341098d4d05d206440028d848043118402080e70e8e1d1478886cb1afa02540c8819705320a746348d85027e33a427785930811004e0108b5d007e32cc0ac8c69086210dc02584391b22363c6ca83df090203c46cc809d1a12043c0098be7032a118408b8d7d00e6038c07a85690da615fc6c4874d1685004e01f8cb302b231a40108b5d009610dc6c784391b2a10c46c883df01e20274684810f00f212040e1805d002603d406080df1e4d03d601f8cb302b231a40108b5d009610dc6c784391b2a10c46c883df01e20274684810f00f2366402e82691ac6011c70a87250e5a1aa41cd821f044219c42808642802736640008459015a0a6406f82691ac2004c6b18d8507fa0ffc10e86f481bf36646c4826f0c461abc1598cba802709a46b08d631b0a011c2ca821d0025030603c8d991b1209bc31186af096a0b3416487451b1a361474d82270566))) (q (q (ReplayFast.packedGroup 6 0x143c0de807119323ab482581b504a6031401184fc80e307ac28f807109ca30740a48429086e2cc48638b2d161e03c424085a70b560d2c59a8b210772098435a88cb0e3a2c8c58f8623197a07b44ed40718a3e003c0df804300e210dc218843909ce0724131825504ca374c6628ccf1612188c4f341c98ab6072466f85ab197106fe021855b03922cca0ded105115506ee28781b19c6226ca0d4c5d30a3d068e0d1813e833318fc2cd41959c6222f20c6c3bd1daa0bc411b8c2d057904c61c78ffd077e0be4098418b86f2060c4a4881b207d046e2fe811a830f0dfc6ba4029805208d2006c0fb001905fe253838c82d716fc117414f824233220a2c67d04f2389a09cc3291b7504c61948fab109221a472f848f038e2bda092c1251709020604082d8823719e47ec872e822f2bd41e0897e821340f407a40e381c623bc289903901e9038e7188944818f19e473d8c0f08521f5a031d05b01e900fe2a787b50a2a04241a580c7219e018c21c803f161d037e1618c2080c7045c031864f0d0206a41424063818e433c6d280df00c610d426040638a9e1a94084806303be060c2e440638a9e1a940848fd51bbe037c06390cf0a9e14cc64484e50d4a10e45a2837f17b6042406390cf00c6037c28a8d28818f36942a780c70236081c0d186810a66193c06f8b8f01c5046e06381178a1e04fa073c0e7022d03860708cdd16e1044609988d6818f04246208da50a9e031c35286a70c9e1a040ea8dab018e153c352864f0d0232642978ca11e4a0424103834b0a1e25c45d940c7822204c4063811a826307640848da50a9e04c405782ef093a05141d6413183b204c4088813905d60ea42a78fdf02120d2c5ed864f0d0232642978ca104de02a45cf82370a3e3b542e741398a9e2f6c32786810212369409c80dc822304246d28103022235140ec8c4f029e2f6c521820c829f0764084854f093a051677b820c8223040c2a786a50d4e193c171852f093a0442098c1090a9e01440988103028a40641bb8d450d4e0b8c67e8b51022105164f58d7a826304242a781310a6614bc32786a5191e0552098c54f026204243538bdb0c9e1a04647867c8273036c5a88183195d04c624e86130222046e07e8515021234a2088cda50a9e2e6c0578f8f0d0104266d2854f022204241018c5f0416037430986a68213433c26881090786143c6d28111026211e42a78c790c9e1a040b48f2502121f4c7188b171cb21b62084d0cf0a9e046c03486a50d4e0b8c0838108826f0534478411b8222433c09884d108f10446098854f0fa6036c06480d9026e433c24884bd175a125c08d8110826f03642a787d30412114c08841318a9e1f4c09b8131027214bc229854f0fa604dc09881390a5e36941bd868f0c8a1a9406f8bdb0f66317c2ef8317219e03ec16041318a9e3694760813702fa04c41d2837b0fa6053c64581451b9a394c32f8242829f15346a041398c9e13b46c586a4826f1a043248e52826301a45d683068087144c021850f138604c40f988a303f61f3c4b541318a26010c09c89cf0a1e270c0988043026e144c46e8ff9046e08ec35889c8826f144c09c8043139e143c09b865f1ca625ac4e1814f031a25020a7c7ed014a245422a82370ea61e344518245139104de4e18131a0be2612021c17f0ac604c467b851302fe04c409c850f109a21444ba84df077e062c0c8837f026e0d340b5891d02420d2c194880710d219d40a6814f208e010c1a381650a12333c24585ba826f144c287813682ff144c28781310316061c289850f02fe237a0c3ccf70263144c09881f3030e2d2c2174187826207ec0f98513030e064e7358884830f064c1bc81871d962c520c9c513030e21a40c9837d11f5061e2898237030e39ac04f419390d223c419e8b14830f10442d141318a26143c09888df02f605fe0c3891c82f722a4220891c8263144c28781eb026205ac0bd89d882d705ac0938bbd123905ee1888e6282d70ddc42981b7037a1eb40bf817b014236ac37f41318a26143c26f8851109a07ac4a2832b032a05ac4c3833b024e04a409688a902622d2c0c981b7043a3eca0c9c32b0676049c14c837f0826094c0b48b010a460b4c777416b8a1e144c32f840d1ca627640dd833a8273144c287816b018643e40c98138832b3b544a2419382d606540fd81930a2639ac3e788fa832b05ac0c985130a1e030c87c8cf70273214c4a288df027220e44ea41938a26030c3e7894112d606363f4891482d7144c287816b1386228c3a9891482d7144c287816b031607ac4ec8bd90632218c1d283a7172d062e0c5844119ee24720c5ccf7115105ae289850f02d627640c5818d114623744b5812d1fda3e220c6c5130a1e05ac4ec8cf7031725d445488df02e304b40b8416b8a1e2ebc289850f223e08c422a8bb11b3e06240b584df128a0cac41489d48313228c220891482d739ac780888502d623c204fc09f1179061e287851310a621a47ed82370b0a27520c2c12d115105ce63b84e5183a0404865416fa15e167a0b6c3d1069501462c38c851ef610fc0288fd7099e1542028d077107618042c3859d05762e142f482ad00a20adc12d82370bfe0bc463685150a1e04fc0008153162e198c58d4153800632046318c7d19c231ea09dc3a11cb50496447867c81a32304473838b118d02665de89248053) (ReplayFast.packedGroup 6 0x370c872835d0645002e7188077001604b403c819e8017002c3ba800b00d21dc4434823704762e143c44069801601f403d806900ea1e0c714878680eb01ec5ee84410f7901a605c851100f6002c03c807700d201d43c18c1b104501a6005806900f201dc06f877a80eb002c03c807700ea1a143bf40df98361ff203dc07b0882037a03dc17716fe01ec0d287f282ef00fc3e180b901be2dfc32d80690a4a22cc3ef40df80d2002c3bd807b0f2a00fc3c39053017101ee03d806901be05dc21787fd00163eec3bd407b81be22cc03d81a59f0202e20bbc37702ee22cc03d417780d205da06fc0b90cb601a406f852502ef2dfc3ef40df81723e0405c800b01be1de4071807900ee306c28887e280f7002c034807900f61de45f1877a817301a4408800b0f2201e403b807583e20672005c00b01721e9403a8069102201dc03d868710da0144755885c817302e464a800b17ba20fa05cc00b045101d600587d50016214405c87a500162dfc3f78329048a325442e883f00ea21dc3f6835f0ce605dc43688290b2e0cec26c84dd07f2049c27e882e82ef2ed437740b9801601e403d822b06f2002c7ed901910b9002e0348515001501d603c807d0a41002e7f3800b00ea01e403e8077075e02e40bb87f30f560e3c695824d182105de03a80b900f205dc42787da82ef01d405c80df80f201ec5f140b980f21f7c06f8816801701e405c800b0fbe037e77087b08017002c29b80b916fe21243d540b980ea002c2b088570fe6205c32d807900ee0ebc3ed8385178e3f340fd8cfa801701d40bb807b0172037c005807717f206946a48075035607ec40b41ab80f602e406f800b00ee2fe40d28d49035607ec3ef41ab80ea037c05c866d10aa01ec1d787b1072a370206fc07502ee01d406f854100f201ec1ac87f281bf01d406f854102ed037e40b87f3070a1f6a05cc8a7017217842ef86d7104e1b5c65080de81730934005c1ab0bbe06ac03a88a700f201dc2f0800b179e34fc05c8d390c5e2ffc691862110e220343f5866d10a902e62f0880f016e0d6c655400b8356229c36b807900ee089c00590b105ba041c00d832502360d7c11080b788da3172005c00b0c62203a005c00b017202dc03c8077177e2f4c5e88bc3083616a40f742278356178403a88a700f201dc1138bcd1a7a090c317823317fe08d4690424380ea05da113c1ab0bc2229c03a8177044e18bc119c54110e1089e25682271682205c3fc853d15f22002113c79d0f522be429e879e835701e403d8d1910de01d4453865b00f201ec7e68cf502ee15a468b846d21ce0124621815f167505de03c807b1006215c5f180e280eb229c03a807900f606ac8178177044e3c947ef85db0bbe34646ef80af19ea21bc03c807b0bfe203c5ff8d171a1a15a440187a105ee212a113c1770356229c33b865b044e08cc736807b00f2344443782df0bb63f345ff8cf51a1a0eec58087de846706ac4538177044e1a7c03d80791a3a179403c807b0b1a0d7c6508d130b4e346a113d02f0cee196c2ef8e6d03ce43d46114177835605dc79290dd03be0eb20d5c8a70cb6090c0d58227114e01e403e807b1a2a0b9c678807d00f201ec68a88a7044e263c11986d71a16182c1af86770cb601e403e83ef1a6216ac69b4227914e090c33b865b00f201f403d8e6d04aa34546958d5b0bba0b7c1138fcd17fe341c67f8d1f07761e6c11d8f51100909564538243049b196c0d542438cee196c03e807700f62fdc3f082431e4a39b429485dd174d090e03b807d00f62fdc64787e0846b187c69d4221977e2f4c2d48bd080d30884034851100f201dc7248c3520061dfa117c3a3209101a60348375045101a6347865f105e01a47dd879080d301d403c807b00d208bc729864704562dd4227422f8f4a0ccc42e8fdb0fa901a6110806905e201dc03d83110f4a0a8c11d833310b90886110822f046a01f471442359c92208c3de87530f9e1e0a117c22117ba20d2110c2211c9208bc1ba865b085e1edc2208e370efd08be32d8b7f045e144c3f1422f80f201dc60d8e370ef103361a480cc81bf0d7c03b807b01be08d45f28be90bbe169c5f740df86be08bc03b807b17f6177c06f423580ee16a42d58c190bbe2d6a117c07d00ee30545f5422184421e4442882291292207c1178ad510d908be0c1837d00ea01e403e807700f6349c7ea864b14ca29a450d849b0376177c07c80fb0c65088603c8077045e1e9460d882f033e0884423422f9f76158c417422b96021fba114cb7f0fdd08861fc807d00ee01ec755885d1fa2105440f40cf948a28e43108a48819b2164687831f087218da00fc083010a0334067801e843f224c4ab81f5130d08763d38c571aa2354c5eb8cf907b6353a10bce3113b1083618e891883db28ec34741cd811e301a0dfce3111c906ee1cf836c82131d4c08441b1825a04cc43f418b989e2d820b2c34b04e5008e0938133025a38c428f802302ca062c2e68d588317049c0968133004638c44eb8165836206f428f81bf0ce606ec287886d13b6073473589cf031625441948ed50ada15cc2a1853f02ca36ec2dd8346839b30740e4ce6b139d06ee28f81b10b9a06ec4ea81c9183a33dc4e441c9881a417c4c441bf924a147c2e6892c80e301c42e9814d124d01c60a68922804704cc0d8812d024e05640af8e3103d6)) (q (ReplayFast.packedGroup 6 0x162c579865d079e09d200bce311982147c00b837b062230fc54783a5074e1e8c07e8c611b560a3412c80a91942009200bce311982147c18783b900ca005c3858dd5004e00bc13a8049009a30341248ce901ca08646de827b049d00be11b82250dae3bf413d88e10f1a2392013cdd504ee09bc6bc80490dae30344f78dbc802f01946608e31063a0c2c1e580171af23d64604809f0c9e194401386b504b22d9400d802b00da02b41288b111181009e37d90fc802f0194017825b00fa009c00b824880fb0f2c1858e311982147c1238df30152184462d8b3d173901967188cc10a3e0c3c03283cb00fa00bc12d8269000216ac04e80d9040636b421280230876372463d409d863a003c6d58c7f1692359a03ec065063a38c41878cc116c601f4056804912e501f600783cb06160c74660830f131238c428f807d0d6a000413985ab013a02a43538b4918b102761878cc11312003c7188dab0bbe07fc1018dad180a06f421581cc80fb003c604864d0ca20f2c71881eb0d222d9403e861118b636ac59e81ff176e06f40118137011e39fc0018b9b027e399c03a407d8d4e084c2f5406d973602e485f40659c620c3c6608b630e16019413b826f00921b5c42281ab17322ff2032c30f1982008c79e40559dfa2fd4001402d927e3bb449c4025893e2c4a00cc0d3004a014400c8b3f19b21c845e04019804a079c0f281e10196162c028851316720b6c2ad80bf003200b45c19097027e02748648fea804b2e141138f3b16720494012867f0b26186c13382691cf619342ce842916f237cc0368c06804b2e141138025063e3cec02882671cf63304327864d0b3a019459c80bf042201542978ca680cb07648464025804a3abc0698513044e0c7c84683af0196077c16d8b85044e19741338e7b219237ec09f4025844e06bc20c858b1cf619340b78513004a1b0441b8b9e804b009473d864d0b3a089c2cf8269046e05bc2c5830d018e0964190831f05e23cec0288b39086602b405f824b081604fc20c8b0f1932000410e815300ca057c03e85ab0d55092e73d864d0b3e3cec84f42279ed210cc31b41c79f562124247838f06520ef41df88691cbe03bc0e382848307089c03dc51500f6259447980f502120b243e58ee5111624cc1c183790306210c3ec836f0cae0cd4149876d209e3364109407b8a2a092c03d89608497092c71880d312c5092e12580f5056e0b0c76982d5894a15aa161c8f310d208dc462823b170a257215bc9650496150407a424b96a601444ae88c51fb623ca113ce3112c501ee1618fe71266229c4628ed5046e08ec4ae88f3029a19dc6ab82270d6201ea113c675029a0ca433b82271fb60d1c20c85ab12ba092c726895e80f703d430d867f12aa0adc2568ced00f636b467983ac859319d40a689590b1232b2161c88b021223ca15bc96312aa0adc445851501ea07cc82f42b786f237744b1424796921092092c2b701f235c42d140698bfe2abc09290e507ea370c7b484151a8e370c8728323191e0b9c73380691bb104966e18125170a015409f4125a1ca0fd42ff90e50b0e10fc5c2859d0c5e0b0c0928399048e11ac2488b6b191a078c05f42c38b3a157c31742bb864e0dca0a1c23720dd04c632e81428017002c098404b8016012a157c00b0d5d05fe005817e855b002c73042a380160e5a05dc00b01750a7e0058360852f002c74a428b80161eea143c00b10e90a160058af68507002c6b242818016386212ac00b0dbd0936005875c848b002c743424380163a22120cb8903e22e4211ac5530ac905162569043170a17b411b81448467440428f422b8d2201d2113c675029a142c32041559d06088203ac22100ea38c40aa89cf0a2a19dc34589c10cee2cdc4b44155844238c40aa80d31392010c4cf82271b06261437783fd11ba08ec278422781a6361c118851f128216048528c1282ab181c11a8c2a814b1824184863080eb38c403a8221044e02942b19080814b088411380751ff208dc052894106560cec0aa812d169505567fc823712d602944a08fc71229029679d89c90fda147c2e680a5130a1c9c021899e80eb08841138075046625ac115815511ba0bdc33e8279170a08dc15242358b0e3da464286e882ab25ac11a858702aa3da46428b4c846b177446e82791fd108ae113822a846708841198241046a18e4487860b0d0617444e342358c1608d2120c6390482243c34185d1138e43cc125886b068509062c3883b190a2634302823582963404488423384422d5c46c8ecd0ba23da446d840f0cf6182c1c0422b91ba272411d8ff880eb0884113822b00ea08841158b85004309047b485870e66103c010422b844208ac4e482210466174411489c684671a0c487422b9c62237411d878d0a3e08a633d860b21e61a8c88083a30dad089e28986770d16089c2c484f512b1089e28a905301ea40f448642218442274c2748916844308844d0903d122d08861108511138a245c3a98c351149088628889c512da196c48b87e90ea6250c6fd88a483df07bc24784831c2507be70884851c2d075e0eb829f05422aaa0ebca85053a2a1a0d5c8450c1e0a7c6b641a58d1a0f5c380419fa09e04fa0bbc1d718cd037e7a78d248173155c88e86a680fb37f42d58df080f712b42b58c750c4901e624a8db680ef0fe427b40758cba349a034c65d0d1e) (q (ReplayFast.packedGroup 6 0x1ab4085853b1932413c4b840c982ee02e60af8a7e8167004c56180eb0cba197c12e80df027e2a9c6928299032212c408586bf0d5a1b2c5598091056628b2041c6470c8a40ea039c65d0cbe0fac2358416802b00545028ac701062b442138ac900e616942d388cb15a501ce56384271592004c55a80eb0cba1a3432f80730eee0fac5658b471f3e07b2039c013156a03ac563846b00e636745654083802609d200ac01500262ad45028ad315a2151c35e872d0f1610b45644015802609d432e8647044a020c77e82b30bd2203c2bd801481070bb4112842d00261974346865b0cbe020c05982490bbe2fd40198ab5140a289455681ed053a03840c88e31182d02ce009868d0bbe0b02041c2590b4a004c55a8a0515922b2c01d880a80e72b1c2388a2480cf00ec01c8a8a8027004c041864701ed005606480b28027196c32f806700e60984133826d0172004c09f8971146628d451889f5007203a40ae806f01fa1af475785171d3a28f416b885f161a2744520401380ce01cc13680b904c2196c32f8191002a27ec0098c9913ee2f5408a81a70a2e16844f98f4d0ace0364504843b141e15f40738ddb08fe2832009c07304da098400a89ff00be019c4fd826713fa02e432e86470c8a1a3432d865f0c92408c4fc81b90b6e3e7c05f81c101f227dc28b856701a60364507857d0a6e03fc2e385c319b610a41718c4d141203745038595086a0d0416b8903121e004c2bf40ff8cb612a450580e58b56036e718851e81b327fc32e86470c8a196c21684cf01b6282a069c9ff0cba191c32281f701e2283c21684c50866317450585c714120c442d5859512ed0056033807304da02e413382610cba191c322865b0cbe00545368a6f01a602fc526851701b203b453e842d099e29e406dc5c70b5601c428f40d98436196c2dc86bd1d3a26fc53a83c70695034e3468a31036e056c64c8a4c802b019c346815d02be00540db8c99145d0056033807302ba03a40c8826d0172099c346865b0cbe3e7c05f8a4f0a2e00e42dc85670d7e1b0c36586f101a604540d385a10282286452c801b012216546be86f705321e5c52f8a5d14a615d42e280152161034e07481910cb6292c0e08ca303f902fe346865f19321aca05cc68d0cbe29fc509815102be29844948c99017d01ce0338073017203265028a730d1a197c069815f03ba07b405fc113033d02e656886470c8a098c1348001151210c456485ab0b8e197434680b9024210dc52b8ac7029a165449040738cb62b440338073016603fc1318001017e147c06c80c8817f019c5688073016619743238ead2166295c58181ab00e101ce03380b300e6191c322826320e62c0a059ca730d1a2814069815f1d2607b2033c0bf0166019a06cc5ab0b522b242508ad28193039406e40b38c8a192406c81db03aa062c5678531017208040b740678c8e42cc32d80bf15a2040c32e86450d1a197c06e81ab07e206bc059817500462b3c56681ed027a068c790813f1f3e28945338a570322043c0388067159611345c78d6f00ae118456340bf8cb605b201ec68d142629fc0af815d125200f453040b381b2032406d8647016602fa0d7c647222906ae06c80c9098505d6324861682df196c0a9ce31088d034e0698a5682a305741368a12824b27d40ae8a3081731a3432d865f027e02e2039c6470c8a036c039412392e228c207ec65b0cbe25c451740e58c8e42ca069ca0502ba29ca05fcc890bc502e64b881ec815b0e2c0c640a58cd616046d18861013f13fc424409d8bde19ac34b86250d2a074c2d8862705ae0a1a005d0850015023607282a105f501f6079824480db00bc6254065a0ba09f2017ce49005e19dc718814b1211013600b8db8805f009c01f86770cf61984718851f214a24247c689b0804f2a8401780270cee013448488fd0cee3f040328924809b19dc02680f5130e01b47e089d480db013407a80658c9a3c6c2ce404d805e19dc33d864d0c9e019481e883100da01344d88869046e08ec46b8315014a43ac5cb86b504b2031462a82be80db19dc0178065207a1d4c3ee889c80cb0ca40a5903d0cee26c44c186770cf6147c4d789b9095a1604415866102a217cc2f8882920be1efc2cc8bf10e46138c2708543008e08e40778296805f00bc33b90a500ca242447e84f307f20ff47b4892480cb198433b867b0a3e42947c686770c9a39244d8804d8286167a017c02f0cee360c4ed81c9125900be33b90a50cf6147c330864d005e24241948c85105226c2017c677214a19ec28f8661005e01344e48c5113a901363268c84805f1a442c08e5d00ea0fe4017804d0a723d147c6888521be10f428e404da0ca2472017cc5120c6237a013c64d0c9e2be434d84ca802f005c75080170cf6182c35183c9078a023460487b51b5217dc0918e31009a08140138d7f005e24b422088ae805f07ac37d8b87005e2772026c67b0c1602343da8da10c69005e00b804d079201940ba81ff1b561a8c32283cd0d1d01360328017079205d402682031b5615dc353404d80ca005c1a48e31079207ac10781db1f420132032c01707a204146bf820504160d2471881eb009b009c0bd802f805e417c496402f8ea6417c457402791fa261c3a98892804b010c28b40218476252a00bccc1002e161c7998b85004a09a43858021176200fc28b4025802e) (ReplayFast.packedGroup 6 0x8c8268a38805b004c5618a9305362aca00ec0090d6a004c004868d00360af4016800f1526003488c85b90d7a3b4400e402d8cba196c7188b62803b004c5618a9319622aca00dc0090c8e1ad446585e4801f003c12e8a04801f00245098e310cb619740098a03001a283c31189e70d1a27f46979088801300245098013001a007400780090b4a1a34575803d15e216f4570843b15a2097400d401d801e0024006801d005a16f45758af1007b00f4549825d15a100f601c865b0c420b3c32e88cf04763b344f3402d801a007412b800f0012169432e8ae11fea10ec45a8a93007212c435e872d164a2ba42ef80c8803b0024509401b858a2a4c237803909622ba47a98f36801f00240098ac28013003c009800904ba2ad2007c00f00260024501800d157e169454387d1117d003e00980091406003455f80ed0b4a1a3432d865f0c3a2b142de8abb08761204007825d0d762a1c45f80390d7a1afc371872d0d961ae455e876708de0f9451182c50bbe023411e80950122174c7a28db4801f004c55a80098b4a003400e80090c3e188c57685bd159a003456e843b0026446432e868d04ba00c401c85b90dc61afc57286cb07d611bc51582c5186e3e1422c81911b92003a004c01d0b4a003401682cf003609743e68013223216943aa87590e5a1b1c03785b9001200c454a87670b7a2a3200dc02d059e169400e800d159a006c56987550eb216f439686c7159222ec0048766805b169400e800d04ae004c88c865d005a00c401e827700361d5c3ac87130d8e0bf445d8879053200dc02a403d8026446432d87cd0eae1c4c651830080632a4412e8acc805b00e425888cf0d8a08ec2ea401d8b4a38c40068a0f0c46004c32e868d0cb6175c4f387550e5a281412e89fd01ca422421482c5141611bc5928a0c803716943e640158b9a06a2007ce310cba191432d865f016a0a8460b8b631c8628da006c03d001e005400986470d1a196c32f8649085a10cc03380730106036424b82ed0036169400682c5057a03ec11680dd0c0a177c147852f07ee00740b784c50af600b41eb8031031e028471880ab0482048a050c0bf04a500c6009868d058a003c05b81e9014205e4018402d80261a3400a82bd00e60bb42ef803d001e125c16280fb01ba0f740ef80b704a6049c009868d002a0af4147803d0cba197c0708e590059038603380e501c229dc073c59514d903964fe8595141103860ae80e914b61b8c52e40b78cb6197c0558971024a03f2006c42d00e6020c06c801b0b4a005421980670c8a19240068e430c0a14bc00e816f00e6003436b80d905da00f40078015002615ec260813b0e0209da00ec01314222b7c560880b15cd003603980d905da125c2f6803d001e005434680e11922039404680fb001a203c05b80dd0af600742db817d0b890396718865b0c961a3447388bd0cd20e0c1b582b481c3036421680730c0a006a046c01303ae288c50e829b1441006e176803d002a004c32e86470d1a196c71886b504b20af42f4801b16c602dc0eb8a23011a287206cc42d00e6191432385c116e5020e2ba8b8a80e70054044403d94260054219806700262b0c25886bd0e5a00f432d865f00e615d428b4073885a2b842198adb07be1a3432d865f15de122c210850314c2078c749892900e60bbc7188bbb0982145a039c1e30b4a191432580b30d420bac64c86b51c4500f6509803d0b4a004c323864500e610b421985c715c23fd456d8ac305da0f7c07585b90d7a1b14396871708422c942458ae915de02142fb808314fd01ce00a8a92807b005401e8a13152600e456b857b14fe10b403940c9816a2aca01ec645007a1a9400a80c919e6338c0098a1315862a4c56b8aef15e203ac01c82cd03a6123c14540c98c8e191401e86a509761da44078459002a004c5098ac3152628b45c98c36811b27cc05a8a208113004c138403d8c8e022424a8537002a004c01e806714262b0c5498ad701d60b3404681050af2135c22c806f0d7a1afc76387370d9630dc516880f15d210b4570827f0ff6072c73a408d80262b0c5098015152603ac01e806714fe01bc362871704e2020e0098ac315ae0eec166864b0d1a3a144c5808d15660a6451682e50dae03ec03c836c80e707140098ac3059a03ac570806f05161b1424684870e2e2bc45748e850bbe2aca033c0671412011c4fe403d802a004c5098ac3152603ac01c803d0bee15e4679806f08b211c435f8a2d0d9630da00ac0130cba191c322865b002a020c02c842700e609742e38e310a3e02cc24b80890e5217a43b48299051203245708ae914262b0c5538061090e03ac16580d90d4a2b5c2fb8a7f038a0eec12140d9802a020c12e86450c8e109c2e38e310cb6147c059808901921f1c01e40c987f2397446640b38e7e1df2041c015016610b432386450cb6020c505825d0b8e03944ff408381062b6432386450cb609742e380e51539020e32e865b0cbe1c04041825d004638c428f80d31a4a037c08a82990192061c09f40d3948216ac51a40c98772003c009864b0d1a196c28f873f092e06ec0648abb0b562a5a064c65d0cb603ac2a386c50e2e0c0c2e68e59129502ce216801500261a345098ac315b62b8401d83df016624a40ad8a6104ba032435f84b08193004c56180eb15c21a3432d865f154e1ffc57880c91566))))) (q (q (q (ReplayFast.packedGroup 6 0x3e32d865d004601c4007851f0b4e2b6200ec00100262bc45308ac315d62b8453f805d03860b3c50b80f309021d3412a401b8002001c0098ac515da298c5698a8115c603cc24081c304ca3acc5544011800e29f453c8a7309020f7c2d3826b01ce2072007c05d0c3e0b3c003868d0cbe03bc0e182a315ba290424282af014604fa006c431000d00260038439001200040098007086e10c456c8ae115762b8c52d8adf15ba07bc30f82cf00ba0744079828108c20abc5144009800e10dc004841900023fd4003865b04ca02cc06d40098002004c5698a57159e2b345688ac7156a0b3c0e880f305450006003800104d6001c00984390c6e10dc2188001001238c432e86470c8a196c32f808b00462b0c549800d022200b42ef82a108e60124516400d800e004c21c86370012197432d80010c8e10dc32284310116008c1328aa715c22b6c1ef804515d62a4c34682bd0bbe015422d8ae88013000400780070cbe32d408a800504ca004c21c8431086e002456d8ac315262bac5538a6114d62b8402380f30596086c1ef84811031002632f865b0a2e00040038439001e197c09f800d001215f2007c0070002099471886470c8a1a3432d8929087210c421b808b01a6147a006c007086e001c0f5806b0026197432386450cb610e421886370116008c0b340098002001c00983b30349000632d865f0a2e2b440098ab5001a2b340048567000e197432d8623086210dc5648ac70892000412f8a890b2a38c44f3400d8872001a004c4cf0011001e00680070cb6197c3b5400d800e00260098636800f001c006801100360024007801d0c4602e200ec15f14f9003e0048007001a004400d865f003a003c53e8a451a4a044c0ae8a5e801f1a3432f862314fe24a4692811302ba2982004c03d0022006c004800d0cb6197c0188aa3001e291409f8033032206b45488ca51455003e007800d0062197432d802315d5003e0068031007a004432d865f0b4a003c0198a45006a145a019c0132232197432f813f01be06440d68299009e28aa018c03d000e006c00480130c8e1914346865f0c4600c42e185c708462e2c1388035125204fc8458201040e02bc01940358cb6197c1a5820912e100c600d80070c42188c01e8013001a004488c800904e21a3432f8aa715e200d435e887900de28b401b8031125100d6165805b006a2bbc24180bb0bea093456b8a6b03a2382c53040359d3a1a340ed841d09462b5c0198929006e01bc362871703b60b2c32e865b0cbe0d2c4b883b9040a0bec5b482991566335c1118f13137e2982019c0130cba1a3432d865f027e037c0d6908b05820ba4643834a800f004c0048275000e196c009800d0022446400d800900660b2c38083b90602115c3898ec70b7201bc01b8fac8067004c88c8aa30e0229bc009868d07720f5c6b4803300de1b1436387170e9a0c0464d8e65017a2aa455284b7189a1a7c2b38cd88067197432f8033006e00ec01a8039146a2a7450f8a83028204fc08080df0c1a1ee2003c013001a004488c801b0012196c01e804107720f2422b805f0532001c54d82cd06021c4c763887900de00dc02b40078cba0b2c18087131d8e3b242dc887900de001c01b8059146628f466b83410a7628ba02fc01322320c0c3898ec71d9221e40378007006e015c02c8a3d06821bec51740598cbe04fc79081ad143226fc51340578cbe287c0188a34809f00d479c40418cb60d2c01ec013001209d2008c05713ea013c01e8a09003600244ff82cb00be003450780f30cbe3e7c09f81910022284402c8a15090a010422c845b08c228344f98c3b0e1a41340d6851913f2042c0898b1d16cd01660068a0f001227fc02f801b059600f4504804f00ae27d432f813f002228440c880130cba196c138851701be159c2bb82990f92026c4fd871509f2281a020ca05009e006c00489ff0596003450780f3096a1d2c38b830107721c02008c19109060a7c4fd81ad13e61184020801080af013c7189120809f006c006804f141d015610d805f026604a4156403d801a283c00d803d009f188c509403d8036007402c803d13e6013c00489ff0596003450780f30cba197c17e87110d96015411f805708b211743dc883d1419015e3468013007a0034507801b01e600744f98059009e00244ff82cb05fa1c4436587190e9a015416087af0f8211fc50a85df1419015632d865d0cbe230c46a88e508b218ec04b404f8cba0a6414e8ce9140100f6509803d001a283c2378a0d08fe007400d800913fe0b2c079865d0cbe188c3d782fd08b21c4c3bb8eb507d2282c2d58b24807b11bc00e80590cba0a643944031835a04fa00ec0090111006e0068013157e280c88c8009152e006c35f86cb0d7a016c009801d1472056c52a8eaf156e0b5c05d8b0d15810076009865d0cbe3e7c09f8191003a288c01a8d7d01262ae422c8056803b197c09f8013209a06b40898a7102ba295200dc0130cba197c0c08ab90b7221e40378a87144600dc51c80df1f3e04fc0538056801f00240068013141e2a8c55f8a9122320b1c888400980120034009800f157e00c400e829b0d6a2ac2007c00f0012006c00e86b505320234016803d0cba196c32f802314663b7c027814114da044c0ae8a4e807b004c718865b0cba08ec4f386230c3a2b1417682590056004c32e865b0cbe) (ReplayFast.packedGroup 6 0x16a08bc055067500c628a8031022e04bc098cbbd012504be08b8e58825304d404441178012143c28a8970821704b406741078b82036a080c3290025035e0cc8463024503560ca81011779032e17883150622042a062c5490a72028a054cc31119102060398066800f14cc00340798a6a001a038c453000d01b60be800680d3156400340438032045a01fc40102fd00f630d80db18660202015c60b045d00a606381f50171009e2c788c8800300047d38043001e0e6401483ab0c5a1a9c0658bf30ca2031406b807913220dcc01f802700d2193c6388439052a31240b240298052420c326835a80530e64615810719110006613800100521934625402981aa2f842ff85e308a603546c3829100523e842ac8c8d172d00a606a8291005617fc2f1802900da1a745ca803c80db00fc40480271cce31140048d5e8003309c2ff8d831616000202ac32b0652024a021c0430d6a0354326859107f5010e6c38230807f17fc02a8025007e3b9c00784af18520c24657403f8a2a014402b8055004a1e1406d8581008600fc00380df09be419202ac5ff008600fc003851500a2015c036842f1b02137c06f80550f020b7c000835d193d015628a867b185e036a021c03f0a2a1164287802f0f0217fc02a885b05be327c01283a30085015622c805500e2143c01740558bfe116401f80a9005e202441684d500a902a62ff8459007e10bc05488090d462eac00040a988b200fc2ff864d0cf603542f180db0d6a26341a580a880e300fc37789470f0201c2092cdb301b5048e11d88c882433924070411f9c62442202ece3100b9016e718805a80af38c402b41199c62355200ece310039045e7188142804338c401041159c620612089ce3121450446718821e821f38c409b410b9c62045a068ce3101a10416718812e820738c484441019c62300207fce31163103f67188b8081f738c410a40f99c62073a07bce31104103be718884c81db38c443940eb9c6224d2073ce3112e90396718897e81c338c44c140df9c6223f206ece3112ad0366718899281a738c44c340cf9c62224a064ce31115d031e718887a818738c447d40bf9c62242205ece3111ad02ee71888de817338c446340b79c62239a05ace3113b502ce718891c815f38c44c040ab9c6227c2053ce31132902967188952814738c44ef40a19c6224c204dce31137502667188936812f38c446040959c622542049ce3111e10246718893a811b38c4448408b9c622222044ce311161020e718888480f738c444e40759c6226e2039c4e5000d01c61448603193d011600d8b75023e0fcc1bb811f051e0112035cc1d000d019e297800680bf399c003405d926e36fc47e405b9cb224ea02cc1f102e1015e02d80570066252a02bc05712f624941c2805880b7016c455405780b6015c455405b825a026202cc32b077a3b541df81eb06aa104c14d837f11c1015e1dc800912f5015601f85550469013e81e8882809300fc003400180020c4a023c00102d50116000852c80870004611403d800235aa01dc001023100c60008d26804b0004729401b80021962006c5130019004e33a875a801b38c400d850f02f600940068013000e14e4714843d05aa1fc2012c50f003600c400980071f0e10f4012906b19cd0096714803a801b004c00380310036143c012800d00763a040c9401b8a1e006a01dc0e3123a12644ef401b8062004c00d855b02a600241d7834b0f32379a01bc0010d1d00c60008dfb0a1e004c00d855b1c62111c805834b13b208446a9401b9c62010c009c40d02e5003622381b3139500260008e36800f006c28a801b0a26004c00d80090a2601d40038e49132d001e348855b0036001c1be814d00190026004801b1c92144c03d400980620024612823b10d223fc018800904763b544348007018623b2004c03700ea3b8c01b81fb0062006c64e8008806f006c01b803b0a22243201dc037007a00ec0a589bc806f00f400d80450c36006401b8008808b004c022803d207a006c0638998808b01d4724899d1336421447f403d807a145400d403d806208ec434890c806300f401880750d220ee448689670271010672480f4807b3efc03a4031806222e401d903d11a100ee288801a806f40f44cc40358716238a019c0011bf500c60008e39000d00b60008e38803738c400d40238476066200ec5ed0bde08ca00dc001000e38e446e891510d23f6c11b8b851391001e71880068013243c00c8912800f062400480068027392447f40078456001c110801311423b8c440401384421104806890c802302940e34007800e23d4220888c801f000429240079c62062400380098a22392444a844111fd001e0aa80070a821a442ad8009025a22043e5814d110e0dd4006c34907aa3342004d00d177a2202003c8a108822432002c0f303f215ca001c1310005000600080130c620024003800504d60032002c001000e10c47fa865d0d1a196c32f8ad1004600140f6400d800e10c421b8001001e0034578400f8002001c2188ff5086e10e4009865d0cb6197c0118265000a02cc0678a3313c228fa006c00715c22b6c54982650f1e2a9a004c0090002001c009800d0c623fd421c84371716159c2bb801d003600b430f800f002229da016c0130cba196c52a8abb00e2169c28f400f8036001c0078a5714b6297c132844914a1)) (q (ReplayFast.packedGroup 6 0x3aa2022c03d001a010e0018089016e029c0478043002a02bc1c180070a1e028c15482790e3e05a41a880a505760ce201ec0150006001c01e80af0112143c73980a28087000c05b823b00ad00f6021803d00ad010e00a80b90562031a01ec0071f6e00de0399078804f02e40a080b6801b00340034025987a0232001c007001a000a00ac027004a08a400a40278062002401b8027025a045a01bc375085e001a00fc1230331006e0399058802b00c4003800d00061f3c00a80a301121d4c0504015802a2abc2f6831f0c6e001c00680031762158c06d80c100ae1a54062802f00e605240938bc8802b036c0038bb100ae160401b8015003602d422b8ea71dca0ca40ab85ed070601cc65f9001037d006e00a8033000e00345d88057006e000c00f80db007a3ca409d4015800e00345d8805701b600540a9804320c603ea00ac037002a006c05a4015800e00340018299006e036c06085ef0d2a036c01b80071762015c00a83b90a8203bc04e4043800e2ec402b8015006e1f9406d4037800e2ec40068003006e0c441bd80a7026e02ac43280db00ae1604060878d046e03847aa82bd014a021c13c8f7908ca2c0426c84df002d00de003800d0006219402b8c31016d009e0448027164d00d60538119014604dc2b9402f8a8202ea00ec0a3003a02ca015c0e3095a0262003c0070a2d009e04187cb0115001e01880068037115c3e58094800f006c0038e490271006e0158037004e000472e809b003603d2015c037000200bc04d8043017a003c04880350055010e0288057004e008a01bc183005f3974013c0271c92060a013c3f9004e00cc7248091006a00bc05e4035800200d404d402f8122056c02185a2804f392401380bd00b201ea013c001001e009c04d809100572c1c03d4027801e009c03b8e7c804f39640008129026a0e2c601818c80430114071401b9dc602fa003c5170006001c01680331672015c72480bd10720242003c03112e2001c73e807b0306016405e4007801e016a001c0070006159c28b401782d210f403c4007800e006c00b8003069a0004010812701f212b480e87bf20be01ac29b815f02b210dc219805f05722cc2010ce59002d006e00b810b1cb1001e00b82d10006005c010800706fa0d340158b1507f2104400d838300b9006e00380f70002036402b801b0b2e036a010c003000e0df400b80010656396476a8127046e00ac1fc84370822015c0108103062209c45d28456804312b482f846903d641fa003c0070006008480e8026800f000c0138007004201cc017843d13d2019a017c0070006009c01080170ec20fe4168806a80572c540354027802e03743f480de800f04840038003203a0082003c017000e060c76a8237004d001e00b832b000e25c419d4007800600844f48003004212b400b832b005e0cec093802b02d2001c21e8a7b010e06d40f58629077d00ae00b8003005e008431483568043005c00080d906560ce411b802100ea009e7e08e5d1656015a010c00300020394010853718dd00860108001002e0d3402f816901fa0d5a010c0030002005c195833b024e311c064815318062c52001c0030002008400b8ed5046e040c09e4021805a000c000801701f2396200dc67b0b961a8c034820d0c29000e0018017006e30f46014003802e006c01880bb02b6006c0188009176202ec0698b27011e047c001401b803602ec0108057047621a4059401b8036008608680168037005c1a680570bf2036c00a9063004e3f0428780bc802f011c01080171b72015c015801b006600040a9801501a9011e00d8021008e0124019804d01762c9c073811507cd01360238049004200cc10b80010036013482f8152809b011c02480210066006c00080d91192034c02980ce808f0154023801b004202c406380cf00ca036c8318057009a036c83180570d22023417b8d3301862c9c5c2850f046e01ec4348e27067e0e740a840c3828a050a032c02b00ca0232058c0330041015600d800102a5014e80880dc808f011c00d8441032a01640614003805e161c0588002808f00c402384410165011e00d81f3025a04ba010c01b012e0154049833902960082022c1f5011500ee0b4853700bd006e007801b085e300c09681308037026400d802f012213740168077008a3fdc02b401b9e76009402b80530132006c06d8fc10122000404a80730126165c1fc907d09f9006e02b8053013200ec02480e300020254305867b0b1a1e4c146843d003602441fe8760803701cc00d8337023a043c1a58cd2807701240718001012a005433d858d0f261814879843d0ec20fe41fe809100e613f401d804680a7015c024800100661fb402980150196115c7e48c7281c316642ec862a80a7015c37e823718e6014c17880cb01c22ef406f87230165038608f872301c1055606480890106002c04640e181c204d406741298252026a0a9c15502a603220adc83900ad05560ad815500ad056e0198095107206fa0aac033021a02520a9c44108ad0076198866f04f200720a1c14300ad01de0458135012101162c3833b067e0c9c11b80450b4601dc04841518e36369c152414385ee00543914141871e065209ecb8500ad04ee05a9063017501fe03f8c6a8273026c0c18075001602fa09bc0ab095a028a097cbbd0342065404780de81ab30c406a405b9c92) (ReplayFast.packedGroup 5 0xf401a8003007a028c0028089000e008c01480b7001e0294623801700d6049c637803b1e59005e0038003002a00a405b800f014a0014044803d0146311c0398023201e0bc408280170336049c0a48636802f008c0068003014e0014044803d0146005401480b7001e02940038c4700e60fe400b8105077e065c1a7833a802f1c7c00b846680530a640018005002a00f4082800d0046010c1df40058006001c002850f014500160118003006602940038057001a029c076802707120e1c01483c10ec6001482f8cf7094e01cc83c8244805307ec01140279cee008a012c02700470054014800f01d6008c012402980ae005405c8029006620e40754029802a02e402b823b000e0054046800d01ba0aa413c9079002a000c05780070cae01cc7db854900523f9473a40298006005404680af199a03aa011c02d00660054075832b00ae3f7405c401b803600cc011837f000600a400a8799075e03fc1a5814e805300a400d80330006005433387990d3100a6011801b000e14dc014837f0a92020402f808500da3b5411b8071060a0b1415e828900fd00a6001801b00660054011837f0f320ebc00a834b021e053a011c0570006006c019802300520294003823b083200f407190791d4e1bf432786530bda169c083403d8a1e001a014c15b0047005400d80330006001c0688097016e19b434c85370a92017c0b48356803f022c80680e28037000c00d800f00ae007c0118c3d014a004600880928047003c0448c03015a022a00fc015001e023461e80ea803700340018057002a001c00f8023004e023405780e501ba30c411d801b0556187c80a4027802a000c02c81548047005400180270079007e01e800d002a015c022801f01720e441c98015018e232405c861b00c204ac011823900522dbc4648061007e11a406b84870fe900fe030848100f900a600a80070a1e00bc05d8029007e15ba011c015000e066400d850f1f1602ec22d8029192d007e022803d001a015c003801f019e08ec00d833900463e2c2a4832f065a117c82b86e71d55007e0068057008e007c0068045007a005406e83930722001c024850f0221012602b8015000e03741e082f50152048c15190150035011e0228007011e011c1fc850f009601240d081271f1601aa025c057002a011400380470a1e0fe4047803d08b601240ce81a10396049c0358e4501ce0e441e082f5202a0a8c6184049802a085a023c0450c3600f40308057008e07145bd848101e2012c153827905a62bf412687570e8601245f88124809312043e684b70b4e3a9a023c03d00ae023c0308b7b0902067411d8b7b05520aac2cd80f30b06))) (q (q (ReplayFast.packedGroup 4 0x40f449540259c92008e002801a800f2c6c0d8838f000e1b52001d0530005008608d800280330064001401f800e11d200ec00713c9006e0038182802f001c4bc4015800e25ba008c00711f1003e00388f6801b21fc004800d201a03d2006c007000600340048183177203d2006c90b00121d4c07a400b92160ca458d833a80131454001400780060d247248031000a03d40078007001a0024005889f1e522262005c00500120034018800b01ea003c09f8007025a07cc6408c571ca2353430c8f911905003e00580310012001400780f5120e1d4c44d400f800600c400680cd001e004448d900d125d0046007800500620422007c003019a0024027400d9982000a005c0cd0005001e7508002800b144c001c0031762001a001c003000a006c28240038006002c5a9800500460054005800f001a007c10b90a6801b00b4005c007000a008c287800b017600bc637400b80ae00dc003400380460014001800d004a06fc0058194801b000c0028023001a00f40088f6101750046006803d002200144f680228023008c0028f61016900360198095007a001400680e30056406a001c011002e000c01e801d01690046011800500ae003c0084017801e008c002800d0ace005c04a8113005615bc0168020802f008c002838b004d00160068003000a) (ReplayFast.packedGroup 3 0x1e00280150266006c003815910c2001400888eb000a003400d802d13da22da003c005002a04cc00d83bf000a00540998003000e005e019801e802b39f45de8005001a00cc0028e5911d5004600280330019000e012800900060014020400f802a17b400881470032003c3188fd705e200141e081fb0d12018a008c0150bde00147248906801f00542f785ed00223f5c738800e802b00a408085af0cd600543498341002e143200ac3290cd60d1400a84ff0d31005600a85811ee1005e00284db003500562f785ed0052052c00b862f094a005c7eb901b002900a6194866b005216b4430809f0c8500a61948e5e804f)) (q (ReplayFast.packedGroup 2 0x36ec0028001002d003e09986730652136c0a6816302c236ec00985070a1203a420f82831d8e01bc01c8fac801b001c72480050002242c007866b001a1a5c019801c802b003c7d540118042001a005c0050015001e00280150006001c58d81331216006c3f480331279001e00280150266006c0038407120d) (q (ReplayFast.packedGroup 1 0x40018e4900460014771800a800700040018027000d001600280f4801700144824007800a26da000c00d001e0014003800d0652000400d80150016) (ReplayFast.packedGroup 0 0x110012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29786 : (runProg 6 (evenMask 217) (s29786,get4 s29786 0) p29786).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1.H2 := by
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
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
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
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
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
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
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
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
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h26 h28 h30 h43 h46 h54 h61 h64 h76 h84 h90 h91 h100 h107 h108 h110 h116 h117 h118 h128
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
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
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
  have good : Claims4 f s29786 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4439,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z788,Z5982,Z788,Z788⟩,⟨Z1731,Z6986,Z1731,Z1731⟩,⟨(R u117 Z2854 117),Z7770,(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4958 u91 91),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1046 u53 53),Z6346,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u7 Z1984 7),(R (R Z7135 u28 28) u116 116),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R (R (R Z3092 u44 44) u58 58) u64 64) u188 188)⟩,⟨⟨(R u71 Z367 71),(R Z5466 u91 91),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1207 u20 20),Z6725,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u43 Z2204 43),Z7308,(R u43 Z2204 43),(R u43 Z2204 43)⟩,Z3505⟩,⟨⟨Z632,Z5652,Z632,Z632⟩,⟨(R Z1547 u90 90),Z6853,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u57 Z2509 57),Z7554,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z4084⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4548,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z821 1),Z6054,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R Z1788 u36 36),(R Z7036 u116 116),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2888,(R Z7842 u116 116),Z2888,Z2888⟩⟩,⟨⟨Z290,Z5029,Z290,Z290⟩,⟨Z1088,Z6426,Z1088,Z1088⟩,⟨(R u71 Z2022 71),(R Z7192 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R u65 Z430 65),(R Z5494 u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1227 84),Z6751,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z7348,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,Z3611⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5767,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1582,Z6890,Z1582,Z1582⟩,⟨(R Z2611 u118 118),Z7612,(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z4227⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4644,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z894 84),Z6142,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1876,Z7055,Z1876,Z1876⟩,(R u57 Z2947 57)⟩,⟨⟨(R u71 Z318 71),Z5233,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1126 u118 118),Z6522,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u100 Z2061 100),Z7232,(R u100 Z2061 100),(R u100 Z2061 100)⟩,Z3353⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z5564,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1358,Z6773,Z1358,Z1358⟩,⟨(R u43 Z2407 43),Z7405,(R u43 Z2407 43),(R u43 Z2407 43)⟩,Z3670⟩,⟨⟨(R u7 Z707 7),Z5820,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z6920,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R Z2660 u116 116),Z7657,(R Z2660 u116 116),(R Z2660 u116 116)⟩,(R Z4342 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4699,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1001 84),(R Z6226 u116 116),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1937,(R Z7080 u116 116),Z1937,Z1937⟩,Z3018⟩,⟨⟨(R u7 Z335 7),Z5301,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1163 71),(R Z6646 u116 116),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 (R u43 Z2097 43) 57),(R Z7276 u116 116),(R u57 (R u43 Z2097 43) 57),(R u57 (R u43 Z2097 43) 57)⟩,Z3441⟩,⟨⟨(R (R (R (R u12 Z569 12) u28 28) u44 44) u140 140),Z5614,(R (R (R (R u12 Z569 12) u28 28) u44 44) u140 140),(R (R (R (R u12 Z569 12) u28 28) u44 44) u140 140)⟩,⟨Z1479,Z6811,Z1479,Z1479⟩,⟨Z2451,Z7478,Z2451,Z2451⟩,Z3823⟩,⟨⟨(R u71 Z746 71),Z5854,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1666 1),Z6950,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u117 Z2764 117),Z7722,(R u117 Z2764 117),(R u117 Z2764 117)⟩,Z4372⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4451,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z800,Z5998,Z800,Z800⟩,⟨(R Z1738 u36 36),(R Z6995 u28 28),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2860,(R Z7785 u116 116),Z2860,Z2860⟩⟩,⟨⟨Z261,Z4977,Z261,Z261⟩,⟨(R u117 Z1053 117),(R Z6362 u28 28),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u7 Z1992 7),Z7147,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u108 Z3107 108)⟩,⟨⟨Z386,(R Z5471 u91 91),Z386,Z386⟩,⟨Z1212,Z6732,Z1212,Z1212⟩,⟨(R (R (R u43 Z2213 43) u44 44) u171 171),(R Z7322 u28 28),(R (R (R u43 Z2213 43) u44 44) u171 171),(R (R (R u43 Z2213 43) u44 44) u171 171)⟩,Z3521⟩,⟨⟨Z646,Z5738,Z646,Z646⟩,⟨Z1556,Z6866,Z1556,Z1556⟩,⟨(R u121 Z2541 121),(R Z7578 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z4099⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4571,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z845 65),Z6074,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u108 (R u100 Z1846 100) 108),Z7040,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,(R (R (R Z2902 u54 54) u64 64) u184 184)⟩,⟨⟨Z294,Z5040,Z294,Z294⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z6446,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z2033,Z7199,Z2033,Z2033⟩,Z3317⟩,⟨⟨(R u26 (R u12 Z443 12) 26),(R Z5501 u91 91),(R u26 (R u12 Z443 12) 26),(R u26 (R u12 Z443 12) 26)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z6755,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2334,(R (R Z7360 u28 28) u116 116),Z2334,Z2334⟩,Z3635⟩,⟨⟨Z684,Z5772,Z684,Z684⟩,⟨Z1594,Z6894,Z1594,Z1594⟩,⟨Z2620,(R Z7621 u116 116),Z2620,Z2620⟩,Z4251⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4655,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z915 u90 90),Z6166,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1897 u53 53),Z7059,(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R u121 Z2952 121)⟩,⟨⟨(R u71 Z322 71),Z5258,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1132 7),(R Z6542 u28 28),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2070,(R Z7248 u28 28),Z2070,Z2070⟩,Z3372⟩,⟨⟨(R u12 Z499 12),Z5574,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R u84 Z1438 84),Z6782,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u43 Z2413 43),Z7431,(R u43 Z2413 43),(R u43 Z2413 43)⟩,Z3692⟩,⟨⟨(R u7 Z716 7),Z5826,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1638,Z6925,Z1638,Z1638⟩,⟨(R Z2664 u116 116),Z7675,(R Z2664 u116 116),(R Z2664 u116 116)⟩,(R Z4350 u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4707,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1008 84),Z6270,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R Z7097 u28 28),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u7 Z339 7),(R Z5418 u91 91),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1171 71),(R Z6666 u116 116),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2119 121),(R Z7281 u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3447⟩,⟨⟨Z599,Z5629,Z599,Z599⟩,⟨Z1490,Z6817,Z1490,Z1490⟩,⟨Z2463,Z7503,Z2463,Z2463⟩,Z3866⟩,⟨⟨Z754,Z5861,Z754,Z754⟩,⟨(R u65 Z1689 65),Z6964,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R Z7739 u28 28) u116 116),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩,Z4404⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4463,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z807 u76 76),Z6018,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u100 Z1752 100),Z7003,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u117 Z2865 117),Z7824,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨Z268,Z4989,Z268,Z268⟩,⟨(R u117 Z1062 117),Z6382,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u71 Z2007 71),(R Z7161 u116 116),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3211⟩,⟨⟨(R u1 Z405 1),(R Z5483 u91 91),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u84 Z1219 84),Z6739,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u108 Z2280 108),Z7334,(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3546⟩,⟨⟨Z652,Z5745,Z652,Z652⟩,⟨Z1562,Z6873,Z1562,Z1562⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7590 u28 28),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z4115⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4584,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z853 65),Z6110,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u108 (R u100 Z1853 100) 108),Z7045,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,(R (R (R Z2926 u116 116) u118 118) u128 128)⟩,⟨⟨Z298,Z5056,Z298,Z298⟩,⟨Z1107,Z6474,Z1107,Z1107⟩,⟨(R Z2051 u36 36),Z7209,(R Z2051 u36 36),(R Z2051 u36 36)⟩,Z3322⟩,⟨⟨(R u26 (R u12 Z454 12) 26),(R Z5508 u91 91),(R u26 (R u12 Z454 12) 26),(R u26 (R u12 Z454 12) 26)⟩,⟨(R u57 Z1248 57),Z6759,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2344 u110 110) u125 125),Z7377,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3645⟩,⟨⟨Z692,Z5777,Z692,Z692⟩,⟨(R Z1602 u91 91),(R Z6899 u116 116),(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨(R Z2635 u179 179),Z7631,(R Z2635 u179 179),(R Z2635 u179 179)⟩,(R Z4319 u91 91)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4667,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z942 u20 20),Z6182,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u117 Z1905 117),Z7069,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u71 Z327 71),Z5269,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1141 7),(R (R Z6562 u28 28) u116 116),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u100 Z2074 100),(R Z7254 u28 28),(R u100 Z2074 100),(R u100 Z2074 100)⟩,Z3378⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z5584,(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨Z1461,Z6790,Z1461,Z1461⟩,⟨Z2431,(R Z7448 u28 28),Z2431,Z2431⟩,Z3754⟩,⟨⟨(R u7 Z723 7),Z5836,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1649,(R Z6930 u116 116),Z1649,Z1649⟩,⟨Z2671,(R Z7690 u28 28),Z2671,Z2671⟩,(R Z4360 u91 91)⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z4727,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R (R u84 Z1019 84) u116 116),Z6306,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1963,Z7113,Z1963,Z1963⟩,(R u57 (R u43 Z3032 43) 57)⟩,⟨⟨(R u7 Z343 7),(R Z5429 u91 91),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1182,(R Z6710 u116 116),Z1182,Z1182⟩,⟨Z2145,(R Z7292 u116 116),Z2145,Z2145⟩,Z3472⟩,⟨⟨Z620,Z5633,Z620,Z620⟩,⟨(R Z1498 u125 125),Z6826,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R (R (R Z2479 u44 44) u64 64) u176 176),Z7516,(R (R (R Z2479 u44 44) u64 64) u176 176),(R (R (R Z2479 u44 44) u64 64) u176 176)⟩,Z4055⟩,⟨⟨(R u12 Z770 12),Z5872,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R u65 Z1701 65),(R Z6972 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2831,(R Z7751 u28 28),Z2831,Z2831⟩,Z4416⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4532,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z811,Z6034,Z811,Z811⟩,⟨Z1765,Z7021,Z1765,Z1765⟩,⟨Z2876,Z7834,Z2876,Z2876⟩⟩,⟨⟨Z286,Z5016,Z286,Z286⟩,⟨Z1076,(R Z6410 u28 28),Z1076,Z1076⟩,⟨(R u71 Z2016 71),Z7182,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R (R Z3234 u61 61) u64 64) u191 191)⟩,⟨⟨(R u65 Z422 65),(R Z5488 u91 91),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1223,(R Z6746 u116 116),Z1223,Z1223⟩,⟨Z2295,Z7340,Z2295,Z2295⟩,Z3551⟩,⟨⟨Z663,Z5762,Z663,Z663⟩,⟨Z1577,Z6886,Z1577,Z1577⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R Z7595 u28 28) u116 116),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,(R Z4196 u91 91)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4628,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u26 Z873 26),Z6126,(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R u108 (R u100 Z1862 100) 108),Z7050,(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u7 Z310 7),(R Z5214 u91 91),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1116,Z6502,Z1116,Z1116⟩,⟨(R Z2056 u36 36),Z7224,(R Z2056 u36 36),(R Z2056 u36 36)⟩,Z3327⟩,⟨⟨Z484,Z5545,Z484,Z484⟩,⟨(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),Z6766,(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u43 Z2402 43),Z7389,(R u43 Z2402 43),(R u43 Z2402 43)⟩,Z3663⟩,⟨⟨(R Z702 u110 110),Z5786,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1606,Z6911,Z1606,Z1606⟩,⟨Z2656,(R Z7645 u28 28),Z2656,Z2656⟩,(R Z4332 u91 91)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4672,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z969 u91 91),Z6202,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1924,Z7073,Z1924,Z1924⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u71 Z331 71),Z5286,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1148 7),Z6602,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2083,Z7262,Z2083,Z2083⟩,Z3385⟩,⟨⟨(R u12 Z547 12),Z5609,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z6803,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨Z2443,Z7468,Z2443,Z2443⟩,Z3799⟩,⟨⟨(R u71 Z739 71),Z5846,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1657 u128 128),Z6937,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R (R Z2692 u20 20) u36 36),Z7712,(R (R Z2692 u20 20) u36 36),(R (R Z2692 u20 20) u36 36)⟩,(R Z4366 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4732,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1023,Z6322,Z1023,Z1023⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z7128 u28 28),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u71 Z363 71),(R Z5440 u91 91),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1202,Z6716,Z1202,Z1202⟩,⟨(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170),(R Z7297 u28 28),(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170)⟩,Z3491⟩,⟨⟨Z626,Z5640,Z626,Z626⟩,⟨(R u126 Z1536 126),(R Z6841 u28 28),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2489,(R (R Z7529 u28 28) u116 116),Z2489,Z2489⟩,Z4067⟩,⟨⟨(R u12 Z776 12),Z5966,(R u12 Z776 12),(R u12 Z776 12)⟩,⟨Z1712,Z6979,Z1712,Z1712⟩,⟨Z2850,(R Z7756 u28 28),Z2850,Z2850⟩,Z4427⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4443,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z794,Z5986,Z794,Z794⟩,⟨(R Z1734 u36 36),(R Z6992 u28 28),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u117 Z2855 117),Z7776,(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4963 u91 91),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1047 u53 53),Z6350,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R u7 Z1986 7),(R Z7136 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R u71 Z368 71),(R Z5467 u91 91),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1208 u20 20),Z6728,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u43 Z2207 43),Z7309,(R u43 Z2207 43),(R u43 Z2207 43)⟩,Z3506⟩,⟨⟨Z635,Z5715,Z635,Z635⟩,⟨Z1553,Z6856,Z1553,Z1553⟩,⟨(R u57 Z2516 57),(R Z7555 u116 116),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z4091⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4559,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z823 1),Z6058,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1797 100),Z7037,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2897,(R Z7846 u116 116),Z2897,Z2897⟩⟩,⟨⟨Z291,Z5034,Z291,Z291⟩,⟨(R (R Z1097 u30 30) u150 150),Z6430,(R (R Z1097 u30 30) u150 150),(R (R Z1097 u30 30) u150 150)⟩,⟨(R u71 Z2023 71),Z7193,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u65 Z431 65),(R Z5496 u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1228,Z6752,Z1228,Z1228⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z7350,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3613⟩,⟨⟨Z679,Z5768,Z679,Z679⟩,⟨Z1583,(R Z6891 u28 28),Z1583,Z1583⟩,⟨(R (R Z2612 u116 116) u118 118),Z7615,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,Z4232⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4646,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z902 84),Z6146,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1893,Z7056,Z1893,Z1893⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,⟨⟨(R u71 Z319 71),Z5236,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1127 u118 118),(R Z6526 u116 116),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u100 Z2062 100),Z7235,(R u100 Z2062 100),(R u100 Z2062 100)⟩,Z3355⟩,⟨⟨(R Z491 u90 90),Z5565,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R Z1363 u28 28) u155 155),Z6776,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R u43 Z2408 43),(R Z7413 u28 28),(R u43 Z2408 43),(R u43 Z2408 43)⟩,Z3689⟩,⟨⟨(R u7 Z710 7),Z5821,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1633,Z6921,Z1633,Z1633⟩,⟨(R Z2661 u116 116),Z7661,(R Z2661 u116 116),(R Z2661 u116 116)⟩,(R Z4343 u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4702,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1002 84),Z6230,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),(R Z7085 u28 28),(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,(R u57 Z3019 57)⟩,⟨⟨(R u7 Z336 7),Z5305,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1165 71),Z6650,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 (R u43 Z2099 43) 57),Z7277,(R u57 (R u43 Z2099 43) 57),(R u57 (R u43 Z2099 43) 57)⟩,Z3443⟩,⟨⟨(R (R (R (R u12 Z570 12) u28 28) u44 44) u140 140),Z5615,(R (R (R (R u12 Z570 12) u28 28) u44 44) u140 140),(R (R (R (R u12 Z570 12) u28 28) u44 44) u140 140)⟩,⟨Z1484,Z6812,Z1484,Z1484⟩,⟨(R Z2452 u107 107),(R Z7491 u28 28),(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3824⟩,⟨⟨(R u71 Z748 71),Z5855,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1672 1),Z6953,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R Z7734 u28 28),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩,Z4383⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4452,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z804,Z6002,Z804,Z804⟩,⟨(R u100 Z1741 100),(R Z6996 u28 28),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u117 Z2862 117),Z7818,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨Z263,Z4981,Z263,Z263⟩,⟨Z1054,Z6370,Z1054,Z1054⟩,⟨(R u7 Z1995 7),Z7152,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R Z3119 u116 116) u128 128)⟩,⟨⟨Z387,(R Z5472 u91 91),Z387,Z387⟩,⟨(R u84 Z1213 84),Z6733,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R (R (R u43 Z2214 43) u44 44) u171 171),Z7326,(R (R (R u43 Z2214 43) u44 44) u171 171),(R (R (R u43 Z2214 43) u44 44) u171 171)⟩,Z3522⟩,⟨⟨Z647,Z5740,Z647,Z647⟩,⟨Z1557,Z6869,Z1557,Z1557⟩,⟨(R u121 Z2542 121),Z7582,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z4100⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4581,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z847 65),Z6082,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1848 100),Z7041,(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R (R (R Z2904 u54 54) u64 64) u184 184)⟩,⟨⟨Z295,Z5045,Z295,Z295⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z6450,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z2038,(R Z7200 u116 116),Z2038,Z2038⟩,Z3318⟩,⟨⟨(R u26 Z446 26),(R Z5502 u91 91),(R u26 Z446 26),(R u26 Z446 26)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z6756,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2336,Z7364,Z2336,Z2336⟩,Z3641⟩,⟨⟨Z686,Z5773,Z686,Z686⟩,⟨Z1595,Z6895,Z1595,Z1595⟩,⟨Z2623,Z7622,Z2623,Z2623⟩,(R Z4315 u91 91)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4663,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z917,Z6170,Z917,Z917⟩,⟨Z1899,Z7061,Z1899,Z1899⟩,(R u121 Z2953 121)⟩,⟨⟨(R u71 Z324 71),Z5261,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1135 7),(R Z6546 u28 28),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2071,(R Z7249 u28 28),Z2071,Z2071⟩,Z3373⟩,⟨⟨(R u43 (R u12 Z500 12) 43),Z5575,(R u43 (R u12 Z500 12) 43),(R u43 (R u12 Z500 12) 43)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),(R Z6783 u28 28),(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,⟨Z2425,Z7438,Z2425,Z2425⟩,Z3694⟩,⟨⟨(R u7 Z719 7),Z5827,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1640,Z6926,Z1640,Z1640⟩,⟨Z2665,(R Z7676 u116 116),Z2665,Z2665⟩,(R Z4351 u91 91)⟩⟩,⟨⟨⟨Z141,Z4708,Z141,Z141⟩,⟨(R u84 Z1010 84),(R Z6286 u116 116),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1951,Z7101,Z1951,Z1951⟩,(R u57 Z3029 57)⟩,⟨⟨(R u7 Z340 7),(R Z5421 u91 91),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1172 71),(R Z6682 u116 116),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2126 121),Z7282,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3449⟩,⟨⟨Z609,Z5630,Z609,Z609⟩,⟨(R Z1495 u125 125),Z6820,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176),Z7506,(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176),(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176)⟩,Z3868⟩,⟨⟨Z758,Z5862,Z758,Z758⟩,⟨(R u65 Z1692 65),Z6965,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7742 u28 28),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,Z4411⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4464,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z808,(R Z6022 u116 116),Z808,Z808⟩,⟨(R u100 Z1754 100),Z7010,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u117 Z2866 117),Z7826,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨Z269,Z5010,Z269,Z269⟩,⟨(R u117 Z1064 117),(R Z6394 u116 116),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u71 Z2010 71),Z7162,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3231⟩,⟨⟨(R u65 Z415 65),(R Z5485 u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u84 Z1220 84),Z6741,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u108 (R u100 Z2282 100) 108),Z7336,(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,Z3547⟩,⟨⟨Z653,Z5750,Z653,Z653⟩,⟨Z1563,(R Z6876 u116 116),Z1563,Z1563⟩,⟨Z2560,(R Z7591 u28 28),Z2560,Z2560⟩,Z4116⟩⟩,⟨⟨⟨Z35,Z4586,Z35,Z35⟩,⟨(R u65 Z854 65),Z6114,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u108 (R u100 Z1855 100) 108),Z7046,(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,(R (R Z2928 u118 118) u128 128)⟩,⟨⟨(R u7 Z304 7),(R Z5209 u91 91),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1108,(R Z6486 u116 116),Z1108,Z1108⟩,⟨(R Z2052 u36 36),(R Z7217 u28 28),(R Z2052 u36 36),(R Z2052 u36 36)⟩,Z3323⟩,⟨⟨(R u26 (R u12 Z456 12) 26),Z5511,(R u26 (R u12 Z456 12) 26),(R u26 (R u12 Z456 12) 26)⟩,⟨(R u121 Z1279 121),Z6761,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2345 u110 110) u125 125),Z7383,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3649⟩,⟨⟨Z695,Z5780,Z695,Z695⟩,⟨Z1603,Z6900,Z1603,Z1603⟩,⟨Z2651,(R Z7633 u28 28),Z2651,Z2651⟩,(R Z4328 u91 91)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4668,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z943,Z6186,Z943,Z943⟩,⟨(R u117 Z1911 117),Z7070,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z328 71),Z5270,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1143 7),(R Z6566 u28 28),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u100 Z2075 100),(R (R Z7255 u28 28) u116 116),(R u100 Z2075 100),(R u100 Z2075 100)⟩,Z3380⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z5586,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1464,(R Z6791 u116 116),Z1464,Z1464⟩,⟨Z2435,(R Z7450 u28 28),Z2435,Z2435⟩,Z3756⟩,⟨⟨(R u7 Z725 7),Z5837,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1654 u128 128),Z6931,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2677,(R Z7691 u28 28),Z2677,Z2677⟩,(R Z4362 u91 91)⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z4729,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z6310 u28 28),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z7118 u28 28),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u7 Z344 7),(R Z5433 u91 91),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1184,Z6713,Z1184,Z1184⟩,⟨(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170),Z7293,(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170)⟩,Z3475⟩,⟨⟨Z621,Z5635,Z621,Z621⟩,⟨(R Z1499 u125 125),Z6832,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R (R (R Z2480 u44 44) u46 46) u64 64) u176 176),(R Z7522 u28 28),(R (R (R (R Z2480 u44 44) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u44 44) u46 46) u64 64) u176 176)⟩,Z4056⟩,⟨⟨(R u12 Z771 12),Z5954,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R u65 Z1703 65),Z6973,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2832,(R (R Z7752 u28 28) u116 116),Z2832,Z2832⟩,Z4419⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4535,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z814 1),Z6038,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u43 Z1776 43),Z7022,(R u43 Z1776 43),(R u43 Z1776 43)⟩,⟨Z2878,(R Z7835 u116 116),Z2878,Z2878⟩⟩,⟨⟨Z287,Z5018,Z287,Z287⟩,⟨Z1077,Z6414,Z1077,Z1077⟩,⟨(R u71 Z2018 71),Z7185,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3254⟩,⟨⟨(R u65 Z424 65),(R Z5491 u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1224,Z6748,Z1224,Z1224⟩,⟨Z2310,(R Z7341 u116 116),Z2310,Z2310⟩,Z3608⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5763,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1578,Z6887,Z1578,Z1578⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z7596 u28 28),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,Z4203⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4631,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u26 Z882 26),(R Z6130 u28 28),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R (R u100 Z1867 100) u116 116),(R Z7051 u116 116),(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,(R u57 Z2940 57)⟩,⟨⟨(R u7 Z315 7),(R Z5215 u91 91),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1119,Z6506,Z1119,Z1119⟩,⟨(R u100 Z2057 100),(R Z7225 u116 116),(R u100 Z2057 100),(R u100 Z2057 100)⟩,Z3328⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z5549,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),Z6767,(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2403,(R Z7390 u116 116),Z2403,Z2403⟩,Z3665⟩,⟨⟨(R Z703 u110 110),Z5788,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1614,Z6917,Z1614,Z1614⟩,⟨Z2657,(R Z7646 u28 28),Z2657,Z2657⟩,(R Z4338 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4675,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z997 84),Z6206,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1925,Z7075,Z1925,Z1925⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u71 Z332 71),Z5287,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1149 7),(R Z6622 u116 116),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 (R u43 Z2086 43) 57),Z7266,(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,Z3386⟩,⟨⟨(R u12 Z548 12),Z5610,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z6806,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R Z2448 u107 107),Z7474,(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3800⟩,⟨⟨(R u71 Z740 71),Z5850,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1658 u128 128),Z6939,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u117 Z2757 117),Z7718,(R u117 Z2757 117),(R u117 Z2757 117)⟩,(R Z4367 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4935,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1025,Z6326,Z1025,Z1025⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z7130 u28 28),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,(R u121 Z3055 121)⟩,⟨⟨(R u71 Z364 71),(R Z5441 u91 91),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1203 u20 20),Z6718,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u108 Z2177 108),Z7298,(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3498⟩,⟨⟨Z628,Z5641,Z628,Z628⟩,⟨(R u126 Z1541 126),(R Z6842 u28 28),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u108 Z2498 108),Z7533,(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z4071⟩,⟨⟨(R u12 Z777 12),Z5970,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1718,(R Z6980 u116 116),Z1718,Z1718⟩,⟨(R Z2851 u53 53),(R (R Z7757 u28 28) u116 116),(R Z2851 u53 53),(R Z2851 u53 53)⟩,Z4430⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4447,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z798,(R Z5990 u28 28),Z798,Z798⟩,⟨(R Z1735 u36 36),(R Z6993 u28 28),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2856,Z7782,Z2856,Z2856⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4964 u91 91),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1049 u53 53),Z6354,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u7 Z1987 7),Z7139,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64) u188 188)⟩,⟨⟨(R u71 Z369 71),(R Z5468 u91 91),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u84 Z1209 84),(R Z6729 u116 116),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R (R u43 Z2210 43) u44 44) u171 171),(R Z7310 u28 28),(R (R (R u43 Z2210 43) u44 44) u171 171),(R (R (R u43 Z2210 43) u44 44) u171 171)⟩,Z3517⟩,⟨⟨Z641,Z5730,Z641,Z641⟩,⟨Z1554,Z6857,Z1554,Z1554⟩,⟨(R u121 Z2535 121),(R Z7568 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z4092⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4562,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z840 65),(R Z6062 u28 28),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1817 u107 107),Z7038,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R (R Z2899 u54 54) u64 64) u184 184),(R Z7852 u116 116),(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R (R Z2899 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z292,Z5035,Z292,Z292⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z6438,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z2030,Z7195,Z2030,Z2030⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨Z436,(R Z5497 u91 91),Z436,Z436⟩,⟨Z1232,Z6753,Z1232,Z1232⟩,⟨(R (R Z2321 u61 61) u173 173),(R Z7356 u28 28),(R (R Z2321 u61 61) u173 173),(R (R Z2321 u61 61) u173 173)⟩,Z3632⟩,⟨⟨Z680,Z5769,Z680,Z680⟩,⟨Z1588,Z6892,Z1588,Z1588⟩,⟨Z2613,Z7618,Z2613,Z2613⟩,Z4247⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4648,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z903 84),Z6150,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1894 u53 53),Z7057,(R Z1894 u53 53),(R Z1894 u53 53)⟩,(R u121 Z2949 121)⟩,⟨⟨(R u71 Z320 71),Z5237,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1128 u118 118),Z6530,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u100 Z2067 100),(R Z7238 u28 28),(R u100 Z2067 100),(R u100 Z2067 100)⟩,Z3357⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z5570,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R (R Z1364 u28 28) u155 155),(R Z6777 u116 116),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨Z2411,Z7417,Z2411,Z2411⟩,Z3690⟩,⟨⟨(R u7 Z713 7),Z5822,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1635,(R Z6922 u28 28),Z1635,Z1635⟩,⟨(R Z2662 u116 116),Z7667,(R Z2662 u116 116),(R Z2662 u116 116)⟩,(R Z4344 u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4703,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1004 84),Z6246,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z7089,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u7 Z337 7),Z5310,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1167 71),Z6654,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2115 121),Z7278,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3445⟩,⟨⟨(R (R (R (R u12 Z571 12) u28 28) u44 44) u140 140),Z5616,(R (R (R (R u12 Z571 12) u28 28) u44 44) u140 140),(R (R (R (R u12 Z571 12) u28 28) u44 44) u140 140)⟩,⟨Z1485,Z6813,Z1485,Z1485⟩,⟨(R Z2453 u107 107),Z7495,(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3825⟩,⟨⟨(R u71 Z749 71),Z5856,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1674 1),Z6959,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R Z7735 u28 28),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩,Z4392⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4459,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z805 u76 76),Z6006,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u100 Z1749 100),(R (R Z6999 u28 28) u116 116),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u117 Z2863 117),(R Z7821 u116 116),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨Z266,Z4983,Z266,Z266⟩,⟨(R u117 Z1056 117),Z6374,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u7 Z1996 7),Z7158,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u126 Z3206 126)⟩,⟨⟨(R u1 Z392 1),(R Z5481 u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u84 Z1215 84),Z6737,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R (R u43 Z2215 43) u171 171),Z7332,(R (R u43 Z2215 43) u171 171),(R (R u43 Z2215 43) u171 171)⟩,Z3524⟩,⟨⟨Z649,Z5741,Z649,Z649⟩,⟨Z1559,Z6871,Z1559,Z1559⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7588 u28 28),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z4103⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4582,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z849 65),(R Z6094 u116 116),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u108 (R u100 Z1849 100) 108),Z7042,(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,Z2914⟩,⟨⟨Z296,Z5049,Z296,Z296⟩,⟨Z1103,(R Z6454 u28 28),Z1103,Z1103⟩,⟨Z2044,Z7201,Z2044,Z2044⟩,Z3319⟩,⟨⟨(R u26 (R u12 Z452 12) 26),(R Z5506 u91 91),(R u26 (R u12 Z452 12) 26),(R u26 (R u12 Z452 12) 26)⟩,⟨(R u57 (R u26 Z1244 26) 57),Z6757,(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨Z2339,Z7367,Z2339,Z2339⟩,Z3642⟩,⟨⟨Z689,Z5774,Z689,Z689⟩,⟨(R Z1600 u91 91),Z6896,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2626,Z7624,Z2626,Z2626⟩,(R Z4316 u91 91)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4665,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z938 u20 20),Z6174,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u117 Z1900 117),Z7062,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z325 71),Z5266,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1137 7),(R Z6550 u28 28),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2072,(R Z7251 u28 28),Z2072,Z2072⟩,Z3375⟩,⟨⟨(R u43 (R u12 Z503 12) 43),Z5578,(R u43 (R u12 Z503 12) 43),(R u43 (R u12 Z503 12) 43)⟩,⟨Z1447,Z6786,Z1447,Z1447⟩,⟨Z2429,(R Z7444 u28 28),Z2429,Z2429⟩,Z3696⟩,⟨⟨(R u7 Z720 7),Z5831,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1644,Z6927,Z1644,Z1644⟩,⟨Z2667,Z7677,Z2667,Z2667⟩,(R Z4352 u91 91)⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4723,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨(R u84 Z1013 84),Z6294,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1954,Z7104,Z1954,Z1954⟩,(R u57 (R u43 Z3030 43) 57)⟩,⟨⟨(R u7 Z341 7),(R Z5423 u91 91),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1174 71),Z6686,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2128 121),(R Z7285 u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3469⟩,⟨⟨Z615,Z5631,Z615,Z615⟩,⟨(R Z1496 u125 125),Z6822,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176),(R Z7512 u28 28),(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176),(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176)⟩,Z3955⟩,⟨⟨(R u12 Z765 12),Z5867,(R u12 Z765 12),(R u12 Z765 12)⟩,⟨(R u65 Z1698 65),(R Z6969 u116 116),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2825,(R Z7743 u28 28),Z2825,Z2825⟩,Z4414⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4466,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z809 u76 76),Z6026,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1755,Z7016,Z1755,Z1755⟩,⟨Z2868,(R Z7830 u116 116),Z2868,Z2868⟩⟩,⟨⟨Z270,Z5013,Z270,Z270⟩,⟨(R u117 Z1067 117),Z6398,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u71 Z2012 71),Z7173,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R (R (R Z3232 u61 61) u64 64) u191 191)⟩,⟨⟨(R u65 Z418 65),(R Z5486 u91 91),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u84 Z1221 84),Z6742,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u108 (R u100 Z2285 100) 108),Z7337,(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,Z3548⟩,⟨⟨Z654,Z5752,Z654,Z654⟩,⟨Z1566,Z6884,Z1566,Z1566⟩,⟨Z2576,(R Z7592 u28 28),Z2576,Z2576⟩,Z4119⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4623,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z856 65),Z6118,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 Z1857 100),Z7047,(R u100 Z1857 100),(R u100 Z1857 100)⟩,(R (R Z2929 u116 116) u128 128)⟩,⟨⟨(R u7 Z306 7),(R Z5211 u91 91),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1113,(R Z6494 u28 28),Z1113,Z1113⟩,⟨(R Z2053 u36 36),Z7220,(R Z2053 u36 36),(R Z2053 u36 36)⟩,Z3325⟩,⟨⟨(R u26 Z459 26),Z5519,(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R u121 Z1280 121),Z6763,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2346 u110 110) u125 125),Z7385,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3651⟩,⟨⟨(R Z700 u110 110),Z5781,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R Z1604 u91 91),Z6901,(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨Z2652,Z7634,Z2652,Z2652⟩,(R Z4330 u91 91)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4670,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z944 84),Z6190,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u117 Z1914 117),Z7071,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 Z329 71),Z5274,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1145 7),Z6578,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2076,(R Z7256 u28 28),Z2076,Z2076⟩,Z3382⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),Z5598,(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z6799,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨Z2437,Z7455,Z2437,Z2437⟩,Z3793⟩,⟨⟨(R u71 Z733 71),Z5841,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1655 u128 128),Z6934,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R (R Z2689 u20 20) u36 36),(R (R Z7695 u28 28) u116 116),(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩,(R Z4363 u91 91)⟩⟩,⟨⟨⟨Z194,Z4730,Z194,Z194⟩,⟨(R (R u84 Z1021 84) u116 116),Z6314,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R Z1972 u110 110),Z7119,(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R u57 (R u43 Z3034 43) 57)⟩,⟨⟨(R u71 Z361 71),(R Z5435 u91 91),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1196,Z6714,Z1196,Z1196⟩,⟨(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170),Z7295,(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170)⟩,Z3488⟩,⟨⟨Z623,Z5636,Z623,Z623⟩,⟨(R u126 Z1530 126),Z6833,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u108 Z2485 108),(R Z7524 u28 28),(R u108 Z2485 108),(R u108 Z2485 108)⟩,(R Z4063 u91 91)⟩,⟨⟨Z774,Z5958,Z774,Z774⟩,⟨(R u65 Z1704 65),Z6975,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2833,(R Z7753 u28 28),Z2833,Z2833⟩,Z4420⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4544,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z817 1),Z6046,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1777,Z7024,Z1777,Z1777⟩,⟨Z2884,Z7836,Z2884,Z2884⟩⟩,⟨⟨Z288,Z5019,Z288,Z288⟩,⟨Z1079,Z6418,Z1079,Z1079⟩,⟨(R u71 Z2019 71),Z7189,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3256⟩,⟨⟨(R u65 Z427 65),(R Z5492 u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1225 84),Z6749,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z7342,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3609⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z5765,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1579,Z6888,Z1579,Z1579⟩,⟨(R (R Z2607 u116 116) u118 118),Z7599,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,Z4211⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4642,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z887 u20 20),Z6134,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1871,Z7053,Z1871,Z1871⟩,(R u57 Z2945 57)⟩,⟨⟨(R u7 Z316 7),(R Z5220 u91 91),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1124 u118 118),Z6510,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2058,Z7226,Z2058,Z2058⟩,Z3351⟩,⟨⟨(R Z488 u76 76),Z5550,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),Z6770,(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154)⟩,⟨Z2404,Z7391,Z2404,Z2404⟩,Z3666⟩,⟨⟨(R Z704 u110 110),Z5817,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z6918,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2658,(R (R Z7650 u28 28) u116 116),Z2658,Z2658⟩,(R Z4339 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4687,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z998 84),Z6210,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1928,Z7076,Z1928,Z1928⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u71 Z333 71),Z5290,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1158 71),Z6634,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2089 57),Z7272,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3388⟩,⟨⟨(R u12 Z551 12),Z5611,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1475,(R Z6808 u28 28),Z1475,Z1475⟩,⟨(R Z2449 u107 107),Z7476,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3818⟩,⟨⟨(R u71 Z742 71),Z5851,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1659,Z6940,Z1659,Z1659⟩,⟨(R u117 Z2758 117),Z7720,(R u117 Z2758 117),(R u117 Z2758 117)⟩,(R Z4368 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4953 u91 91),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1028,Z6330,Z1028,Z1028⟩,⟨Z1977,(R Z7131 u28 28),Z1977,Z1977⟩,(R (R Z3069 u91 91) u107 107)⟩,⟨⟨(R u71 Z365 71),(R Z5462 u91 91),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1205 u20 20),Z6722,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2187 u110 110),Z7300,(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3500⟩,⟨⟨Z629,Z5645,Z629,Z629⟩,⟨(R u126 Z1542 126),Z6849,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2504 u110 110) u128 128),Z7546,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z4072⟩,⟨⟨Z782,Z5974,Z782,Z782⟩,⟨Z1729,(R Z6982 u28 28),Z1729,Z1729⟩,⟨(R u117 Z2852 117),(R (R Z7766 u28 28) u116 116),(R u117 Z2852 117),(R u117 Z2852 117)⟩,Z4431⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4450,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z799,Z5994,Z799,Z799⟩,⟨(R Z1736 u36 36),(R Z6994 u28 28),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2859,Z7784,Z2859,Z2859⟩⟩,⟨⟨Z247,Z4971,Z247,Z247⟩,⟨Z1051,Z6358,Z1051,Z1051⟩,⟨(R u7 Z1990 7),Z7146,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64) u188 188)⟩,⟨⟨(R u71 Z370 71),(R Z5470 u91 91),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1210,Z6731,Z1210,Z1210⟩,⟨(R (R (R u43 Z2212 43) u44 44) u171 171),Z7314,(R (R (R u43 Z2212 43) u44 44) u171 171),(R (R (R u43 Z2212 43) u44 44) u171 171)⟩,Z3519⟩,⟨⟨Z644,Z5736,Z644,Z644⟩,⟨Z1555,Z6863,Z1555,Z1555⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7572,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z4095⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4570,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z843 65),Z6066,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1845 100),Z7039,(R u100 Z1845 100),(R u100 Z1845 100)⟩,(R (R (R Z2900 u54 54) u64 64) u184 184)⟩,⟨⟨Z293,Z5037,Z293,Z293⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z6442 u116 116),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z2032,Z7196,Z2032,Z2032⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z440,(R Z5500 u91 91),Z440,Z440⟩,⟨Z1235,(R Z6754 u28 28),Z1235,Z1235⟩,⟨Z2332,(R Z7359 u28 28),Z2332,Z2332⟩,Z3633⟩,⟨⟨Z683,Z5771,Z683,Z683⟩,⟨Z1589,Z6893,Z1589,Z1589⟩,⟨Z2619,Z7620,Z2619,Z2619⟩,Z4248⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4654,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z906 84),(R Z6162 u116 116),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1895 u53 53),(R Z7058 u28 28),(R Z1895 u53 53),(R Z1895 u53 53)⟩,(R u121 Z2951 121)⟩,⟨⟨(R u71 Z321 71),Z5245,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1129,(R Z6538 u28 28),Z1129,Z1129⟩,⟨(R u100 Z2068 100),Z7242,(R u100 Z2068 100),(R u100 Z2068 100)⟩,Z3359⟩,⟨⟨(R u12 Z496 12),Z5572,(R u12 Z496 12),(R u12 Z496 12)⟩,⟨(R (R Z1365 u28 28) u155 155),Z6780,(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨(R u43 Z2412 43),Z7428,(R u43 Z2412 43),(R u43 Z2412 43)⟩,Z3691⟩,⟨⟨(R u7 Z714 7),Z5823,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1637,Z6923,Z1637,Z1637⟩,⟨(R Z2663 u116 116),Z7673,(R Z2663 u116 116),(R Z2663 u116 116)⟩,(R Z4348 u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4704,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1007 84),(R Z6254 u28 28),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z7090,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,(R u57 (R u43 Z3021 43) 57)⟩,⟨⟨(R u7 Z338 7),Z5312,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1169 71),Z6662,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2117 121),Z7280,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3446⟩,⟨⟨(R (R (R (R u12 Z572 12) u28 28) u44 44) u140 140),Z5625,(R (R (R (R u12 Z572 12) u28 28) u44 44) u140 140),(R (R (R (R u12 Z572 12) u28 28) u44 44) u140 140)⟩,⟨Z1487,Z6815,Z1487,Z1487⟩,⟨Z2454,(R Z7502 u28 28),Z2454,Z2454⟩,Z3854⟩,⟨⟨(R u71 Z751 71),Z5860,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u1 Z1678 1),(R Z6961 u28 28),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z7738 u28 28),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,Z4403⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4462,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z806 u76 76),Z6010,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u100 Z1750 100),Z7001,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u117 Z2864 117),Z7822,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨Z267,Z4986,Z267,Z267⟩,⟨(R u117 Z1058 117),Z6378,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u7 Z1997 7),Z7160,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R u126 (R (R (R Z3210 u110 110) u118 118) u125 125) 126) u128 128)⟩,⟨⟨(R u1 Z398 1),(R Z5482 u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1217,(R Z6738 u28 28),Z1217,Z1217⟩,⟨(R u108 (R u100 Z2279 100) 108),(R Z7333 u28 28),(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,Z3545⟩,⟨⟨Z651,Z5744,Z651,Z651⟩,⟨Z1560,(R Z6872 u116 116),Z1560,Z1560⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7589 u28 28),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z4114⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4583,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z851 65),Z6102,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1851 100),(R Z7043 u28 28),(R u100 Z1851 100),(R u100 Z1851 100)⟩,(R (R (R Z2925 u116 116) u118 118) u128 128)⟩,⟨⟨Z297,Z5054,Z297,Z297⟩,⟨Z1105,Z6470,Z1105,Z1105⟩,⟨Z2045,(R Z7205 u28 28),Z2045,Z2045⟩,Z3321⟩,⟨⟨(R u12 Z453 12),(R Z5507 u91 91),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z6758,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R (R Z2342 u110 110) u125 125),Z7371,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3644⟩,⟨⟨Z690,Z5776,Z690,Z690⟩,⟨(R Z1601 u91 91),Z6898,(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨Z2632,(R Z7630 u116 116),Z2632,Z2632⟩,(R Z4318 u91 91)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4666,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z940 u20 20),Z6178,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u117 Z1903 117),Z7068,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u71 Z326 71),Z5267,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1139 7),(R Z6558 u28 28),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u100 Z2073 100),(R Z7252 u28 28),(R u100 Z2073 100),(R u100 Z2073 100)⟩,Z3376⟩,⟨⟨(R u43 Z512 43),Z5579,(R u43 Z512 43),(R u43 Z512 43)⟩,⟨Z1459,Z6787,Z1459,Z1459⟩,⟨Z2430,(R Z7447 u28 28),Z2430,Z2430⟩,Z3750⟩,⟨⟨(R u7 Z722 7),Z5835,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1646,Z6929,Z1646,Z1646⟩,⟨Z2668,(R Z7688 u28 28),Z2668,Z2668⟩,(R Z4359 u91 91)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4724,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R (R u84 Z1018 84) u116 116),Z6298,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1957,Z7112,Z1957,Z1957⟩,(R u57 Z3031 57)⟩,⟨⟨(R u7 Z342 7),(R Z5424 u91 91),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1175 71),(R Z6702 u116 116),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2136,(R Z7290 u116 116),Z2136,Z2136⟩,Z3470⟩,⟨⟨Z618,Z5632,Z618,Z618⟩,⟨(R Z1497 u125 125),Z6823,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),Z7513,(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩,Z3966⟩,⟨⟨Z768,Z5868,Z768,Z768⟩,⟨(R u65 Z1700 65),Z6970,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2830,(R Z7748 u28 28),Z2830,Z2830⟩,Z4415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4467,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z810 u76 76),Z6030,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1763,(R Z7020 u116 116),Z1763,Z1763⟩,⟨Z2869,Z7831,Z2869,Z2869⟩⟩,⟨⟨Z271,Z5014,Z271,Z271⟩,⟨Z1070,Z6406,Z1070,Z1070⟩,⟨(R u71 Z2013 71),Z7179,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R (R (R Z3233 u61 61) u64 64) u191 191)⟩,⟨⟨(R u65 Z421 65),(R Z5487 u91 91),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1222,Z6745,Z1222,Z1222⟩,⟨(R u108 (R (R Z2291 u76 76) u107 107) 108),Z7338,(R u108 (R (R Z2291 u76 76) u107 107) 108),(R u108 (R (R Z2291 u76 76) u107 107) 108)⟩,Z3550⟩,⟨⟨Z657,Z5761,Z657,Z657⟩,⟨Z1574,Z6885,Z1574,Z1574⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z7594 u28 28),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,Z4120⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4624,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z864,Z6122,Z864,Z864⟩,⟨(R u108 (R u100 Z1859 100) 108),Z7048,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,(R (R (R Z2930 u116 116) u118 118) u128 128)⟩,⟨⟨(R u7 Z309 7),(R Z5212 u91 91),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1114,Z6498,Z1114,Z1114⟩,⟨(R Z2055 u36 36),Z7221,(R Z2055 u36 36),(R Z2055 u36 36)⟩,Z3326⟩,⟨⟨Z473,Z5540,Z473,Z473⟩,⟨(R (R Z1282 u90 90) u91 91),Z6764,(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2401,(R Z7386 u116 116),Z2401,Z2401⟩,Z3661⟩,⟨⟨(R Z701 u110 110),Z5782,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R Z1605 u91 91),(R Z6907 u28 28),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2655,Z7637,Z2655,Z2655⟩,(R Z4331 u91 91)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4671,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z947 84),(R Z6194 u28 28),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1919,(R Z7072 u28 28),Z1919,Z1919⟩,(R u121 Z2963 121)⟩,⟨⟨(R u71 Z330 71),Z5275,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1146 7),(R Z6594 u116 116),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2080,Z7259,Z2080,Z2080⟩,Z3384⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),Z5606,(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z6800,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨Z2441,Z7462,Z2441,Z2441⟩,Z3795⟩,⟨⟨(R u71 Z736 71),Z5842,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1656 u128 128),(R Z6936 u28 28),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R (R Z2691 u20 20) u36 36),Z7699,(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩,(R Z4364 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4731,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R u84 Z1022 84) u116 116),Z6318,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R (R Z1974 u110 110) u118 118),Z7122,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,(R u121 Z3045 121)⟩,⟨⟨(R u71 Z362 71),(R Z5436 u91 91),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1197,Z6715,Z1197,Z1197⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z7296,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3489⟩,⟨⟨Z625,Z5638,Z625,Z625⟩,⟨(R u126 Z1535 126),(R Z6839 u28 28),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u108 Z2487 108),(R Z7525 u28 28),(R u108 Z2487 108),(R u108 Z2487 108)⟩,(R Z4064 u91 91)⟩,⟨⟨(R u12 Z775 12),Z5962,(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1706,Z6976,Z1706,Z1706⟩,⟨(R Z2848 u53 53),(R Z7754 u28 28),(R Z2848 u53 53),(R Z2848 u53 53)⟩,Z4425⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4547,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u1 Z819 1),Z6050,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u43 Z1782 43),(R Z7025 u116 116),(R u43 Z1782 43),(R u43 Z1782 43)⟩,⟨Z2885,(R Z7840 u116 116),Z2885,Z2885⟩⟩,⟨⟨Z289,Z5020,Z289,Z289⟩,⟨Z1082,Z6422,Z1082,Z1082⟩,⟨(R u71 Z2021 71),Z7191,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3257⟩,⟨⟨(R u65 Z428 65),(R Z5493 u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1226 84),Z6750,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z7347,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3610⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5766,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1581,Z6889,Z1581,Z1581⟩,⟨(R (R Z2608 u116 116) u118 118),Z7606,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,Z4223⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4643,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z891 84),Z6138,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1873,Z7054,Z1873,Z1873⟩,(R u57 Z2946 57)⟩,⟨⟨(R u7 Z317 7),Z5224,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1125 u118 118),Z6514,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2059,(R Z7228 u28 28),Z2059,Z2059⟩,Z3352⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z5560,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),Z6772,(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u43 Z2406 43),Z7396,(R u43 Z2406 43),(R u43 Z2406 43)⟩,Z3668⟩,⟨⟨Z705,Z5818,Z705,Z705⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z6919,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2659,Z7654,Z2659,Z2659⟩,(R Z4340 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4688,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z999 84),Z6214,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1931,Z7079,Z1931,Z1931⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z334,Z5296,Z334,Z334⟩,⟨(R u71 Z1161 71),Z6642,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 (R u43 Z2095 43) 57),Z7275,(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,Z3390⟩,⟨⟨(R u12 Z557 12),Z5612,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1476,Z6809,Z1476,Z1476⟩,⟨(R Z2450 u107 107),(R Z7477 u116 116),(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3821⟩,⟨⟨(R u71 Z745 71),Z5852,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1663 1),(R Z6949 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u117 Z2761 117),(R Z7721 u116 116),(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z4371⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4956 u91 91),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1044,(R Z6342 u116 116),Z1044,Z1044⟩,⟨(R u7 Z1981 7),(R Z7134 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3071⟩,⟨⟨(R u71 Z366 71),(R Z5465 u91 91),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1206,Z6724,Z1206,Z1206⟩,⟨(R u43 Z2202 43),Z7301,(R u43 Z2202 43),(R u43 Z2202 43)⟩,Z3501⟩,⟨⟨Z631,Z5650,Z631,Z631⟩,⟨(R u126 Z1546 126),Z6850,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2507,Z7552,Z2507,Z2507⟩,Z4083⟩,⟨⟨Z787,Z5978,Z787,Z787⟩,⟨Z1730,Z6983,Z1730,Z1730⟩,⟨(R u117 Z2853 117),(R (R Z7768 u28 28) u116 116),(R u117 Z2853 117),(R u117 Z2853 117)⟩,Z4432⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29786 ok29786)
