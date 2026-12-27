import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s17604 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 16643915848) (lf 90117) (lf 90117)) (node (lf 4228243499) (lf 972858889278324756) (lf 4228243499) (lf 4228243499)) (lf 7181492323) (lf 16643866635)) (node (node (lf 253959) (lf 1130507969470382092) (lf 253959) (lf 253959)) (node (lf 4362592315) (lf 118753161953328) (lf 4362592315) (lf 4362592315)) (lf 1859795) (lf 8043600157037493141532)) (node (node (lf 6715326495144419672198) (lf 138004682096678) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 981897982156300426) (lf 3178785) (lf 8486457135990288580660)) (node (node (lf 12819095707) (lf 882790193923571720) (lf 12819095707) (lf 12819095707)) (lf 6376022039) (lf 819749693805658123) (lf 123151745351738))) (node (node (node (lf 1597587) (lf 8486529214475047567450) (lf 1597587) (lf 1597587)) (node (lf 3691421747) (lf 82468070014998) (lf 3691421747) (lf 3691421747)) (lf 16577847527) (lf 810731503327019032)) (node (node (lf 1695919) (lf 137998775877654) (lf 1695919) (lf 1695919)) (lf 4362584096) (lf 2056429) (lf 810742495758942252)) (node (node (lf 10268893333) (lf 1130525565012131902) (lf 10268893333) (lf 10268893333)) (lf 647239) (lf 3309867) (lf 136351522357300)) (node (node (lf 1335331) (lf 4697931784) (lf 1335331) (lf 1335331)) (lf 123709622493337) (lf 918833285130780683) (lf 123152819290170))) (node (node (node (lf 1105927) (lf 16643915882) (lf 1105927) (lf 1105927)) (node (lf 1499191) (lf 84667093352474) (lf 1499191) (lf 1499191)) (lf 130307430383788) (lf 83570400378904)) (node (node (lf 3422740499) (lf 1130511268944838682) (lf 3422740499) (lf 3422740499)) (lf 117111747289283) (lf 3260675) (lf 1117004869317263404)) (node (node (lf 711654513434574986) (lf 76968364179464) (lf 711654513434574986) (lf 711654513434574986)) (lf 6510190665) (lf 3244363) (lf 918834384642572342)) (node (node (lf 10847144907794593103878) (lf 999906875724562440) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 1126021967331868874) (lf 16644137018) (lf 918839884616663104))) (node (node (node (lf 1400971) (lf 138001460477960) (lf 1400971) (lf 1400971)) (node (lf 16711606425) (lf 107756837699616) (lf 16711606425) (lf 16711606425)) (lf 131407076245678) (lf 8412634115505134338072)) (node (node (lf 83418980732527781374738436) (lf 16844718116) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 40136939708425) (lf 3326221) (lf 98960878813236)) (node (node (lf 10537353364) (lf 999880487445102600) (lf 10537353364) (lf 10537353364)) (lf 14698569875) (lf 774702701744422923) (lf 981884781841825846)) (node (node (lf 26941055131661) (lf 999876089398738956) (lf 26941055131661) (lf 26941055131661)) (lf 122610177917086) (lf 1008918475777507404) (lf 1117019164310814784)))) (node (node (node (node (lf 286731) (lf 1117018065604477004) (lf 286731) (lf 286731)) (node (lf 7449600047) (lf 7453250299084138692628) (lf 7449600047) (lf 7449600047)) (lf 6778798116) (lf 16644137072)) (node (node (lf 1187975) (lf 1130485979774369812) (lf 1187975) (lf 1187975)) (node (lf 34638576148527) (lf 7969903271426765963326) (lf 34638576148527) (lf 34638576148527)) (lf 2040053) (lf 85769021095964)) (node (node (lf 819742003734659206) (lf 1130514568553513002) (lf 819742003734659206) (lf 819742003734659206)) (lf 5167996997) (lf 3293473) (lf 1117012566435643444)) (node (node (lf 14966841503) (lf 3221487624) (lf 14966841503) (lf 14966841503)) (lf 51682952757270) (lf 94567060275244) (lf 7516782650))) (node (node (node (lf 872488965) (lf 119854284488794) (lf 872488965) (lf 872488965)) (node (lf 3959873587) (lf 972859988790083606) (lf 3959873587) (lf 3959873587)) (lf 2040037) (lf 7822239225953552613400)) (node (node (lf 139277) (lf 137998776008726) (lf 139277) (lf 139277)) (lf 5033730115) (lf 901214) (lf 1116992774689177644)) (node (node (lf 118757524684948) (lf 138002265882694) (lf 118757524684948) (lf 118757524684948)) (lf 6375989323) (lf 3260721) (lf 1008906378532044854)) (node (node (lf 3422871587) (lf 1071950177184858120) (lf 3422871587) (lf 3422871587)) (lf 1794139) (lf 98963160465419) (lf 126451354222650))) (node (node (node (lf 581639) (lf 134700240912392) (lf 581639) (lf 581639)) (node (lf 34638307581975) (lf 8781650062872800903194) (lf 34638307581975) (lf 34638307581975)) (lf 62129856929871) (lf 8412580072309605793816)) (node (node (lf 10403111059) (lf 1130534358689366042) (lf 10403111059) (lf 10403111059)) (lf 1026937276964839618) (lf 3326211) (lf 1117012565898772524)) (node (node (lf 981871590588432522) (lf 999876089398525960) (lf 981871590588432522) (lf 981871590588432522)) (lf 7583899665) (lf 3244399) (lf 100062672257078)) (node (node (lf 32438747504683) (lf 122052099489800) (lf 32438747504683) (lf 32438747504683)) (lf 6510338139) (lf 1026926274868150283) (lf 954868681635692608))) (node (node (node (lf 80999653353768227677749252) (lf 16844898312) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1581209) (lf 972881979022753828) (lf 1581209) (lf 1581209)) (lf 7584210993) (lf 8412697165899917639704)) (node (node (lf 117110136348821) (lf 138002265882660) (lf 117110136348821) (lf 117110136348821)) (lf 5973286981) (lf 3260687) (lf 8043645206227906461748)) (node (node (lf 1302559) (lf 82465922400264) (lf 1302559) (lf 1302559)) (lf 46734747664404) (lf 1008889888475185176) (lf 1117018064128081974)) (node (node (lf 24741830492172) (lf 1071933684510670860) (lf 24741830492172) (lf 24741830492172)) (lf 6510288929) (lf 136354072313867) (lf 1008918473160097864)))) (node (node (node (node (lf 1106053) (lf 1026937270790029396) (lf 1106053) (lf 1106053)) (node (lf 130854635823274) (lf 972858889278636052) (lf 130854635823274) (lf 130854635823274)) (lf 1099008066820260036) (lf 8043555118842196099096)) (node (node (lf 1302667) (lf 137998641790996) (lf 1302667) (lf 1302667)) (node (lf 105565935550638) (lf 999906875724578884) (lf 105565935550638) (lf 105565935550638)) (lf 16712130791) (lf 8486484144393913319452)) (node (node (lf 48929945346069) (lf 16442245168) (lf 48929945346069) (lf 48929945346069)) (lf 130305886871693) (lf 3227941) (lf 1008905280094470196)) (node (node (lf 35736342732817) (lf 118753161641992) (lf 35736342732817) (lf 35736342732817)) (lf 6510288981) (lf 94565113888779) (lf 1008926169741606970))) (node (node (node (lf 1409392645) (lf 1117019166458298464) (lf 1409392645) (lf 1409392645)) (node (lf 819754100241744018) (lf 999881586957139990) (lf 819754100241744018) (lf 819754100241744018)) (lf 58830516477995) (lf 819738702581776408)) (node (node (lf 3288604689) (lf 1130525562327777302) (lf 3288604689) (lf 3288604689)) (lf 15235326147) (lf 17249018049) (lf 94565114003500)) (node (node (lf 50031738740763) (lf 1130525565817438282) (lf 50031738740763) (lf 50031738740763)) (lf 7449862223) (lf 3309887) (lf 100063074795574)) (node (node (lf 12013887651) (lf 118753161773064) (lf 12013887651) (lf 12013887651)) (lf 50033349713947) (lf 100064618414134) (lf 16643915834))) (node (node (node (lf 9740205138888510980100) (lf 16441966600) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1107989974220161174) (lf 93463186325536) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 62129856897071) (lf 918817891968155672)) (node (node (lf 1220629) (lf 16844718112) (lf 1220629) (lf 1220629)) (lf 1026937276964839556) (lf 3227913) (lf 94565517049900)) (node (node (lf 15944730714125) (lf 81366276538376) (lf 15944730714125) (lf 15944730714125)) (lf 12396716473472877395984) (lf 3219847) (lf 918834387058524214)) (node (node (lf 90068884478223274941366282) (lf 7010429357724455305228) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 6376087583) (lf 136352327852096) (lf 8486484164185122619456))) (node (node (node (lf 112710479126669) (lf 138003205521416) (lf 112710479126669) (lf 112710479126669)) (node (lf 34638576115739) (lf 972881979022753830) (lf 34638576115739) (lf 34638576115739)) (lf 6577340466) (lf 8486529178191163850776)) (node (node (lf 7822230218758660702340) (lf 16844718118) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 1663051) (lf 3227925) (lf 1116998272784269364)) (node (node (lf 6375612447) (lf 82468069883912) (lf 6375612447) (lf 6375612447)) (lf 119311307415701) (lf 864776894657298443) (lf 136351656575030)) (node (node (lf 129753983303820) (lf 675621312663830548) (lf 129753983303820) (lf 129753983303820)) (lf 15101313240) (lf 136354475335776) (lf 123152416637000)))) (node (node (node (node (lf 1204359) (lf 116555749605460) (lf 1204359) (lf 1204359)) (node (lf 11215908654132681342992) (lf 882787994900365334) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 61029808136231) (lf 6715425574329711493144)) (node (node (lf 1433735) (lf 1130514567077117972) (lf 1433735) (lf 1433735)) (lf 105015575691422) (lf 17249018073) (lf 1117018062383251484)) (node (node (lf 18143619751945) (lf 138003608223792) (lf 18143619751945) (lf 18143619751945)) (lf 1062962225558880396) (lf 3260711) (lf 1035926877858742324)) (node (node (lf 87046200935750735069642768) (lf 4697915400) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 6510288921) (lf 136350985707564) (lf 119854284357690))) (node (node (node (lf 4630814725) (lf 136354743582820) (lf 4630814725) (lf 4630814725)) (node (lf 29140413874196) (lf 84667093270554) (lf 29140413874196) (lf 29140413874196)) (lf 58830449360938) (lf 954846689523875864)) (node (node (lf 1204243) (lf 137999044362266) (lf 1204243) (lf 1204243)) (lf 55530505183301) (lf 3187075) (lf 864785693569187884)) (node (node (lf 85232590957989897477251082) (lf 666609712007053320) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (lf 130856783569098) (lf 3227975) (lf 8265006136212335362102)) (node (node (lf 10773132750418740527108) (lf 972881979022753800) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 50033282596890) (lf 7114014727) (lf 1035933474257174592))) (node (node (node (lf 352267) (lf 138000118136840) (lf 352267) (lf 352267)) (node (lf 12953510041) (lf 118753161773088) (lf 12953510041) (lf 12953510041)) (lf 7449927727) (lf 83570400493592)) (node (node (lf 46732801155093) (lf 138003608223776) (lf 46732801155093) (lf 46732801155093)) (lf 6912811079) (lf 3178765) (lf 7084369478396991160372)) (node (node (lf 15944663597068) (lf 882786895388639240) (lf 15944663597068) (lf 15944663597068)) (lf 745555) (lf 126452897726475) (lf 954863184077553718)) (node (node (lf 94569476931722) (lf 693631313126834188) (lf 94569476931722) (lf 94569476931722)) (lf 123710025195679) (lf 9060565064) (lf 1026926275673751616))) (node (node (node (lf 7527046280383705464964) (lf 137998104789004) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 34088820228122) (lf 8781505956480817807402) (lf 34088820228122) (lf 34088820228122)) (lf 2023603) (lf 136349643259928)) (node (node (lf 30238650343447) (lf 16844898342) (lf 30238650343447) (lf 30238650343447)) (lf 99740291233317385788735498) (lf 3293463) (lf 1035926877187407924)) (node (node (lf 4228112407) (lf 1071939182068416520) (lf 4228112407) (lf 4228112407)) (lf 1098997070629994644) (lf 85769423388683) (lf 1035933474257109050)) (node (node (lf 3288719399) (lf 81367081943060) (lf 3288719399) (lf 3288719399)) (lf 1859683) (lf 136354743484427) (lf 126450951569480))))) (node (node (node (node (node (lf 155653) (lf 1117009269511323724) (lf 155653) (lf 155653)) (node (lf 7449468971) (lf 81368558370836) (lf 7449468971) (lf 7449468971)) (lf 15504023779) (lf 16644137066)) (node (node (lf 385055) (lf 1130514566540247052) (lf 385055) (lf 385055)) (node (lf 4362592311) (lf 882809985267433534) (lf 4362592311) (lf 4362592311)) (lf 1859763) (lf 136349911302172)) (node (node (lf 711652314142883974) (lf 138000118186026) (lf 711652314142883974) (lf 711652314142883974)) (lf 981896882577490058) (lf 3211553) (lf 1117009267900710964)) (node (node (lf 14966579355) (lf 84667093172232) (lf 14966579355) (lf 14966579355)) (lf 5570617367) (lf 94561892663307) (lf 125351037042746))) (node (node (node (lf 1597603) (lf 1117018066544001114) (lf 1597603) (lf 1597603)) (node (lf 3959857203) (lf 1071939182068547606) (lf 3959857203) (lf 3959857203)) (lf 135255904018658) (lf 1116991673835356184)) (node (node (lf 7600842271574581133446) (lf 137998775910422) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 4362469408) (lf 2105581) (lf 8486313016404165951532)) (node (node (lf 119307280507029) (lf 1130534361105285182) (lf 119307280507029) (lf 119307280507029)) (lf 778319) (lf 3178801) (lf 864791188308705334)) (node (node (lf 2617548835) (lf 118753161691144) (lf 2617548835) (lf 2617548835)) (lf 136904298930329) (lf 954862086109429812) (lf 136354475016250))) (node (node (node (lf 73735) (lf 134699569741832) (lf 73735) (lf 73735)) (node (lf 34638307680295) (lf 882790194058133530) (lf 34638307680295) (lf 34638307680295)) (lf 1957999) (lf 136349642866712)) (node (node (lf 5570224147) (lf 137999044624410) (lf 5570224147) (lf 5570224147)) (lf 125907840311491) (lf 3285391) (lf 1117009267363840044)) (node (node (lf 8043492070650799079562) (lf 76969035268104) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 7583932489) (lf 3178833) (lf 954863182198407222)) (node (node (lf 10847144912193109417990) (lf 1071964470836232200) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 1126021967331868826) (lf 105562176553024) (lf 1117004870659440704))) (node (node (node (lf 1663115) (lf 134703328296968) (lf 1663115) (lf 1663115)) (node (lf 1581237) (lf 1071964470836232224) (lf 1581237) (lf 1581237)) (lf 16040706222) (lf 1117004867975086104)) (node (node (lf 117108257235091) (lf 138001460477988) (lf 117108257235091) (lf 117108257235091)) (lf 5973286983) (lf 3162383) (lf 981883680853540916)) (node (node (lf 10537353356) (lf 693636807732150280) (lf 10537353356) (lf 10537353356)) (lf 1744981) (lf 83566776221707) (lf 1117015865104793654)) (node (node (lf 24741897609229) (lf 855760899712466956) (lf 24741897609229) (lf 24741897609229)) (lf 1843297) (lf 112157300195339) (lf 105560633327680)))) (node (node (node (node (lf 286739) (lf 136353132970060) (lf 286739) (lf 286739)) (node (lf 12819226795) (lf 81368558469140) (lf 12819226795) (lf 12819226795)) (lf 55531914428452) (lf 702645112269930520)) (node (node (lf 1302673) (lf 137998641659924) (lf 1302673) (lf 1302673)) (node (lf 4228341815) (lf 8191327250706466537534) (lf 4228341815) (lf 4228341815)) (lf 2007269) (lf 136349911416860)) (node (node (lf 1253401) (lf 1130525563669954602) (lf 1253401) (lf 1253401)) (lf 5167996941) (lf 3326241) (lf 8412724202890844700724)) (node (node (lf 999903581552459926) (lf 107756703186952) (lf 999903581552459926) (lf 999903581552459926)) (lf 48384015122454) (lf 918828891043889196) (lf 16643588154))) (node (node (node (lf 1409359877) (lf 136354072445018) (lf 1409359877) (lf 1409359877)) (node (lf 3959840787) (lf 882787995034877974) (lf 3959840787) (lf 3959840787)) (lf 16644882660) (lf 8043600154838469885976)) (node (node (lf 2214731785) (lf 1130507970141470742) (lf 2214731785) (lf 2214731785)) (lf 5033746499) (lf 901182) (lf 864785690750566444)) (node (node (lf 1269787) (lf 134704670638150) (lf 1269787) (lf 1269787)) (lf 7449731147) (lf 3309873) (lf 1026920777309962294)) (node (node (lf 6644097059) (lf 107756703318024) (lf 6644097059) (lf 6644097059)) (lf 52232909905995) (lf 98963563118603) (lf 136354877718586))) (node (node (node (lf 1237127) (lf 137998775795720) (lf 1237127) (lf 1237127)) (node (lf 34088551858214) (lf 4697915424) (lf 34088551858214) (lf 34088551858214)) (lf 62129856929839) (lf 8486367048604578218008)) (node (node (lf 14161207443) (lf 16844619808) (lf 14161207443) (lf 14161207443)) (lf 954875284410613892) (lf 3350935) (lf 1117015864433705004)) (node (node (lf 1286173) (lf 675621309442588680) (lf 1286173) (lf 1286173)) (lf 12396644405983100600336) (lf 3285391) (lf 100063074910262)) (node (node (lf 58827831877675) (lf 130849266253832) (lf 58827831877675) (lf 58827831877675)) (lf 6510338139) (lf 105560230330379) (lf 1117009268706017344))) (node (node (node (lf 81000833945388945089052676) (lf 134703730999304) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 2040001) (lf 107756837699620) (lf 2040001) (lf 2040001)) (lf 7584202800) (lf 981868289167409176)) (node (node (lf 117110136283269) (lf 138003608223780) (lf 117110136283269) (lf 117110136283269)) (lf 4899512329) (lf 3293455) (lf 8486367063997741006900)) (node (node (lf 2214846491) (lf 82466593488904) (lf 2214846491) (lf 2214846491)) (lf 48384216432660) (lf 83571944325144) (lf 1035927976967716918)) (node (node (lf 130303739125901) (lf 8781650055176219508748) (lf 130303739125901) (lf 130303739125901)) (lf 53332622901280) (lf 123152416636939) (lf 112157300195400)))) (node (node (node (node (lf 1204357) (lf 1117018066141347924) (lf 1204357) (lf 1204357)) (node (lf 62126769446959) (lf 999880487445512212) (lf 62126769446959) (lf 62126769446959)) (lf 1892455) (lf 8486276976612030644248)) (node (node (lf 1433739) (lf 1130507970007253012) (lf 1433739) (lf 1433739)) (node (lf 105565935550622) (lf 999917870841004102) (lf 105565935550622) (lf 105565935550622)) (lf 16712130743) (lf 981870488190664732)) (node (node (lf 18143619768329) (lf 16844898352) (lf 18143619768329) (lf 18143619768329)) (lf 130305886822541) (lf 3162407) (lf 1117015864970575924)) (node (node (lf 53330676293661) (lf 122052099178504) (lf 53330676293661) (lf 53330676293661)) (lf 5973385289) (lf 94567328989228) (lf 1026940568519524410))) (node (node (node (lf 2483134469) (lf 136354475098208) (lf 2483134469) (lf 2483134469)) (node (lf 1482805) (lf 8781559988681230073878) (lf 1482805) (lf 1482805)) (lf 60480320979018) (lf 864774695634288664)) (node (node (lf 270353) (lf 1130534358420930582) (lf 270353) (lf 270353)) (lf 1613893) (lf 17248821441) (lf 136350985044012)) (node (node (lf 50031738707987) (lf 1130534361910591562) (lf 50031738707987) (lf 50031738707987)) (lf 14966972619) (lf 3350935) (lf 136351656132662)) (node (node (lf 15235113123) (lf 882809985133166600) (lf 15235113123) (lf 15235113123)) (lf 51683154083914) (lf 136351656763446) (lf 918839882200711232))) (node (node (node (lf 9740205143287027277830) (lf 16844619784) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1499317) (lf 999892582073188384) (lf 1499317) (lf 1499317)) (lf 7449960551) (lf 954846689523990552)) (node (node (lf 29139004465171) (lf 138001460477984) (lf 29139004465171) (lf 29139004465171)) (lf 4899528771) (lf 3260681) (lf 136350985437228)) (node (node (lf 18143888187405) (lf 81366410756104) (lf 18143888187405) (lf 18143888187405)) (lf 1728595) (lf 83571943604235) (lf 1117004869988352054)) (node (node (lf 90068884532267569981440010) (lf 666609715362562060) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 778319) (lf 123154362794056) (lf 981890279399964736))) (node (node (node (lf 112711552966797) (lf 134705073340424) (lf 112711552966797) (lf 112711552966797)) (node (lf 34638576050203) (lf 118753161953318) (lf 34638576050203) (lf 34638576050203)) (lf 2023669) (lf 1026904285441196056)) (node (node (lf 7822230220957683957892) (lf 138001460477990) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 58829979623499) (lf 3162391) (lf 918833285130944564)) (node (node (lf 2080595991) (lf 909809593067159560) (lf 2080595991) (lf 2080595991)) (lf 1098997070630109380) (lf 85770967253020) (lf 105557948629050)) (node (node (lf 15839109260) (lf 7969669061156398088212) (lf 15839109260) (lf 15839109260)) (lf 140752589668568) (lf 125351439925259) (lf 123152819290184)))) (node (node (node (node (lf 1335431) (lf 136353669791828) (lf 1335431) (lf 1335431)) (node (lf 11216124826914795126800) (lf 82468069965846) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 60480052543558) (lf 7084360455804573614104)) (node (node (lf 1695879) (lf 1130525562193559572) (lf 1695879) (lf 1695879)) (lf 1581121) (lf 2040025) (lf 1117019161894895644)) (node (node (lf 48930482233365) (lf 138004682096688) (lf 48930482233365) (lf 48930482233365)) (lf 129756131000460) (lf 3309863) (lf 1117019163505508404)) (node (node (lf 87046201075363972919820304) (lf 118753161674760) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 5973286937) (lf 864790088797028363) (lf 136354072313914))) (node (node (node (lf 10000375941) (lf 126451354255462) (lf 10000375941) (lf 10000375941)) (node (lf 3557064724) (lf 999883785980133402) (lf 3557064724) (lf 3557064724)) (lf 15906676941) (lf 1026904284635545624)) (node (node (lf 1543675923) (lf 1130496975293464602) (lf 1543675923) (lf 1543675923)) (lf 55531042054213) (lf 3195139) (lf 864785693971841068)) (node (node (lf 85232590957989897410068490) (lf 675616911396012040) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 5302231113) (lf 3293511) (lf 8486367065097252634678)) (node (node (lf 10773348923200854310916) (lf 107756837699592) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 122610245066907) (lf 7114014731) (lf 105560230395968))) (node (node (node (lf 614411) (lf 16442064904) (lf 614411) (lf 614411)) (node (lf 16711688375) (lf 104458302767136) (lf 16711688375) (lf 16711688375)) (lf 110620845065368920025317422) (lf 136349642981400)) (node (node (lf 29139004465157) (lf 138004682096672) (lf 29139004465157) (lf 29139004465157)) (lf 98531217785703672605851654) (lf 3195149) (lf 8043600170231632674868)) (node (node (lf 17594132365324) (lf 81368558239752) (lf 17594132365324) (lf 17594132365324)) (lf 14698586323) (lf 9060614155) (lf 8265123229802647207990)) (node (node (lf 95668988559498) (lf 855760899175350284) (lf 95668988559498) (lf 95668988559498)) (lf 123160269373646) (lf 7114129419) (lf 1117018064799170624))) (node (node (node (lf 7527046286980976582794) (lf 137998104838156) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 32438948806682) (lf 909831583300042800) (lf 32438948806682) (lf 32438948806682)) (lf 2056419) (lf 136349643309080)) (node (node (lf 2080579607) (lf 138002265882662) (lf 2080579607) (lf 2080579607)) (lf 120410282221763) (lf 3326231) (lf 98963160629300)) (node (node (lf 6375596055) (lf 84664543035400) (lf 6375596055) (lf 6375596055)) (lf 6376071239) (lf 136349911056391) (lf 105560230330426)) (node (node (lf 4228259887) (lf 855765297221861396) (lf 4228259887) (lf 4228259887)) (lf 6913040483) (lf 126450951569419) (lf 126451354222664))))) (node (node (node (node (node (lf 286725) (lf 1117012568046256204) (lf 286725) (lf 286725)) (node (lf 4228243495) (lf 81368558387220) (lf 4228243495) (lf 4228243495)) (lf 1876069) (lf 16644104304)) (node (node (lf 647199) (lf 1130525561656688652) (lf 647199) (lf 647199)) (node (lf 4362592303) (lf 7969876249829001691198) (lf 4362592303) (lf 4362592303)) (lf 1728691) (lf 1116998271173656604)) (node (node (lf 819738705199775878) (lf 1130507971483648042) (lf 819738705199775878) (lf 819738705199775878)) (lf 981897982089117834) (lf 3244321) (lf 8486484157588052852788)) (node (node (lf 12819095703) (lf 2416181256) (lf 12819095703) (lf 12819095703)) (lf 6375923735) (lf 864785690750451723) (lf 126450682888250))) (node (node (node (lf 7158066364012550996100) (lf 1035947768177016922) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3557187619) (lf 8781415873493153955862) (lf 3557187619) (lf 3557187619)) (lf 1892581) (lf 819738698957897752)) (node (node (lf 2214731789) (lf 137998775926806) (lf 2214731789) (lf 2214731789)) (lf 17181450430) (lf 140754267570412) (lf 1116991675177533484)) (node (node (lf 14563877015) (lf 1130525565414785092) (lf 14563877015) (lf 14563877015)) (lf 909391) (lf 3211569) (lf 100060390441014)) (node (node (lf 2885984291) (lf 122052099227656) (lf 2885984291) (lf 2885984291)) (lf 136354006204568) (lf 981883680853491723) (lf 136354743484474))) (node (node (node (lf 188423) (lf 137998104625160) (lf 188423) (lf 188423)) (node (lf 34638307680279) (lf 909811792090808346) (lf 34638307680279) (lf 34638307680279)) (lf 62129856929895) (lf 864774696171208728)) (node (node (lf 10134659219) (lf 1130514567479771162) (lf 10134659219) (lf 10134659219)) (lf 125908377247941) (lf 3293443) (lf 8486484153190006341676)) (node (node (lf 981871590655615114) (lf 882782497342062600) (lf 981871590655615114) (lf 981871590655615114)) (lf 7584096333) (lf 3342673) (lf 981884780365283382)) (node (node (lf 88859811120685952352403462) (lf 111055641034760) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1126020317460381850) (lf 981890277923356679) (lf 8412670166292385923136))) (node (node (node (lf 1155085) (lf 138001863180296) (lf 1155085) (lf 1155085)) (node (lf 1482905) (lf 118753161953312) (lf 1482905) (lf 1482905)) (lf 131407076245678) (lf 8412670144302153367576)) (node (node (lf 117110136283283) (lf 16442245156) (lf 117110136283283) (lf 117110136283283)) (lf 4899528713) (lf 3211535) (lf 136351521914932)) (node (node (lf 86321998758028) (lf 82465519747080) (lf 86321998758028) (lf 86321998758028)) (lf 48384216547396) (lf 83571943997464) (lf 8486529194683838267446)) (node (node (lf 26941055082509) (lf 7969849200743446724620) (lf 26941055082509) (lf 26941055082509)) (lf 6510338137) (lf 112157702848523) (lf 136352327614528)))) (node (node (node (node (lf 548899) (lf 1117015867118059604) (lf 548899) (lf 548899)) (node (lf 16040452267) (lf 882786895523250196) (lf 16040452267) (lf 16040452267)) (lf 6778552356) (lf 1116978479695626264)) (node (node (lf 1433745) (lf 137998641709076) (lf 1433745) (lf 1433745)) (node (lf 96111964126363120197550110) (lf 8781623061066245931070) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 2007253) (lf 1117009266290098204)) (node (node (lf 18143619768341) (lf 1130534359763107882) (lf 18143619768341) (lf 18143619768341)) (lf 130305886871749) (lf 3178789) (lf 8486511179185817124916)) (node (node (lf 35736342732825) (lf 4697882632) (lf 35736342732825) (lf 35736342732825)) (lf 51682550005782) (lf 1008900883591462956) (lf 136353132675130))) (node (node (node (lf 2483101701) (lf 136354072494170) (lf 2483101701) (lf 2483101701)) (node (lf 12148170915) (lf 8781532967083465801750) (lf 12148170915) (lf 12148170915)) (lf 61030076801099) (lf 8412535036313332006936)) (node (node (lf 3288473609) (lf 137998776188950) (lf 3288473609) (lf 3288473609)) (lf 13624713411) (lf 770110) (lf 94562832302124)) (node (node (lf 50031738724379) (lf 138003608223814) (lf 50031738724379) (lf 50031738724379)) (lf 6375989319) (lf 3244351) (lf 1035927976698921014)) (node (node (lf 3422904355) (lf 4698013704) (lf 3422904355) (lf 3422904355)) (lf 52232909905947) (lf 100059450884107) (lf 7517061178))) (node (node (node (lf 9739988966106397196292) (lf 137999044263944) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 34088551858198) (lf 4697931808) (lf 34088551858198) (lf 34088551858198)) (lf 7584211047) (lf 864774698855563288)) (node (node (lf 12013756563) (lf 16844636192) (lf 12013756563) (lf 12013756563)) (lf 1026932878448541828) (lf 3178761) (lf 1035922479409578028)) (node (node (lf 18143888236565) (lf 693635708220506120) (lf 18143888236565) (lf 18143888236565)) (lf 12396716463577138528272) (lf 3252619) (lf 136351656247350)) (node (node (lf 58827831894059) (lf 999910174259494920) (lf 58827831894059) (lf 58827831894059)) (lf 794719) (lf 105562176880704) (lf 8265123235300205346880))) (node (node (node (lf 81000834017446539126980612) (lf 138002265882632) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 2039961) (lf 118753161953316) (lf 2039961) (lf 2039961)) (lf 811059) (lf 1117012564556595224)) (node (node (lf 6641530511650192507012) (lf 138004682096676) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 48933166948361) (lf 3326223) (lf 864790091615698996)) (node (node (lf 2214846487) (lf 855766396733407240) (lf 2214846487) (lf 2214846487)) (lf 119311307530437) (lf 136349643497496) (lf 100063075188790)) (node (node (lf 11611226252) (lf 675621310113693716) (lf 11611226252) (lf 11611226252)) (lf 141302345490649) (lf 123154362925152) (lf 136353132675144)))) (node (node (node (node (lf 1335429) (lf 1035944469642133588) (lf 1335429) (lf 1335429)) (node (lf 62126769446957) (lf 693636810684973078) (lf 62126769446957) (lf 62126769446957)) (lf 61029808365607) (lf 774702706307989528)) (node (node (lf 1695883) (lf 134700107087892) (lf 1695883) (lf 1695883)) (lf 105565935485086) (lf 17249018073) (lf 1117012564825030684)) (node (node (lf 48930482233367) (lf 138002265882672) (lf 48930482233367) (lf 48930482233367)) (lf 129756131049668) (lf 3211559) (lf 1117018063993864244)) (node (node (lf 53330676293657) (lf 93461307228168) (lf 53330676293657) (lf 53330676293657)) (lf 5973385241) (lf 94565516541963) (lf 1035947767908483130))) (node (node (node (lf 2483200005) (lf 136354475147360) (lf 2483200005) (lf 2483200005)) (node (lf 3557179428) (lf 855768595756744730) (lf 3557179428) (lf 3557179428)) (lf 60480320978986) (lf 83567716024344)) (node (node (lf 401425) (lf 137999044313114) (lf 401425) (lf 401425)) (lf 55530505150531) (lf 141303889002688) (lf 864785691287486508)) (node (node (lf 85231410240267290920763402) (lf 1130534362850115672) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 16040714443) (lf 3227973) (lf 864791188845625398)) (node (node (lf 55528894341157) (lf 104458302767112) (lf 55528894341157) (lf 55528894341157)) (lf 51683154083866) (lf 105557411708939) (lf 954868679756546112))) (node (node (node (lf 106507) (lf 16441982984) (lf 106507) (lf 106507)) (node (lf 12282405017) (lf 1071950177184858144) (lf 12282405017) (lf 12282405017)) (lf 7449960527) (lf 1026904284635660312)) (node (node (lf 29139004497941) (lf 16844898336) (lf 29139004497941) (lf 29139004497941)) (lf 5302198343) (lf 3293449) (lf 136350985486380)) (node (node (lf 144131132739452940) (lf 765693303332175880) (lf 144131132739452940) (lf 144131132739452940)) (lf 696403) (lf 105562176487435) (lf 8412670160794827784246)) (node (node (lf 783720904639398026) (lf 8781325796003048243212) (lf 783720904639398026) (lf 783720904639398026)) (lf 778271) (lf 125353386082376) (lf 1117012567240949824))) (node (node (node (lf 6346382602072256233604) (lf 138003608223752) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 34088820293674) (lf 7969849217236121141290) (lf 34088820293674) (lf 34088820293674)) (lf 2007267) (lf 1117018062114816024)) (node (node (lf 1237015) (lf 138001863180326) (lf 1237015) (lf 1237015)) (lf 58829979639883) (lf 3227927) (lf 1008905279020531764)) (node (node (lf 4228112411) (lf 972859988789870600) (lf 4228112411) (lf 4228112411)) (lf 1098997070630109332) (lf 918820090991050763) (lf 981890277923356730)) (node (node (lf 1433647) (lf 7010456383720266088468) (lf 1433647) (lf 1433647)) (lf 17181712606) (lf 125351842578443) (lf 136354475016264)))) (node (node (node (node (lf 1597575) (lf 136353669840980) (lf 1597575) (lf 1597575)) (node (lf 91882494649641645491191824) (lf 972859988789952534) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 60480052543526) (lf 7822230218754297856024)) (node (node (lf 1433759) (lf 1130534358286712852) (lf 1433759) (lf 1433759)) (lf 35738356162593) (lf 2056411) (lf 136349911695388)) (node (node (lf 48929945329673) (lf 138001460543550) (lf 48929945329673) (lf 48929945329673)) (lf 1695823) (lf 3162411) (lf 98963563561012)) (node (node (lf 87046201075363972919787536) (lf 93461307244552) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (lf 48933972287513) (lf 98965106786356) (lf 1026943867054456890))) (node (node (node (lf 13221601413) (lf 136354877751398) (lf 13221601413) (lf 13221601413)) (node (lf 12148170901) (lf 7969759136447480545306) (lf 12148170901) (lf 12148170901)) (lf 15906676909) (lf 1035911484024504344)) (node (node (lf 1812111379) (lf 137999044444186) (lf 1812111379) (lf 1812111379)) (lf 55531042086981) (lf 3219847) (lf 1116998272247398444)) (node (node (lf 120407194837147) (lf 693631310173929480) (lf 120407194837147) (lf 120407194837147)) (lf 6510207049) (lf 3342663) (lf 864791191127326774)) (node (node (lf 30239724199971) (lf 909834881834975240) (lf 30239724199971) (lf 30239724199971)) (lf 122610245001371) (lf 7516667915) (lf 105560633049152))) (node (node (node (lf 1155211) (lf 16844718088) (lf 1155211) (lf 1155211)) (node (lf 1499289) (lf 972881979022753824) (lf 1499289) (lf 1499289)) (lf 16040902862) (lf 7822338305145354944536)) (node (node (lf 46731190509573) (lf 16844636196) (lf 46731190509573) (lf 46731190509573)) (lf 4899528773) (lf 3244301) (lf 819754095341912116)) (node (node (lf 86322065875085) (lf 909808493555515400) (lf 86322065875085) (lf 86322065875085)) (lf 14295916739) (lf 16644104203) (lf 8412697182392592056374)) (node (node (lf 1417261) (lf 76970511826956) (lf 1417261) (lf 1417261)) (lf 123160269373598) (lf 9060614216) (lf 1035933474525855808))) (node (node (node (lf 253969) (lf 1130496974353940492) (lf 253969) (lf 253969)) (node (lf 1564735) (lf 972881979022753840) (lf 1564735) (lf 1564735)) (lf 2056403) (lf 1116987276057215004)) (node (node (lf 3691192343) (lf 138003205521446) (lf 3691192343) (lf 3691192343)) (lf 8043708269824413548682) (lf 3195163) (lf 136351522029620)) (node (node (lf 6375858207) (lf 84664945688584) (lf 6375858207) (lf 6375858207)) (lf 6376071191) (lf 136349911932956) (lf 105560632983610)) (node (node (lf 7449485359) (lf 882786895388737556) (lf 7449485359) (lf 7449485359)) (lf 7181475939) (lf 126451354222603) (lf 7517061192))))) (node (node (node (node (node (lf 548869) (lf 1117015866581188684) (lf 548869) (lf 548869)) (node (lf 7449468967) (lf 1071938082556919828) (lf 7449468967) (lf 7449468967)) (lf 6778798148) (lf 16643915787)) (node (node (lf 81605370723245044590002182) (lf 1130534357749841932) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4362592287) (lf 972881979022819390) (lf 4362592287) (lf 4362592287)) (lf 9224480056518695862450) (lf 1026906483658915868)) (node (node (lf 819742003801809030) (lf 138000118366250) (lf 819742003801809030) (lf 819742003801809030)) (lf 1679437) (lf 3277089) (lf 981883682330198068)) (node (node (lf 14966579351) (lf 2550398984) (lf 14966579351) (lf 14966579351)) (lf 51682952757318) (lf 94562832187399) (lf 7114129466))) (node (node (node (lf 1089541) (lf 1035947768579670106) (lf 1089541) (lf 1089541)) (node (lf 3557187603) (lf 82468070096918) (lf 3557187603) (lf 3557187603)) (lf 2040039) (lf 7084369463003828371480)) (node (node (lf 3288473613) (lf 1130496975025029142) (lf 3288473613) (lf 3288473613)) (lf 1597507) (lf 7449862207) (lf 819749697698054188)) (node (node (lf 14563877013) (lf 1130534361507938372) (lf 14563877013) (lf 14563877013)) (lf 5302214727) (lf 3244337) (lf 981884780365168694)) (node (node (lf 2886000675) (lf 882798990016725000) (lf 2886000675) (lf 2886000675)) (lf 136354476007576) (lf 1026919677798285323) (lf 126450951569466))) (node (node (node (lf 319495) (lf 137998641561608) (lf 319495) (lf 319495)) (node (lf 30239992635415) (lf 999883785980395546) (lf 30239992635415) (lf 30239992635415)) (lf 7584211051) (lf 8043645190834743672856)) (node (node (lf 10403094675) (lf 1130525562596212762) (lf 10403094675) (lf 10403094675)) (lf 117111747289221) (lf 3318163) (lf 981879284283686956)) (node (node (lf 981870491076804746) (lf 76970511663112) (lf 981870491076804746) (lf 981870491076804746)) (lf 7584096329) (lf 3318163) (lf 1035927976699035702)) (node (node (lf 1400875) (lf 118753161953288) (lf 1400875) (lf 1400875)) (lf 1826911) (lf 1008911876090232843) (lf 8486457142587358347328))) (node (node (node (lf 42334217805837) (lf 16442245128) (lf 42334217805837) (lf 42334217805837)) (node (lf 2039989) (lf 122052099489824) (lf 2039989) (lf 2039989)) (lf 131407076245678) (lf 1117009266021662744)) (node (node (lf 117108525703317) (lf 16844898340) (lf 117108525703317) (lf 117108525703317)) (lf 48933166964745) (lf 3244303) (lf 864790089333997620)) (node (node (lf 10537304204) (lf 82465788182536) (lf 10537304204) (lf 10537304204)) (lf 48384216547348) (lf 918817895927611416) (lf 1026920778115612726)) (node (node (lf 26391299309580) (lf 999876089399001100) (lf 26391299309580) (lf 26391299309580)) (lf 6510338081) (lf 1008926169741606923) (lf 136352327663680)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8486529211176512684116) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 16040583343) (lf 909808493555925012) (lf 16040583343) (lf 16040583343)) (lf 15906676933) (lf 7822194189957278826520)) (node (node (lf 1695889) (lf 1130496974890811412) (lf 1695889) (lf 1695889)) (node (lf 864796144030826654) (lf 972885277557702724) (lf 864796144030826654) (lf 864796144030826654)) (lf 2007221) (lf 8265123215508996046876)) (node (node (lf 13745439023113) (lf 138001460478000) (lf 13745439023113) (lf 13745439023113)) (lf 112713566560397) (lf 3195173) (lf 1008905279691817012)) (node (node (lf 53328528777241) (lf 111055640723464) (lf 53328528777241) (lf 53328528777241)) (lf 1777753) (lf 1026915279751708683) (lf 136353669611578))) (node (node (node (lf 4630585349) (lf 1117018066946654304) (lf 4630585349) (lf 4630585349)) (node (lf 12148170899) (lf 972859988790263830) (lf 12148170899) (lf 12148170899)) (lf 61030076604459) (lf 8486322012608304431128)) (node (node (lf 139273) (lf 1130514567211335702) (lf 139273) (lf 139273)) (lf 14161584323) (lf 17249018081) (lf 981879282807029804)) (node (node (lf 50029859659795) (lf 138004682096710) (lf 50029859659795) (lf 50029859659795)) (lf 7449731143) (lf 3277119) (lf 100062672142390)) (node (node (lf 6644129827) (lf 111055640854536) (lf 6644129827) (lf 6644129827)) (lf 52232909840411) (lf 864791188308672523) (lf 16643866682))) (node (node (node (lf 79791760533807327459983364) (lf 16844587016) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12819292311) (lf 130849265991712) (lf 12819292311) (lf 12819292311)) (lf 62129856897103) (lf 1116998270905221144)) (node (node (lf 14161240211) (lf 138000118136864) (lf 14161240211) (lf 14161240211)) (lf 1026937276495052932) (lf 3211529) (lf 1035922479812231212)) (node (node (lf 18143888236557) (lf 81366008102920) (lf 18143888236557) (lf 18143888236557)) (lf 12396716473472877428752) (lf 3187075) (lf 8043699250522946633782)) (node (node (lf 90067113590792198824411146) (lf 999917870841004040) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 778331) (lf 105560632983563) (lf 8412697187890150195264))) (node (node (node (lf 95118293082253) (lf 134704670638088) (lf 95118293082253) (lf 95118293082253)) (node (lf 34638576115755) (lf 122052099489828) (lf 34638576115755) (lf 34638576115755)) (lf 679987) (lf 1117015863091527704)) (node (node (lf 7822122132367603810436) (lf 138000118136870) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 5973286921) (lf 3195157) (lf 864790092018352180)) (node (node (lf 4228128799) (lf 882787994900283400) (lf 4228128799) (lf 4228128799)) (lf 117112149942421) (lf 774704900767711243) (lf 136351656525878)) (node (node (lf 15839109290) (lf 675621311187435540) (lf 15839109290) (lf 15839109290)) (lf 140752589668568) (lf 123152819290123) (lf 136353669611592)))) (node (node (node (node (lf 1597573) (lf 1035944470044786772) (lf 1597573) (lf 1597573)) (node (lf 62126769446929) (lf 82466593570838) (lf 62126769446929) (lf 62126769446929)) (lf 56631493189671) (lf 1116987275788779544)) (node (node (lf 1302663) (lf 137998641971220) (lf 1302663) (lf 1302663)) (lf 864796144030826654) (lf 2105593) (lf 1117015863359963164)) (node (node (lf 48929945346057) (lf 138003205521456) (lf 48929945346057) (lf 48929945346057)) (lf 129756131049612) (lf 3227943) (lf 1035926877456089140)) (node (node (lf 87045020344130017658339344) (lf 107756703219720) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 6510288969) (lf 136350985674796) (lf 119853881704506))) (node (node (node (lf 4630683653) (lf 136354743533668) (lf 4630683653) (lf 4630683653)) (node (lf 3557179412) (lf 84667093221402) (lf 3557179412) (lf 3557179412)) (lf 60480320782378) (lf 918817891968040984)) (node (node (lf 1187980) (lf 137999044345882) (lf 1187980) (lf 1187980)) (lf 46734412161093) (lf 3162371) (lf 8043645201829859950636)) (node (node (lf 85232590831888008332066826) (lf 1130534363252768862) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 16040845519) (lf 3162439) (lf 8043645207327418089526)) (node (node (lf 55528894275589) (lf 909831583300042760) (lf 55528894275589) (lf 55528894275589)) (lf 51683154018330) (lf 119852807700491) (lf 1026926274868215872))) (node (node (node (lf 221195) (lf 16844636168) (lf 221195) (lf 221195)) (node (lf 1581239) (lf 4698013728) (lf 1581239) (lf 1581239)) (lf 7449927759) (lf 83569997840408)) (node (node (lf 46731190542357) (lf 138002265882656) (lf 46731190542357) (lf 46731190542357)) (lf 56630151028807) (lf 3326217) (lf 819754092120686644)) (node (node (lf 17594132414476) (lf 81367081844744) (lf 17594132414476) (lf 17594132414476)) (lf 6107603027) (lf 123154362793995) (lf 8486457137089800208438)) (node (node (lf 95669055742090) (lf 7010456379322219577356) (lf 95669055742090) (lf 95669055742090)) (lf 123710025195727) (lf 126452897726536) (lf 1117015865775882304))) (node (node (node (lf 7526974222789667537028) (lf 138004682096648) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 34088820293658) (lf 8191210146121038413866) (lf 34088820293658) (lf 34088820293658)) (lf 2056439) (lf 1035911484293300248)) (node (node (lf 1677910035) (lf 16442245158) (lf 1677910035) (lf 1677910035)) (lf 99739700883462732043010058) (lf 3277079) (lf 1026919677798449204)) (node (node (lf 6375596059) (lf 999881586956746760) (lf 6375596059) (lf 6375596059)) (lf 1098995421161226388) (lf 85769020735499) (lf 1008911876090232890)) (node (node (lf 3288719403) (lf 693635711173345300) (lf 3288719403) (lf 3288719403)) (lf 17181712600) (lf 136354743484423) (lf 136354743484488)))) (node (node (node (node (lf 1335443) (lf 1117015867520712794) (lf 1335443) (lf 1335443)) (node (lf 11216124835161333678096) (lf 82468069998614) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 16040911075) (lf 8486313005409049673752)) (node (node (lf 1695903) (lf 1130488178931875862) (lf 1695903) (lf 1695903)) (lf 4362584112) (lf 2105595) (lf 136349911744540)) (node (node (lf 48930482233353) (lf 1130514569895690302) (lf 48930482233353) (lf 48930482233353)) (lf 647243) (lf 3195179) (lf 136351522308148)) (node (node (lf 87046201075363972785569808) (lf 107756703236104) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (lf 136904298930389) (lf 98960878764043) (lf 1035951066443415610))) (node (node (node (lf 13221666949) (lf 136354877800550) (lf 13221666949) (lf 13221666949)) (node (lf 134152566751380) (lf 8191120065332397817882) (lf 134152566751380) (lf 134152566751380)) (lf 15906480301) (lf 83569997725720)) (node (node (lf 1812127763) (lf 1130507970409906202) (lf 1812127763) (lf 1812127763)) (lf 97926090784102505085681668) (lf 3252619) (lf 1035922479140896812)) (node (node (lf 120407060603027) (lf 76967961526280) (lf 120407060603027) (lf 120407060603027)) (lf 7583948873) (lf 3195211) (lf 1116998272918487094)) (node (node (lf 10846928735012479320070) (lf 972885277557686280) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 120410684874907) (lf 16643473415) (lf 136352327336000))) (node (node (node (lf 1269899) (lf 134702925594632) (lf 1269899) (lf 1269899)) (node (lf 2039991) (lf 999903577189629984) (lf 2039991) (lf 2039991)) (lf 16040902830) (lf 8043699234030272217112)) (node (node (lf 46732801187861) (lf 138000118136868) (lf 46732801187861) (lf 46732801187861)) (lf 48933166964805) (lf 3260685) (lf 864790088797077556)) (node (node (lf 86321998758028) (lf 972858889278226440) (lf 86321998758028) (lf 86321998758028)) (lf 14698569923) (lf 774702707851493400) (lf 8486484158687564480566)) (node (node (lf 26941055131685) (lf 855760899175399436) (lf 26941055131685) (lf 26941055131685)) (lf 123160269275294) (lf 16644104264) (lf 1035933474928508992))) (node (node (node (lf 385035) (lf 137998104920076) (lf 385035) (lf 385035)) (node (lf 35738356244535) (lf 107756837699632) (lf 35738356244535) (lf 35738356244535)) (lf 2056371) (lf 1116991674103791644)) (node (node (lf 84022336846697872777953286) (lf 138003608223782) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 927853687049044106) (lf 3277083) (lf 1117004869854134324)) (node (node (lf 10671579287) (lf 855768595756695560) (lf 10671579287) (lf 10671579287)) (lf 5973270551) (lf 810742494416699403) (lf 136352327270458)) (node (node (lf 3154468903) (lf 81368558338068) (lf 3154468903) (lf 3154468903)) (lf 6778806339) (lf 7517061131) (lf 16643866696))))))
set_option maxRecDepth 524288 in
private def p17604 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18c10581db052a008c04f83048cef1494366849d097a19dc45788a700c62ba233bc4bd0a4a1b4456a849d08f611dc4658063084619dc4778ae98416076c011830504ae027c14c46779612095c574820b120e10643b580fd0ced2ba624e80630532237e04f8189060a008c0ed8907070a242a465c90911f6018410581d703b6077400f81a111ae2b1c12b80b102da231414c805703122bcc1988930897b01643668ad50da207f425e88a5119a2cc419788f8897b1b4405a80590d9a2b540fe84bd03be228c465816d11ce0cbc57445258da22cfc56a88df085e1494599832b00b61b440fe8ae902da12f40ef88ca8a3b1f7422687de897b069c02381d10a3a147c25c84bd0a4614545788218961309a412e829095d3011c0fe808709c6139c25c84bf0a46145c58a8b091589237e2928ad50656016c36881fd15d22b24467885902da2be446f4ae9894207bc574805d03ba14945998ad50656016c368820b03b6007c0d08ac7167a2bcc59fc0b1015a213a59ec16d02e622d2292cb3315aa0cac02d86cd0da2149445380610416075c0ed81dd003e06844508ac70162227c0b58af28a4b016c0fe842f034e212c45180ad03be2c040e8844d0a3e149410d4b3b80560132599c8cd15aa1b4436688a50656016c0fe8b3182da215c57c88dc8d9b2cac3664b2f91f6106449446cd8d9a061458b8ad515fe2cbc59884531665136e2a884da957f2afc10d4b338da202d456a844d15aa1b440fe8b3b0436148c25c8b329677077c46e4b3195aa061458b86cd166a2cbc57f8b309673077c4744b3195aa1b440fe80b5064a11a422981a7008e127441487ad166204c425c80870a46139c10f84bf0536145c1488b3784822b1259ac8b90832230a599c51d03a2069446e4b3189c61474043813103a52cbe3668ad511de10644834b0984820a4414d844d043d2c0602c8047034e2c5443fc1d10a2a154428f483b9612145a367c04716291b3656a86d108f611dc2118b010d9a11a443f883a8d9b128458081c703de11dc23d842315aa1b3422386ce9643138c2a784d896032cac42c890705ca2c823d3c4470f4d14f6195832f125113b629e84cb810e132c27644c78a26146c25c84c7099a14ec5804b2196562c8423b847b0846061458b8ad5164e1b42596c4e7010d2cae0c2820b1653093c14c4b27816a07f424e8aff1176241c42c832f08d2209c3d48131164b021c27184e7097212fc266853916032c040284b2390761ea40e5821a9643011c02488f8963f070458dc1a103b52c560d381c09627090408346d18da2217405588d090ff072c3d446d195aa2c6447882070da205a40c28181117a015c58946d18da201744788ad516422c8c4818aed01422c5443f8b1a962b069c1038047163e2c5c45e8b19040e011c28b84bf09ce021c0bb8b1512312c8e1058aec9643015c02c88bd12062ac41058b1d803e076a58dcb19040e2c4a561c047037e2b140d089030416076a43fc05d15851b4656a8b1911e2081c0238ae910fe2b2402a89030da22c6c5908b1d010e0a640498ac391a205ac0b688bd158622a2590c1a7040e011c27384bf0a2e2c7e0e0841912252c6e58d887e8da323c45748ac91206069c43f8ad51632081c0238241037e145c25f84e70da22c7602a816916391b464788ae91592240c0d38207008e09040df8517097e139c43f805516321b4458ec087163702944684b19865e244a368c6d1162e22f40b588d0962f017c5614b15893a0f82368c8a902da2342367c6cf08a61b42589c8d111c2217457c88a896230cbc4964b0f817e2c1a586c04d000603fa10ec21d010d14962a88524960f2c1c04347e38a9a13d23efc7e308a61f7a585c4f5161315342734b0789d22a7e54f80fe843b13ac10e8b05898e14aa581c17302ee22c2580c00705b52bfe02b805911752bf645d8173114d2bee2a784f295f3011401680ab02262bde0268abd810e2af426644ff8a9613fa57ac24105362a82579c1f9008e021c56084e7053612fc1488517048206fa578cac5053609041484aa184322a840df4aef8a9e144a576c29904ae0a52575c55109f92ba625081f295cf0ccc1f04ae5864201240bb808709c612e42a18ae387920d2a570c50103312b7e0438abd0a012b7624e8adb80be051255ccab9029e01744434ac783022ac2261c0b1158e011c0cb85010a0a141c25c84bf0986138c2688529010e014c19f821e95b303fc02684f30a9e133256bc50309df15442774ad584fa12aa564c06115912b4e05083e095a313e40d381bf159f131c28d4acd87fa10ca565c51b010e131c2754ac3893a2b0a564c20b03ad2b1e0b4849d02d605b446488b300be2b0a040c08301022b160d381be958703240a44ac184322afe0438523157b153c2714abb816a086429184b909c6021c190892e9573052c0a6814f113a221c55bc03b00e92ad6196892e95670dc40784ab1893a0a4e02f814885230a4c04e8290955f027c14a418f831e0faa556c35506cd2aae1ac83b4955303f41264aa788760b1418a424b8506092a552c35506c92a8e10581d49543144c2a78522953f152c27b4a9d812a026c0124a9b866e028a54cc86d075e21d21eec4b309490f6e1ee809f07b50ece17983b2952f08340eb444b887e1292067c0cf02851126224844b010d1f5e3eb83970f7d2a561a18347100d) (ReplayFast.packedGroup 6 0xf6a59ec29b09e60904148828311e513ce08980ab0d7205a40218b3d11722d4c279854f099a23745b7c02d00992db608980ab03f213e25acc41308cd2cf6021811302d22cf45a984f30a9e133408980ab02d2010c27c804d03f200b44704b3d822602ac35c816909f22c8e0fc88bc963701641c28906910308040fb890e8d731ae40c188ff0d7206040b4809f013a0244021849d16b223cc4668b23110223bc36e81db03ba008c18288fb00b623c414e81fb1581220635c8b0d164622044668113030223cc5ac8169008601641008af6961b00a4015887b16922232580c2091219222e17082da91032c5c35c88a490f302740488ac5037e2c6c45346b98d7221e443fc0ab016a234243ccb0103062c5c0b480431102081427c887f0226222c46c8b4910f2015456c851b0a8e2cf256cc09d01222b140df8b1b119d13e602184f90a8e146c0df800b000a2b6227cc04309aa13e45864b6b86622ad241dc83b038522065808181030605a40488043093a220446989210156044c02684cd09a2153c2a684f30a0a03fc05c83cd16d51c9e24e82810e4d2dae0a3814b03312c0658086b9962e0604455809d0d712da623188b296cf0cb44564b01849206040c18b0096cb243c12488a896c718fc3bd45218a8e14825afcb5f11912d86025818702052d7e139890c8a6b153429a4b5d818a2ba2590cb21010d2d6e272808696b302ac4664b57920609cc487487f821e21fa5aac549032d2d4e05f80fe96a301640e74b4785020a7a59ec4eb16892bfe02180ab02da065c07f87e30a092b7e55880c7162e2cf4444887f82322282265c4cb0a891cf62a384c48d732c5c04f818308c622c425388b28b272b7c0cd422b89d6021a108c8bf162e22aa0e8c223046d051624e822b15e2164c35c8b170e7a243c455804511a605b40a2809d013e060c49081d1120a076c01188f3060a238c0fc891f00b60ca443f41d183a2118c49141d1866207420a2cb170e7a22ac469816d008a243c2c9849d0292051400f8021018e059c57f890504222d1c49181d1063a0cac182891e83a307dc02c80b1010e13942a8851f03a2069c4794b479156118c19b8b0192420e1448e4211921e24140fb80a1042223cc5848b0095ff2c5c455816d093a1b740ed8073014207d410688e30602248c48f805b065621fe57c88608f5b076c482473d962e127c39e8b470f591cf623f847704a218fa35ccaf1117e1ae443f863f85361cf431f487f893e2bc445f86b90f5b0a945a746b98f5a22f457888bf03f608ac12088b9008e095c43f820d119222d40b7829d0162172c560832f118509ee111827a8d631ac414086b890ff011c45d8aff034e21fc5624b4f8e7a1dea3d6caf1093e0a943d645938942018402e81f10b252d3646484a7118d1eb645a8af11172011c45e88bf03f608ac0b7829d01621dec2e5821915820a2c293831d0a9a145c0e1846308ae232239ec28b05021cf231fc2830e5d08ae115847f08ee18fc3d68b17169a243c5a78b510ef52d3e24f82a4969b127c5a68b1708fe11dc5a78b51850609443974b4f83ba1b7448281df11c51eb645e822b0c7e127c3d68215169b0a943bd4b41962a2c26209845c8c7f2d0c5a08b0915fa18fc45a889f022621325a5c3cd09591b7602f86dc8ddb060414c46dd83b2075c00f809d156108ae1158b4b04f608a411182810dba1bb4129873c96972d2c45b81df11792d2e145827d05022c5c24f8b47054a1cf25a3c47f08ee0942115c27704f208ac114822303922d1c4308b4110992d1e5a388bf11a62c5c45580ab02262d2a58bc17f162d2d2e4408043009a13342a78513158a23ca5a4c05f093a2d22440c05f093a00a4015888111262d26063815d028d2d1e021805916862d0436e829502d206140c4889f118e22d4055811301fe13dc2a584e9168b0c8c04346dd84ae098c36e4b43841e116a5a0c18108b6083c5764b3f84520a2c13b4b3d8226043c4454b3b844609da599c8bb085e231254cca9910992cc60fb81f911dd2ca6155800e96470cb447c4afd830a2ca255bc08b01222ada578caf108b52bce14c825905292bc61078aed013e118a574c04b030a093c0804a9f844608d228ccb3d113e05ac45041c5953e011c2748519010e115c0e248df80c2082c0eb81db03ba068457948cb834e10640e24853810e1f7641d8ac48da3153428b46cd914e223c42c8677821e03fa2a4c5050a4b153426844bf808e2cea25ec42f11f512e624e838507c223fa22dc45b0a4a23ec56a86d10d9a12e4477805911f20cbc45281fd1662233225cc063093a082c0ed8023060a027c576445b95aa1b4423d84770846116c4738853083211a417287fa88b72b5436886cd097e116c22986d1016a068c23b847b0846011c56a81fd0382144c25c84cd097a21a4016804d0226235225ecad5065e144c25c8523097a2b5436881fd08d2086c59181dd1592216225fc04703fa228c42588ad034602b41978419038212f617284c688b71b4429286770d9a12f456a88cb08b6242447d80610416075c0ed829503ba068446b8169031206040588931118a0cc402b8af288b70114148824115aa07f424e847b08ee018c21188df0142082c18288ef120e00841978419158e1f742fd81c315fa145c25f84e70a92021c10b845a91bf127403188df0529232e24e88af114e)) (q (ReplayFast.packedGroup 6 0x74c0df8401048501ee027820d02ee04ca027c463009e0ebc19a892915720e143ba404f839a04c4100804f075e05dc038805700861dd405f80af0646021c27184e50a9e1544266854309fa147c09a8463015e0254047892905ca05a403d81ce809f01c40988201039a118c02b83af015e05dc0218323010e13942a8851f09fa138c2a78543099a012c0138095011e24a41728169039e01ec09a80b90006013c085810282d3010c0b4407b829612840ee868900ea01ec01e83148d130c8c441806715c504c61d7817700ae04c44748133910a241a098c32310f624a2038c131025a04cc0388887113e083c3448920913f22c4013868912420a6414a824105360a9c46c4887913e015c24e893500c60cd41808307156a07d4107888712392ad60e68935913e0ebc0388133025a009c3ba891f041e0a6414a824105360a9c46b4071826604c40388689156a2482429c057063e24d448581ff10a524d618f805711be2462344c05704e6242c030820d11d2076c47f893103420814475802d008602bc18f808709ca154425d8b29125901c644f8071123a083c1d78ab9039b0cd42314071875e227c49a849d1572018c19a8301060e01c40fa888a80e312841d78ab900c6127419a8301060a0ab418d83070096009c0518071025a0b9444581cd0d112ae655a891e956f083c2314935926a23a44828ab5841e2bf249ac9091656247a44fc3af04e6227c483892911d3018410681db0046127419a830491ab104c295489f84e604c4442c32d075e015c24e887b00c60cd41808305060e008c442888b80ae221e05782e515c922160fa81fb03b6240a43dc04311ae02ac17288fb040a23a429ec087005a14f243cc937070a22ca3d6c90509bf137c48541ad885e0ec40d681d28eeb22c41d788ae8e4f13cc482820312451ae6043853d89c6153c26680508a5b0e144574529828a2ccc464427184e211c2279c2011601112601782e100a109160218b24835f091423841ad835e06b423842a782262bfa10fc53d125e0c9c499418589c6021a0b4c00500a104e644081fb1209009e04f809d08c6009a045c1a70a55009e0138185011603d607a8207041223ca07ac901040a248a045c0af004e061410f86b902d20274048804301ea240446488db124624dc55a8057010e138c2a784cd0a1a022c48681db03ae06840ee88ed005a062c29581bb023e104c2028935093610aa045c6b91192015c0b48043156a021c27285510a3e13f404f808b0122127413981a7039e077455c8139075e24cc1808305125e0c1c156892705c22b9207ac0af004e061410f86b901ea23fc49088c70892242c1398b110892242c0d386b9118e015c0b4809f0122010c24e808709ca139c2a8854d0a3e14e40e9842f12620c1449682a7055a1064445892488931ae4463805702d2027c04e8091008612740ed802303420c14498832b0a56106449640f5815e009c0c2844901ea13cc0c284a70f5913ce19881690086015c0c2852b0832129c48e4449804e061435c84a7117d090e1218470804f087c01386b902d2010c44f88a51162015c2248b67089e22cc10384f30a5214ae56581c08a5302ac450421f804e061c0c488ab1142087c14e88a8843f009c0c388a5089206244558205013e0274021821f0382104c23388b309e710644564449813a02440d081a703b6229a10fc043004e061c0c488ab0d72227c45288a1015613cc02b820508fe11dc1288169013e027424f851b0a26151c2a784eb0a462d94152821f169e11245b444f380ae08140b4809f013a024424e88790a36145c2a3854d09d614b4043828d04e6229c0ed8023060a22bc1958b6889bf129c48644d1865e2352261c1dd03ad113e04f809d08c5009e013844f0986062446944c3804e2364013838511a9113e22780270d7222d4124820500ae23540b48043015e0c8404384e70a9a145c56c444f804e233219ec2830e4d0a2624e873705161dd207ac4a711e5009e07a818909e6009c47f838511f1009e0c481130156010c14485050a0e15342a584d10a2e13a4294804d0226009c48c83851225009e01480050002009c0558169013e027402181f9067a087c04381c10296113c23184c2867b05a404f808b013a02440fc8219043e021c0e081dd089e01d42318886851305a40558113032e06740c486b90086137c02b82890a4e14ac1e6854d0a8e246426884eb03f2014c19e808689bf0f344634289829606240a6814f079a2464442889b03f208640ee8ab68317010c5b740f582d20a2407a8b6d121e05a414480f5022602ac10284f881eb0a2407a86b9031613cc08980ab117223cc05f84df15fe2cf443d4b7184e60a32144c0f50d72062c279811301562dcc45c88f309be21ec1448b3d829605344468ab703ba010c47888dd03f600b410c804d0a4a149a144c6b9117213cc08980ab02d202740488197167a141c14482730a9623bc29481d703ba086447844df8d7222e402b84f3022602ac0b4809d0122053c0cb8b3d0a0e09cc2a588ef09be075c0ee802900d12cf605f805716e204d2279c29b09e609041488b3d16e709245b987ad16ea00b44714b758d7222fc05f8057022602ac04f80910086127402784cd0a9e12dc00782a7060a247c155891c8f5b027404881a1034e1eb25b9c2e512392dc624e84fd0aa2140c0cc8b5387c6) (ReplayFast.packedGroup 6 0x8345ac813085f3015c4778b0911d90b6e487890311d20be2099c04f00ae010c493412392320e14454400385ca013c23d84770246108c0b4800302ea0eb40e984690266243a0e9c49d1052114c4134133808623c443d8419098d000e091845b024605a409981c700ae010c043847708f6108c17282db000623fc4798901066609cc0e9844885b7071c0b4800311d623ca001c0570086021c272855109fa138c2a784cd009e04ac47680510832000c1d68b5f027505a607a872f15a904ce25080a1012a04ac172812302d2075c0ed81f303ba008c02b8043010e138c2a784cd0a8604cc16d833910a61dd216dc2e5093a0c0c183830f069a11a416d416988ee11ec211851f121904ce47888e11236068c443412381420b940138043066e048c0418177124a23fc48c829505320a6c12081690266242a0b4c0a1012a076c0eb81a103ba2a82091c3370142015c01380430a7a0a64120812311fe24640fc80870fba2352091c123038e05a425bcb3103fe23c20b4c123004e028429e829904820cd402b8043010e139c2a68517096e05a447d44b780ae010c04384e70a9a14e44734123814214f419a809505ca015c021853f03b6007c0d088d5024607e447d88dd005a0144266854f0a6e239a091c09b00ae009c021891511c20aac0168051099a153c25b800f070a0dec05e88a9122e2244091810291ab028404a82e5004e0a5414d853f03ae0774021808709ce153428b8ac110f7009c05082990482025456188f08a7f240c47781f9017e23b229ec33505ca015c02188d505f223cc48788e303f214f217cc443009e015c02184eb10f6021c15584e50262154429f82f91567100421a48d5866a028402b804311022354043493587c22492493c13b00060142492c17502ee248246ac0bf0263139c2a68539025e04c446a891e9247111c56a483b9076021a47ec5510a7d0c06031830091eb0c8c49648ed8086021c271854f099a0144002852a91d7129c48048e7817e04ba46ac17500ae0aac43d489f875a083c0138aec911712740e7c0630609013e0e7804f110b0f1c25641d389ce153429c84e30a9e150c172849d025e106447883db08d2074a429c72f00ae010c44589150f5311a455f472f83fa081c478451f8086240c4778419164d112659787a70f510d46217872e839f02bc0e741ad8a3e06b20e7c49d009e009c573804f004e12740e7831d07c1090e14e877a839f090c100817500ae010c04384e50aa2147c0e78351035a24a21a8c1cf009e0916013849d048a0f82179c04311a9091619b892e83a70f8c1a841cf839e090c100805702ea010c04384e50aa2147c0d688fb01172cbc04541ad84e6080402b81ac839f090c100805702ea010c04384e50aa2147c13981d311f624540d38b39039d074e121820100ae05d4021808709ca154428f84e30a9e150c139804f004e127412282f303a60f840d383371201091624e82e516a60d2a121c04f048612740138ae68487013c122821f10a6013c44284491252013c0ba805711f20ec41048043010e009c24e8ad300c2075c0ed81dd0342139c2a6851709c6153c28682090086239c01681b9038206fc110824288930184104805702ea010c04384e70a9a145c271854f099a009c44588fb165e07040e181a1000a090412481db009a22bc04c84489117015c0218087004e1274155888b15a6018427285510976138c2a7850d099a015c02181d703b6077400a801f03422374016800f009a06e402880bd021608cc17382e1111a23f455988f4911701840218027093a10641f080a103b60684295488780861a22442c20900ae05d4021808709ce153429c890911de241c20c812e90a7013c122821f04fa03d40ba80570086021c271854f099a24bc3bac2e50086014401688ec8d730c8418f892889d707ec10288f0882b010c47c890700c2083458f4245893a009c101c33707c1013e02783cf125a09142758415126e23fc101832f00ae010c0d38689883214aa224c10b020d091602783cf126e24b41978057121623fc1038419015e112449081750d120914496468985ca24b2275c0ad1231112602b80270086018410588ff03b60a6410381a1048206fc28d854709d6021c20ac16b11b10eb656a892285b7010c4978449124d090e20a847082d3010c5624071894e24ca027c49d009e01c40318335060a24b41568925005e0b8402b8043015e0c8423181f5041e24840ba86b880f72c242954071809e24c41d8807100ae010c057831f00f607d4107820d11fe248448581a702ea021c27284e70aa2153428f851703a62b14218824280f701ec231412f863e010c155812e8263010c097c2e505b501ee0278931012a24b415582e500f62484097890b02622bf45814133958a02fc263413185ca013c49882ab063e010c0988931063e02bc02b80430a721534273808703fe23fa097c0270532090405780570086076c47f81a111d600b402884cd0a9e12dc007812f10a501ee027892d05ca0c7c057805702ea01ea098c2db017f104c22f407b808623fc102853d11d5013e027820f03ea028404983af093a01ec48e891f06020c1c445407b809e07d40508093075a0ebc0bb807100ae127403d80bf06020c1c584817700ae010c05783231116022c47c40bf808623ec0578323034e021c29584e509ce15442a6851f0a2e))) (q (q (ReplayFast.packedGroup 6 0xc14181891d01420c7419a8333060e0a240ed8727075a248402c817b0012021a028c00511e6000c002821100a205b44694051800a243c0018211117e127402f80270292031c449810f10fe12fc266854f09c607e402d8043010e0c7419481328013138c2a7854305ca11a41a64005893a01ec0018027000a2b9c122400589d6127403d80630006009c0028913118623e40568b170292031c272400580f613ac017849d00c6009c004814900420014182400989d600bc0018043119222f445c8b35065e02b4028888b055a230417088ed098e00240e0405186660cf2017c003004e010c19a88e9111600841568ab1118222f446188b9117600bc17080ad00a213342a78513168101ee0458339162e01ec0bc88ac80f701ec04580f50672127402f80270292031c43f8b1709f201ec07a808b067204e418f86dd00b6127402f80270292031c05c887f162e010c04384e309ce153c2a684cd09ea10540e281c3161a229417c888c8387016c021808709ce153428b84e30a9e148c0ee8003028a086c222852b0386068c12488a2838b010c454889103a623c209cc49d00be009c0a480c701722c5c27984f68247071445940bf922a240c217891a811701ec07a80bf01160014179408b80f603d405f849d00be009c0a480c70172007c58b887f05b60f8403d80f5017e017c58b887f093a009c0a4801f0172031c16d84b900f603d405f8b1704fe21fc10f808b02461b740ee813884ff016c4578385126104e623b847b0846010c2768ac1157e10643d3827f1075022e05f805f162e21fc24e80270292007c05c80c705b6087c021813909be12f402c808a85b702840ed82da817f087c00188c9118a22e405f816f116902fe20c805b000622f405680430a56068c45b407b817e01ec19c805f162e009c43f849d0292031c27588f905e6139645684e5112d0eae1d5847080f702fc03d8b1705e621fc24e805f004e052406384eb08c6083409c84f991f622bc44c84e58492043c27c42f38006009c24e83e1048904e6155832700b613ac0138b170086021c27184e509ce153c2a8854d099a12ec28b813905e612e625c88a485e7127402f80270292031c05c8b170086069c007802b111209245624139893a017c0138149018e2c5c44788a709fa23ba03dc0bf0006231400188bd004e12741f080031172118c10688bb034e0c9c02d81fb015a010c122807a817f000c0138043093a0254050831d066e02bc12280bf162e052400f80c703b604e41798929115a225c02d802b021e2bda09cc8810272240a27ec10f097d0bce27580af01420bca05fc003066e0914057831d014222f446288c303f602fa27bc04311662434480817904922b4420a44f3893a017c0138149018e02e458b8003028a010c02d832b085e23bc44788a7021e092407f84f70a9613a404380ab119d12f60018245093a017c0138149018e02e458b8043121a24dc20a805916d613dc2a584e9097a021a276cb1710f112f605588da88cf000c2944449914e0a9c46742db863a000c0a2804305b6016404384e70a9a13d420a842f11f622bc0e98898882b010c459889d03a6240216dc31d0142025402182db11de229c02d8249010e2c2c36643398006230a002c0a1012a12740138149003e076c06380b9162e000c0a28339066600140bc88b3115e071621788a6800b13cc057831d0006051402181c5082a016404384e70a9a13d40028043083222cc44e81d3849219da0e2c0af063a028404a804303a624cc47d82db115e071444c4339962e028404a849d004e052400f81db09e6031c05c802105ca02bc18e80030086091419c8303060e11243d68059010e138c2a78543079a0d2a224c003048a13cc0218937121623fc458889b038b01640d38249021e071220ac90d083223ba19ec00316990be6087804c85e7000c19b8245066a0c7405f88c512622c5c29642898006009c24e88bf120a017c14442db8006009c24e88c512120a2658e8148848b05e40be88b1162e231a05fc0bf03a7010c02d84ed025d000e057800282670f844904131867a0a22029c29d0511013e58c891a801723a435c4005897a2402001c00306420c9412288f48007002c0028003009e11ec23b892f0846014a005c00312250016001800512262adc013820f0532090402b8043066e23e449681f902ee237c04387dd120d00160018027093a001449a8003123a000c4898443009e015c021849d03f6021c272855109fa04c413987970276002c09987950802106a099c2f311f104c602b80430006244c0fd808709ce153428b8005120e083423384130829001602b804301420cdc49288f9123a081404384e70a9a145c05f88f900862c5420a4003809e127423d84770262000c56a842300a6074c4788419088e2092001c1310006013c02b804308f611dc07a8423000a021c0ba83ad00a6243a002c47708f6108c07a82e5004e127427184e70a9e1534266851707c204cc029887900960012029c46903a500160138043120221e40288053000a042c58981be8267243c48d84a7123104c60018ab70006009c24e893500060b9402b8027008604c4440808709c61394273854f0aa2153426684fd0a2e04cc13988f311da2b1402984130482042c233809901fa041c455413185b604c427581f911e504c600182e500ae010c04382f911d2) (ReplayFast.packedGroup 6 0xdd624684a486e7016c02c835082af015c02a819302ad0d461fe8438869b082c376433d807a01da18cc43f0631033e1dd80ce8673023c0468462819b03340a040ff82f2092407f405380a603d219ac359070d0cbe1d483e086570fec205431583120c5218ec19900d6136c2814315841e2a6a182c54903310c0e111827485ff08a413b42fd89360e9217cc18515c10bde14d828e85eb149402642b185620abc24342f3844208d216dc6d1037d020605a80808013015400442a7808e14aa146c16d15f101c60b68070851305b45b6404d8086013209ac057026906fe02381be80db0154036413780ae04da09dc057027501a602a806881ff011407f427f80b60bda035c05500d509ce2a6851084e3153427841858a9e0612137c5330a8909462a585068403154410042458aa2143a007c4c9001d090e262800e847f130400742018976003a082c0ab008604120bac27302ea0804146421f80c22a8a031c06305f901e602e8078843b123c11f421b80c60bfa108c0630605076e03081da83ab01840ea41d780c2075a0ecc06103b1080e246837483f712741e141f1893a0f120e9c49d0781040602581008213012c084407780ba01da03ac05d00e9040e0258102839b122c20841c5891a0de20e1c48d06e507062468376819f017c067414380be050a0a0c05f0281051e02f8146824304845ae41af800621c20d6c00310d106860018864832f000c42e4169800621620a4c00310ad0516001884e8273000c42541338006211a097c43b0949048e09080c4820b2d5402640c5818a012c0824107815a12fa05fc04b020d024621f81ee811710fc18a408181020c8c1f384e30a9e14042a1819d042a0d3a043c49b074d020e2a385308017015405381e5006601a2002c00b000a01ee001886c80a7003c39e851a800b016c0958145162e000c23f8477093e218442e884b03f601140bc82a5016a213c002829d0dba07741288ac105ea014a002c05b162e000c42e80b51096213c0228179053a001442380bb021a01ec0c188750652021c27184e70a9e153428084f5033a03fc12083c9026101ee0018b171096011402d849d15ba052c0cb85070a9613a4043831d06520f8443a40058006216442e849d09422d24063884503e22ac40f086b10d6e060c3558431000a21d2038c0bb021a03fa028c061152d002e005804f80062132005c00b004f000c430400b801613ac0ba805708fe11dc24f82a5009e024404e802711f6245449988d7008e0a7405880711262061c12888af169e0924391827308aa111c48484c30439009e027809d0122127c152800b0006009c0c3805103ae213c0ee847f08ee094409883b109d605d402b8083053a02c45a782f5017e10b404588a5035e01ea05fc9010117011c560408388fe11dc12888f112362d9403d863f0502111c398407b82620ec40998b4e80a311fc23b8251093e0a94275807b0106233446788db11420924028408382620ec40ba8057053a02c45a782f50246011404384e90a9614bc041842f085a23bc124808a810705d4480890d04922dc203dc0bf16ae2d8a027c00b09d605d402b849d009e23ec48a88d7053a02c403d807112620f8418e812e80f7245446b829d1266127c152890904e61dec223877c809f127c152800b09d605d402b849d00f6013c0138083119a236c1f0804709a2018405081d703ba02d43d44133885a022e1388722810713ac14e8083120211ec23b84230115020e058829d02ea015c24e808306560f84097c04700c202840eb81dd1581020e14e817500ae12741f0804700c202840eb81dd1575009e0058026809f13ac0ba8057093a23c4027891b094e246404183e081eb011c0e04083808e234403080a103b6244c0d080b30d1101ee24f82a50016020c03d408b88d21f7a041c00310ee2164427842f04e6090a03dc4eb093a02fc478890316ae246c2dc87970ef60a0c0d685510a2a232c489400b80f6018410681d703ba13ac0ba80570006002c42e800310ae213c05a8047053a2b0203dc44f00f5020605a8b4480fb13a4043407b80062164139849d0406127c1fa8003093a2a6443a884f07ce1e42028c27306a100be1ac83b2804f000c43b84a710e90026590806c800b09bc1d540038006001422d8005041e0732001c003000a116c0028027093a083c14a829905360904101849d00be009c0a480b915ba052c58b8009005e0a9c0bd88d8805f22840b888b08007002403e8083000a000c0138043117222f401780611592082c0ed81dd052a0a640d08af4805f000c4628009000a009c23388bb041e0a6412080810a36117c2a384130a7604bc4614009815e00240318027093a00bc0a48021060a028418e833502d20142017c009000a000c45c88bd03f200bc22d400990fe0014013849d001207d414a82990536090403d805f162e2b740a4814b003e02e40ed84b7089101ee0018b2311710026002845b00120c7455b8004801300140048b4300a3127402f8027029202e400f8add02962c5c0028043052a0a640ed829b04822b7c2248059010e138c273854f0a9a140427a819701fe2282004c00504fa000c45e88c511720024195889e8013000c462805b000a009c021808711be139c23388bb0a9a083c28b8b370531001600180270086127400288bf121e084402f814910fe007c0108051123e)) (q (ReplayFast.packedGroup 6 0x12c0b8817b12c90206265834e8007000c1728001009607da001c001000602041f389fe8103256c1f88323009627c44ff8113010214e42ab828d1405020602589f112b6044c1f8817b015e0104183808113a60c3c5078329099a062c5014081809627c44ad811307e205ec19180af0082015401480090102282a0dfc1a3037d0fc650281f91415000e0d681ff06e2049c001849907490dee226841a85af113412ec283095507fe000804b05ae07fc12e837b03ff012c0ff89c685af0b941778513078e012c5408a2f064607e429b83f114ca0f9c2ab828c852f026404b84b3052d09761c2897483ff0df44b841f7870a252a0f0c03312a1069e0da823a834307940d38148800314cc00081a103c20fda0f1c1ff0d9d07860f082e505de2a020f0c2e50a2614dc0f184af03c207dc1778a6483ef07e42ae828c83c7012c1778a2e83c312bc19f860483430004299804b0342271c28989711332068c1fb84b3095e26344d68115016615b40f0829d02d20cfc2e641e18132025c4da825d052d06a60d3800883430b8c190899b03420fda0d3c0fb0abd06864d181a3009625d404c8097008212cc2578991136205b405981f902d226e414b8241037e1b442ae8b2c82d307e40b6804104920a740df8555159505260fc81a303ca002403682d709ba1b4407a40c383f207dc4ce40c183c207944ca407b803a0044246848b059d000e1b8807a8003000c0d4853d00020b74093849b13820dc41d24001835214cc001853d07da0b740938001003a00440a48547133d01ee0b480c28003026c00e807b000203041b880c31116065e5788004818303040d084a4800300041908089009600440b4896f1316126c0b680b30a4a10ec21e8079132e00cc4a2407b809601ec0b4896f131605b4059849b064201040cb89a700b207fc0c284d90a4a026c044801d002210ec21e80790436265c4a289bd03c60c2c03641978132006c0ea843d03d6149402a894482d30dc428b407b8132006c26381db00f605a2060c0190022123c2a2407b832e069c02c83210136025c025801d003202d42638139111601ec558851905560302263c4c7003200441ba80f08a8b12340784197832e216c252453f8936049c1d2453d8006012c4b881a9024e263424d856d0132025c07e85b304ae17444d6829d0a5b0a544da400385d6000a20bc1130ad9000e0d48127035214cc20b853d07da151429685410156000c0258019002203c4077848f0296129428b82e5145629ac0b6853e8a8b000c00e80110a860dc416782cb024e15122a1c2e514c114f62a1853c8a8f0dc416782cb0a8b10ec06145438a5a012c00c801101560b945488a3106e2049c0b680ef029614fc5374541873e15b2097c48b025d14fe182818a8a5b000c025801d002214b41b882cf0596122c21d84a507da14f408982e5146114f61728a668a5b012c172852d1455144e2898a728a6f0bbc53641a9882e06a44ad82ef1422126c2f881a912b60bbc508851b112a284c09983ed0a6e256c02589f1142227fc089853b893615b229cc95b05de284428d801d00220b2c1d08567068615aa0d4c2e5035114de1d0853489e70f0c1f041a992c2254c025894b0136253c28d832101660b641c181a90a7214dc02a805b00ae24e44ae894d077a13ca29cc95303f2255a0d4c1a912a514de0b682a6835306ac0d484708a6b145c2524533882e13dc2f8441787c614a2061c0190022131c07840c183f201045ad84f50402105c06080c308e114c647e85148a5f14bc51b815113b914be0a9814d13b114b60898a608a57012c50d810f13fd14a61a384f70c09149621584131356265c1b2c1a309e909fe155827e86af0d5c1b245238a4624fc0a8897a8a47054c0a6893c8a3f06d420644f7893613da28dc51b05ca0bac506451b92b60b744ac4517803a004420782ce89fb10f425244f78a2e13dc27e89cf05ca2a4a27bc26d0a2e012c2b2826b04be13dc2d880fd1439145e13685108a270b8c17789a08a2314441cc839b0ba514462b483970ac9143e02589cf12ee0dfc4e44507889a12a227ec09b012e0f7a27cc283095913de2e98565032a170a27ac1f9054d0afe18f830904fe0afc29a854089e70c3c278c2ad00c50ebe05e8151026d04ee1d7813a8197032c08443b5825a0ed2276c3fd080d13ae1fd84068637128c18d44e987320faa273c2bd080d139622184aa89c7036411b44df844213420b2c221046d017602e805f02c9134606a8236899306d454f436786aa0e541b344c381be08da20fc41f090d130626184c113f605444ed44c3898628d2263c48f0949131602e805f02c5130e4fa815313ad13060a6814f13a112fe01e8078836306c40d984868653016c1948184897b068c0dc44bb861a129225cc215053d12de030820b014512c60d281e316a10a3e0c0820b051d127e0e5844714f1119e14584ac88ab0d541c8836688930fec204443787460fca218c4b1094910b60638140882b111c255437980ae016c1bc441186b6070a205c05b00b217ec1d585fc8793127425242d180aa01640f4c1b503d10b26164801705a10f1618782d087870d6c10143c186b6070213cc28104f10eee02a805903cd0ede039816687670b140e043b184420a0c12643ad858a07321d5c447086d0de61e583b686ef0d6c0e941e7842a079a0acc0df02b1) (ReplayFast.packedGroup 6 0x24ec4b381e50b2d003e0258001005604e4001800900f6126c4b5896912ce068c00784a48037137413981ba801f02d4190804b12d20fb44bb81f7001e104c2ae84f4801f012c4b4809b01321194146897880130b9420b40018006003c00082e10036150a000c00f0002002408681fe8037006c000400f8002003c00dc10d0013002429d804c801f00240268087001e000c004804d00020b9403d801d0022051400d82cd081e01c200dc2e5003600d44c2401b85ca24fc187898f0556126c05d801b154e0e9200dc05b130e26240fc8987008210ac20980891309003e001832105ca002400080990036019401880a9001e263c1858053062e10fc0ea80631311014e4c380410ace2614029898880c7010406180c10351003e0008003001200c4031800f060e02a41728989130e0194020898503e60682007c063001e000c1728065130a07cc4c481e50b1a0d042c5406381360074186821a801f0134001800905fa0e7c00e809b05ca01d4031800f00060b94000806501a20fd41de852302be15f203ac2e5003a026c445807b061a01c600784a480a7068c0fc806d0292137407c82da801f0fb41c289928013000c026802b00fa0024042800f00f6026c04b8385134a0f7c1d083ed0a69003e00080030056002405d8041001e263c02d82ab05b226144c48035034607e4029400f80fa013405683a10002000c01580090a2e0f8c042807b02160b641c28383001e01c403b805b00ea273203bc0b302da0c8405d8041160e091c27a81ab08e101c6000800300560024059816d0642042c05d8041135e016c03b8b07033a092414f400f8006000405d804d021601f4056801d00220e8416582d3016605b41f1804100fe07e4103810709f6142c0388199037a003c06e80db04ca168a083c00301660c1c1f1832104de11ac1a740ad800602b402680ff893617c2044c1a300a5002603e804d003a004400482cb0742000c04485e1015b0e14294408986820d0c2f6400980fa0c3c026802b00060074008800900aa24fc040855707420b3c16c84250ab1002603e830f060e00ac001800101a2025c00c8089131224fc19080b5001205ec0b9899312f60ef40b38142801300c44c381f9008200240f28984811301f418783070056042c0008003012e010400c816d011225044a180b3010207e403b8385033225240a5852301570ef40a1408982da042c0008031014a020418e40858132025c579800480fb000c015830502d207e40ff80b102da042c020807d0102067403b82690aa901f6015800302d207fc14e829b060a07e4058816d0216000404b801905ba02044d9807d0332052c0a68141130101f60b680410a0a01dc3f1805900ae01c44d3898104820a3a03bc50105aa061203ac3ed0949013600182e5009a0dfc001404d80060b5403a800101a2012c09485531322268c0018077048209244dc816d1346026c04b8041136207e4058807d04a20e1428783df0132025c1f1804c80ef154c0b680bb008201dc58380b1136101de4d181f9136101d6000810d1321013617b819c80570b94001c04d14ae00040268003012e0064015814b00ea050429740758002000c026802b0296012c50d80bb01a214ac5268107099a2bec07f84d5160a07e40568089002201d40ee82a1043100ae0258a1b017603442958a4d020e133457d80ff14b6133c12284ef005603841b18a4d003a004400d82eb0a860b3c5258405034606ec0ee81df043e2942026c001000600ac02580ab023201dc026808502da288451382eb05de02040838a2b145e133c26984d709360914128826f033e0a5c2f883a10ad90a5e0258a21003a004416582cf143e0c1c20281a3069e08540dd404d8006000408c80ab00560134040c3e3010101de00c814b012e000400182eb028205340a58119015602240258041002214bc51c8a15148601dc0b6830f148a016c18f8a41020e07e455e41ad85ea1412040c3e70a5100de0a980a500d5000e000804b12e2034400189c702220df417489c9137600dc040415180620544070408190ce06b4068809b012e12942798516806f012c24b81290ad9000e000804b12e2000c086898c800700dc001854105f900de1c78003074200dc0008003131a02cc025897102da0e8c1f180bb134201041f689c9064602040cc85050fc601c407f8241052d020600184b3009625c40b683e31342000404480110296054c4a38077060e02044d64297852e26d2040c0b303f2020423485d1053a12aa040c0410ab6020201bc0010006263443381ad011200441fa84a5078e145c4dd80370296054c4a38077087e01d201bc001006e02cc025897102da000c1f180bb0332141413880e106aa0e1a18ec15306390a9e24081c080070004001826d131a14cc1f385f08007012c4b88511138e0e9c27b898d021a0f9c2b44001800600020ffc98b05ba2632000c51b03fe049c000808682d30b744d54001854e00040b4898d00960e144b2416987e20a9c0008499009625c41e38099012e0fd42598323016626644d681a302d214b224cc00100060a9c1c2841780960b744b743f1854e000c4d0830585ba267a153c2eb054d0a261248288809b0c14026406d83ca01b2153c2e5000607fc1538a608653104c21542a789362834093804b082e28aa146c1f908321564153400383fe000c1b8853e83ef)))) (q (q (q (ReplayFast.packedGroup 6 0xc4052819b0a062bac26d806b060e0c2c4b9833309e20ea41de83af12c50216052806700ca059c014803106c60f8c14d82b10086032c259819f0a0a140c13884db01c2022403580b907ea2d844b1830b010a25ca038c0cb09660a6c1f18363073e096c1f98071017e258c4ba816b017a046c0ce404387c60a6c05280290062019c08c81ad033d00a605280cb00ce12cc14d83e307ee0e7c0a780f7005204140cd850309b601ac0148105014a0a6c1f1819b0a06136c034833b008504160b5816d09f60324285404383ba0c1c014804309660fd4052805505360f8c0cd85030a022bac0c281f5020a143c0648b6109f6007c05c813503aa04dc0e4840f075204ca082c29b020903de03380cb09660fdc1cf814f07ea0f8c0a980f71295054e4ad83210092029402a829b01922d8427d801f017205ac0cd85030a022bac26d8185026a054c0f0806882a707d40ee81c909ed03de0528067019612cc1fb839f029e0fd414d83e302da066c28184db01ee054c03281670686182a07bc29b014a05b40cd850315d603dc0c383070616257419984f107520ef409b84fa830f140c26d815383c201aa0a7c06502ce1a2a099c33309e101c61f98071040504a625982a4809f020402740cb89660e841f98129040609640c380ca80cf12cc1fa83f7078e0e7c03387ff05fa2002033c48d09660fdc1b8813307ea054c0a7814b09f6060c033843d087e0c42033c4b307ee0dc41cf83a105660fc403382c50cea13b433c43f1829e054c27d80c90a1e252c12b895107e207944ab413382a604cc1ee40678cc6019c30b450f8226142e17289f086230504009831089f727dc172894c89ef07544aa44f58306050205fc187017d137626e84cf12ad0fc61f88616856302ec158440f86162822188c021059908c6011802104610ac60b6810d02a600c40cec40f033908c611882b0861b12bc1fb410386220c32064c0c9020513ce25181ee8607071c1814323816a0c8c560423f855200e411f44ef817a05ac09b44dd8232044c4f744d98452093218cc07306310eb625983f4814f10ec1d6406d814e01b221bc4af086d135e0228b0689ab0e8410144d184461342269c2810955133e08c810d12d5132e140862481e300fc078440f95ae03820efc1df053d09de140827682ff04fc207410382fe040a080c17f01920402263c1cb04f512f625e8a0112be044c4f944bd893225d408c8a1c8933043408789908417082c0ed445f88be1a92238c023003e12741498ac7013e1176445800486c30a0415041fb86c204fc0fd832b865607c20fdc1d303f6086c09f8a9c827b04f40fd443188621172233c2810e49119653e8a6903be29d222fc6e503961c7a117c22d045e009222ec77f05161cfa220c281095910c614182810e65105e14080ce881f0d840fd44098db20a2c36f4395881e0e54204440f8cce0e6c3f744098726196a1f8c0fd0d510fbe4b782e514550fae25983f687d31b540da872087cf0f1c1f7437b85b20fec1bd43df884e1d7a1e5c2c103810b4e09582d287070a0c3ad437f836a08d611a846d08110df61fe843482cb03640b2436982c2058c01d80f086cf111c12e432b8666086a18fc19505450c760008564862f1004222843481cf039c0e1431187ca0fa452f430d94ba0f9c5454305808a2c3a17ec44709510bde22382d485eb077c23542db888e0a3216ac3cf09510b4e068816085a3085423542cb836a11220c7c3cd031d08461568210857f113414640e78382039c1d342ab86b6070c1e182ad007e0b3214bc0d102c90a56141829e851f0af4054428d879a12a213ac1b5065509ce0da82f284a3037c054c0a906d109261e683ea848f08841ac8470843f108c21542078922108a0ffc3cf095907de24683c883d700042ef41cf8002170a0dec0010bb106ae00f802103b602840e74177813a027c0bb41818416060414a41a981a207420d0c28104e9003e244800e83330f3c233417b825a09ea0bbc1db0046073a0b4c3fb0005057e40c844d1029054622384530ff505262238453102d050e0c983ea82770f2c2564107891210c207fc2810f4903e61408b4a809b01343fe40dd88da08da06dc69f01be2072067c44d0955030e000859c81832a7c3d740ad800215ca055c281167502a62378236812f0aa415f4089817a0542036c03300d9021e0bb813a805b00b425e4085830602aa01bc031006d01d602b805b118a230c02c88bb117223a4464847b08ee01d2040c49d028e008456d809f039e060400240718306033a00ac31103d601c403c8015002e0754050821a80ff015c02c827a80e3023404781d50046086a031c07f0bfe018c03f807080eb1064211840a80e301d404083070882016c02c8439080201c2040c43d06e617d203fc06300ee01d41a185da80eb016c02c8075087601f62f183ab0bc901d603a85f50be601de02d8059075501d61688077087e01d203dc0d906cd01de1b9859080eb0dcc2f1406380c6167c1a185aa80e3109420540638b4210ec2d483730b4d014e1e7802e809b113422387f880830d6c0fd4035830610b2015c0c915d1002622e80a108bd000e110847080030024000800305ca012c1718974801f12bc252400980960004001800905ca2592004c009010203fa004c04b0002000c00e8011001200ac24d896b001e103c1668313087e) (ReplayFast.packedGroup 6 0x5c00f8291012610c4013801106da02542218135089e0ce411680cd0086000419e82a503da130412786830d32032433e400181ca01840004095843a11e424184228127099c13283a5002d007e00b826304ce09941d28371003b0a440e784310579005e131826704ca005c00e801f08620c2200fc413039e10c414880950566086400f82cf007a0e545388a7d14d2001c4f2401784c6099c132823d002e073c148848f0862009c04a836f026a057c170406180c20244049415f86160e6c079c679088e19ea00bc1cf002e0e540af40ef81de03ca0afc29108620b1a08bc653022e195200bc0170041025604a82df0599025654189b305ce2a12049c093012a057a10cc24f09da0862176c3a5072a0b8216fc2ed05be26d2184c2c9039e0a4418483a5072a2a120afc46300c20a4430185990b821824218849e829305240af430b85c60bbc4e5430986120c2c409430f84c60c3a188c425001612aa187c00b086212aa185c2b705762022184c2b90576200a182c3cd10610bee07e877085d32a2453a842f15190b864dc82e5150d0b1e16389b8859b26e41708a8684331a6441187a504321da2127c24f0edd083e094820f08b50b1e1758a84857b0b1c17582bc858f26cc1728a8285830bac1728a7e857b0b744da424f8d3a1ebc10c882a82a30fbc17582dd12e101360a8804c81df2a5440583411069008601f82ce802f008400b80ee841f083c12742b593560b744d640078346001c04142b188760dd2155c8330ffe0d1c42042a783120fd2152c35b054a0ab40f8414d815605340e8409985720262152c35b0656010211fc5ef0437055c2bc4001890a0002009c021002503961ae83ca813f016c11f4035806a086c04f842d01c9067e15d82b90cb9009624283cb000308b4012819f000109fe10a8b4684e318b4141864884df00d41e1424f889e0a62123c12b098d03ae21e83dc81cb0104199803586b600d2012c0eb01ca0092118c359079e0ed2117c3d7075904ee145813a83d722141f941cf90021d343c5828b082a1ffa065c0cb0e6a032c1458772836306c40ec41c184620b320dec2ab06ed0006000822e836f000425b40a38002028a012c0010049045e15e865081e720043f683450fe9030e16586e6815b072c21a409b85a62cea04cc2bd0f69025e16081c2800307ac1358000809709f444240118022087200ec24f043900664c48a17022e2962008c48503810006000849b03d5000600080110bae109c2ef401181e6104c137800101360264025801d002207ac18e85d504ce097c1fd85dd018616c422481b5036e162413880fd003206740de846104360b342228a33145a091c04b4019818609bc18e81cf0096006400880ac84e3030c1378165063903ce21481ea815b02b407680d501e612f2137c00104da177a0cec0730339093e2428202849b015c182420d8cf61ec410687e6848b20d41c8881c8307060c1998ab10042222a113c0690902029a112c25f0d0108660968b3e822b04544a540f3831a04744a740d78042005c079406d843201b406b80d50e050866333860d01be188a109c28305021b5a0c2c1850cf5084611184e2841b06341b0414d829a0d820fdc19306c102e61ac83cf070d007e17d80b88027007c0094179864e09fa009c01303f504460888498808b01140bc822a82eb00f4156830f059904ce0ba82e3026505d60ba82e905de26ea0bac175151d0806109845108d507961458b4a83ab1bec38e81d5068e1c3a0eac71f084e07541e3871d0a0e1c5a0f0c403014d07561fa84af0e3d072614081fe8377122c27e41b981fa1362019c43f06e9002e005883f08a62102005c447089a20f2003c1a3008e079401980550a2a001c26d82450402002c05b81b8828f06541e684e8828305040a3818303a506b60e58316827b0f6409e4023804607620cfc2c70381067621f81f283372b3418484ec830f008400b80ec830b1a7c06a872082eb04cc17589c682d70fe4053415385660bc418c414f861e0842070c0e105060a2c3194137861e12fa09ac421083d04ce16e82e5137d03fe07f87da80bf017c14182810e59047e39c828b0eed047608b811d023e27b2082c7cb0d0a037c37840bb8176135a07bc03d091612341e240e18996189a069c28105061ca2065c28308cd03260e5837c817b0b1415380a6817300841af81f109ea074a05bc22701a608da035c44700d5029617288e4811302d410c40858346020e0fc80f480e31a5c06f880c80db1a3406c867e80d70a2c255403583e200d40e94069858a070a033c225046d01962238434801b0cdc55b400783ca0034003851509b6091403681bb07fe0ad4203405f8ef20a2c39d4043841a076a01bc24d08de0e2a00dc03303ca006c03640318062047c0898a28806325ac08a89b0805300a4259837107ed00a60148085014a019c032816700620d8c1f1829b0562010c03880cb00aa12341d68037019202fc5b0801f00be05ac0cd85030a12140457584db010613bc035806907520c1c0ee81330482093c02a830b138a26dc1908175011215ec0c2408983ea08140ea899c80bf260c0248321049e25fc4be816f040a164a01bc0a500ca12cc14d83e3027225c4190808902de05ac4b6896300be02dc26780b912e60c2c01b84e104de0d2c1a7800108d20c544bc40b989760ccc1de84f08113)) (q (ReplayFast.packedGroup 6 0x15c02a805b0ac2063402c405b80a2003c13382610b02109c16b840a80b303540aa405180a2099c02a8059077607a4137405180020eec2d5401580c200542b8800f0ade0eec2bc400f84ce0054040800f00a2016c0398077020e17aa039c34502ae15d202dc0510bfe01cc1338075002a020402d805906a206ec2fa4075895e17ba039c01504350146030820a801f018402d8059001e172c1d585ce801f099c00a8081087e003c02880770aee055c2f54051847e005600a860104ca0056030807304be005403e805b0522014403a85830b5a0a0c2de821514f501d60d5805180ae01d200ac05700a2005403ac5b5167e16ba00ac015078e01440d584f90b59014600a83c700fa000403f807500a101fe2da807f0b3501d60ed81ab0b7a085418f82610ac5018e1e38440802b076c02c801500ea294c03185b5032a158c13082910b5a0a0c53b406380ea0054220825f00b20a442d7828b14ed01462c284410b050056031807d0912015436e80510302075c0bb809d027e0efc0d88493092204242058015030608b425389df0832278a00ac07d03ae07640d9808d00b6016400a815d026e08740e681e706a2065a031c07d00c6014403e806300ae07640d98207081601d45248a3b0832291a03ac3cd03b5018e02b8059147e09dc244800100ea018a13bc1db07ca125451e406380c61292116c9e9070a275203ec19d00f9065e02b80590b7609ec0ea407d841601f40cb420b80ae01642da827b0002166a0edc5c7032f015c02c81968357015c02c8278832f09e4104407d80fa015c02c83450b9e09e42de407d80b6016403e4073845a01cc083418393c227ac20c89e682ef05dc0d5829280e7016c02a8059093a01d4039887d032e220a039c07508e2127403981830416076c00280a10601060e03a8b1700b6016445389091636060c485422d895e016c02c810700ea1b74484818307e9041e0008106843b0764116821c83cf015402c858f0b92079c2fa426f885217d20cbc1ab032d0206040807480c309ac030410780c6003a030c2770bf2122c137810700ae016c03085e906b20ee213bc3730c01041e13b810700020de42d2807f0b6d09de08385e706b2015c02d83b8820f041c133426f8002018a133c60104cb01dc30341078002018c24e810683db01b411b40c9819207b2062c10b01fa0b641cd8a2f018a284212dc70909a219b212cc0010e41094e0008218849f28b44e1811314c503e650c898b021e27f2054c0d90151017607c83cd095a12a40f28281088e017421380f30ede09643f240f981f20afc09a83cd09520794223876b04b614720e2c0010e01069e32184270c7a19040d382bf0411069e0d382530c75069e132800103d60904321824f036a069c20680d105660aec31c839f0389093e127864284cb090431b83430c81094e2148642849f093c135825f0521093e12784af091209ac12f844b01c2009a127c2410c2a109c1bd8612849b10a41174249860607ba120c6570cb609ac322811d088e12ac140863484530a0c14a82a1042e08a20cbc49d032d0836106869e847b0364147422f8fee08bc13587b6845f000437b87830446053413b81d105a61a1a114c22104ba13e4179824b066205c41b242198e2610a437a82190e1a1c2c1bd87108433109c38942098f4610a43d184270f3a1e043d0837b0f3d061e14087e681af061c1d080d683e70bc421941eb8c46109c12f86190c3e188413582d70c3506fe1f38506836f1874179862882df000437e41218d660a0435e40bb888e0482059c3cd06aa0e441248aad095212b40b780b3064a082405d838881db062414c40eb891603aa01dc03b018e0574076412187fa04820d4c53102f1067e0eb80a108b905ce1408414829f10f423e847708f611fc24e8425001205cc22d8005029e07ca0cbc177156104d609a87aa831f06a41db4135831e04d43f0828101361a6c09a814d0fc104d609a800b032d04d609a8128832f0c1425440dd81ba10d20c7c0010e3505ce24581cd0942121a078c37101e1057e12080fd0936057c09189c714ca0464508415f893628ba0a9c3a907b504f60c481b6823b200408e813d16961fca09ec4af023a07ac3c4825f0e9608a408e83a31552196208ec25f0e960a0c13587bc82371efc140878a8093012402d8327165904560fc81be822312f408e81150222046c4b24115823a04544a740ff81fe07fa066c0cd071904d60058ad4825b1a7406f881a824313b40a984328137026c0e8402b824200ac0b0411f874a0faa008c35b002100d61d08034809f04b402741178cc2199415b865481d3067c08b409786ba025a069c4a3054d03360b9824c80231314117801081930d340b1409581422aba01ac26f0786104415680348127032c16c805e80c312cc1e4405d8732063a021c3931559009616082b4804713744fc8989021e285a010c3fb0839007e22682d08003094c000401d81a6047a00bc3830f9900060008267061d00062128000802304f4051400184ce10ac000821d08f2098c1338431090613942114001802e004400080e9033a0b2200bc011000209941338263002e017410e8479090600740128167097e0ce4211401d839e0a4421882ec802f123c11e80e900420abc1568197026a0e941ca8291004610c417484650da500461318267003900061338263091e) (ReplayFast.packedGroup 6 0x11a40dc8770804b007c127802502a211a417d409d84d209ac08f406b80d60274007829b01fd02c626880508087010c00f409d8f4a027434c8001029a1c5204ec0b50f4a030c3ed8281095a0f541e980c30fb60a041f180010e2a052c2fb82a1053e12ac05881fd013a042c59d83c702fe0004095804106d1030e06280b5816a20ba035c0c30ed220dc41c806b0f49031641b8839124604a2061c2570fb502d641c82db106d029621f807281071dbc14587ae80eb04cc00f4007800e112a039c00707b9011659d8208804f26a452a811314490056003801507b9003e0228429004e003c3e98027001e1f3c0228073084e1f42039c37b003d009e1358044801f0004007804500e6003c38380cf001e0a043714017888e0752007c00f0006020a007c045001e09840078761008a0f7c00b82bf0eb5005e0228437084e0f1c3b085070ebd003e041837f008a097c01380a5001e0a6c3ad801700e902960a3800e804f009c05286c50d8e033c14086ae804f009c12f8044804f001c02284af053602d422581310522009a05ac01f016a0a0c06140b5803e02d4061c76106861d3a05ac00f00eb0884554400f808a01d4007837f0c21003e00780b5033a197a05ac0490cd5020e041800f0f2602be140809a814b109c022408388520112040c2b9003d0116416804500922012022c82d001e0114411819d01060b0c21d882b088e1b243cd81cb010210940048ad5033e2432040c01f000e111c04083dd09a61f52041c82b088e003c0ce86c901060fe4056879a81070114411843b039902061a3881e808b003c04080bb1055008615b801e801f003c0108695008a05343cd400f84da003a022c001001e1c2413080ae8043020c00086e900421f52007c0450cd60004041804503d6191c052800f0c55029602280a504be013a059c2bb003d011600f80b3016a011400080b30e1102d634a80b381660e6c213869105b2057c11240b3893602cc213825f01aa10a405a84df0ebe0dec3b040b58eba03144104021884e020c3e885c50852097c3e987cf0e6e09cc010401b8036056a059c25f000202be36d80830dd21c1c21382d70e0900c605880308007000c08440a5814a02bc3cc80830fa607ec34940af813202960008219010608243e6814d0d1d020e135808281330d1c00f408384d21e6c34a800104b50206000870906fe1b22024c343003d0116268879a801b0b8c00f4007803e020424584730912123404c8855016a07e4052886305920c1c428842b0346104c04180070a2a1b44567884311fa03dc43380b310d60c84171804902f221bc1e88873074a0034092885f008a2122052c09905ba219a04cc2e511ee020424584890856029420982e505de02bc0428aef099a062c0858489091a0e94495408190b6007c172891080fb0bac00f404d85ca007a01fc7b1088e1eba00fc001022a09ac09b801f0f72013400f803f0f0a0a0403e82490d7d01f608a824d0992013600f81370df1007e08d8413023a013400f81c7156601f200fc01f007e07ba03ec7bb082e1e1a00fc12f045e030c2c3801f0102000c08e8099089a11ac0678201042e041c1438acf00f9000e1fd800307620e0427c40c3845e0b2c00fc08100021a8400f811c8103045413580c28043113425584a902fa008423582050101030e35a812f045e0004061409987f6113420d832d0a0d00fe04c811d087a00fc00081d5088e10fc379819b045d026608d803f00021b9c37086a1050212e408e403f827e00fc08d8099023a00fc0658115084e1afc20b86ac81970b440da8a9f088e1e1a04cc37f0d6900fe21f811d007e02643f583450fe1026601f811d087e026416d87e881330474223819a807f045412f811d087e046c01f87410fd60d9c3d9403f822a04740a7803f071e0e7c1d1824102360454065836701d60264552403f807e09b408a403f8482046c01f80cb02ae055404c4157823604540aa80a901d50556007811c819708f43a1403f822a128408e8405029e10fc119848900a6032c3a283c3037a104401f83c70382141c248874681970884120811b01962aa20a7c11d02361d2400787ba827f04bc1174137884e0452097c4290229046e1358115822a05ba007c2d7001d0456097868b022a1e2c08d809a825f1e2c08a814d0f7d045612b81ce8213097427c83310506088414f82a105e6092c058817100fd03ce3e580eb81d6109c3e340eb8f9603ac07987b4820f11341fd8449022a1072079c37b0f9103ae21487c4818f053c07540b388ea122c10f400f801e08a2053c00f0165027600782f8808b003c0224081801e0c8a03fc00f06c901f6007822a80ef003c1214031801e2afa00cc031003101d6214866880e7109c382406183a21ec202dc69f088e1a72028c0f3009e0a34337404f809e198c33d83430481013e00081eb009e067430b805100c219d2028c0510c9e12cc245812f08760f2423d866d014e073433382b300b60d5a027c643009e00040e881ea809f1834028864f096600040f580d100da02f433a81a70992185c21f803303ee013c33640618992069a02dc38f07d501660d6805480af088c0f6405180a2190a02ac4250269014600081eb00a2053430640518502000404d81ea802b0c4c0b18167018e03c2007c0610416003c0288015000215fa00ac051001e16540288015001e))) (q (q (ReplayFast.packedGroup 6 0x3c002402180fe00e2007c017001e007e17b8034800b00e400880010116001400b806b0056009401a82f1159a00fc00f805a800b0044002806b000200cc0158021038500ce00b80430046005c01c83c70116003c02180d3018e00cc0e380908087002c34282310efd00ce01c801700d6022c00a803306b202e4555806f000612b414280cc8067002c342817b0efd003e0058011017e03440304005800a00e400883ed0065001600b8011002a02940218005123a025c072800f0466035a021c00b012a06241974005800a0ccc22e40398002002c07480550d4a002c35e80170cfa053435940178072010c0008016808701fc01cc04b0072010c14080c50109012e01c86b300861ec401f82d08073063c01c806a8087002c3bf806b0086132435e40438016013a020c0430f1900e63d880bb006900a625683c7079e004a011c0ad0d3d007e0088223046e034406a809a802b007c014400f8016000405086f08017012c12b800f001600540cc8762802b026409d8770801f019c3d8400b84ae002c0008011002a00e40778035002e022400782b3058a008a007c011006a00ac01381c301a20e9c11c80e3001e0784178806b159a06d40204039802200ac07382b301de0b140144015801601cc12b8039002a010e04080828073029400880330002022c008802b006a0ff427981c706fa10e401f82f1019609ea010c2b301050056403875303ca1e32005c00b006a04d400a840100220f3c1e381f30049005600584a88023008400080110e06014404e80118022005401c8209011a11543c740158042005401c80430f1d014600a80428073088c01c82370022008400a807080730044119805702160044053803900ba1a32008c03900420144008806700a2063c0288021002203ba028c021009600d403e803900a20164075407d8072019e04c820880a30144010804b00d606d435986c300ce1b2a03bc3e9153d00e640e87b1007220d4000872100cf08440534039800200843d8807d0e4100860108039103a096406d804280a308d4035403980a200e40008021020a010a01cc02100a200e400080c8807300d4056844701be08ec2558281050a16fc2618251016e019c06e846d007210cc154809f00ee13fc29084b102b2021c25440d3842e064415140ad806a05cc34140518f1e000407980210d1a053438140218002008405680510dfe02bc3c640ad80a21f0c010c049004101460008051015a063c04540ad806a014401080d301e202b41fe8072815b01440108447015903c601a81ad0269034e090808480a300840ce86b3007e0b443bf402184b21f9c40e87b1030e03c4405821103a20144069802081e31ec4111818f03422a7c0ef86d4814f079405340ed81da0822007c141001d008640e824500422a92076c1930d0503ae36a80990d9503a606486f081a700543f380d102c204ac3d8818705fe1dc405582550e410316264806a817f1ec4106818709aa07fc01540a38d3e1f9c0a687b0811b1a0c06f878e810b0104255407f8002022a025c04b075901f600a81d08097012c094406d8146045a00ac26b0002005403e826900d901f612b807c80f301e4390407d81a209a40b0826b00a204040888015074901e602486fe802b12cc00a83f4807b111c4054029806a008e276806a802b09a400a8257017d0056068826904d6014400a802301f201f400f898c80470464086896f003e25c200ac0d1096609a4135805107ee00040118167002a05140868138802b00f4008801500f204a4046825701d9008e13580d104d201440008185018e03140148085021e03ec4c680b5130a261c03f8022810b25940268a1a805309ac1348051023204344b880b5026a109413580d104d2014400080b5021a0464014893b030a01240ba896712d225cc011808508d20b540d440cb8256003a058c02b0405023e1e680b10285005e00b808e804b00ac01240c981161a94390801705a1007e16e801e818f0cfc00f40c58692007a061c39d003d0306177801e816b0b6400f40b1872e007a007c1f1001d029624e800e81471014074408b8e42007c00b80a300d600d456682f1068613b437f82b30115028e00b809d018e1bc425580a185021b9204ec21901321c82047c45f006a027401a845f084a023a04ec017156604d204dc4d500a1023e1be806a8113088c1108732808b011410c408389da00d2027c18f0efd00d600081d5006a013c34e4035806a1f940a687ae80e71094035404f806a1f943d78281009d01561bf806a806b1ebc01a800f00aa08c434e4035806a0154000808f03a900d601a805580aa0044155403590821ebc34e80890d3a01543d7849d014a00d4131807280ab00040ea86d300aa01ac0da80c080ab210412b8083019e0152047c12d03a21eba044c05d106501ce05881d480df0e6c00f404f81361eba020c6d5088e1b4a00bc0170e4100ae1ad800e804f0f04007402583a6003a009c041001d0046063809d025209f400980a1011e00440ff800e8027095c094801300de0322009c01f04d6095c035819d025209f4134804f098a009415c802b03ba083c55b8073075a034c09e80a307c207d40098329004d00963c681b90ea5004e0ce8013000209a41f580f104d6095c027812900560092013c29b0046022429386d1016a009c0f18a4f140e043451140b5807e) (ReplayFast.packedGroup 5 0x1d52004c00f001a002c00481c50046030c0f54009804e006400b800f004200ec53e8009001a1a8c10a8718801b005c010800c8013005c0108027007629c453481a314fa07e44dc800f03ba00b42868aef01ea00c40048a8c8033006c10c8041005e009c00781bf0065005633980030069003601884aa8017005c013800b00760032005c00b0162048c00a400b80160f8c0a9804c801700a4005801c802b008c0078043009200540378019006e2994517828914e500a60058253007608cc44280270052002c0958103008900c600b803108a611343b64037816a01bc4e34031800200dc018844d005d00de0188001004607ac14180fd00de02d401b403188ae113422c8057009e0a0c029804700620ec2027c05502d2009c1a9804f00aa1134059805b0186016202dc36b01b20166011803480af09cc02ac44d00aa004401c4031854200c414f405584421134008802305062aa4339403182da00c2029c2210495014627582b300e9013e01f8297040501361e7804e801b0134060800d136901364dc804d150d013e02789c9001a273a027c0c1009a2a4a00ac0150125012e00a8270803b005400e4049802a017a021c01501c1001624b8004808312bc002403f802a03ca01ec0150f8100ee00a8290807300543ec4035802a1932019c0150dd500be00a86ee80570054325402789360012012c0150d75008e1368004804300541098408803f001c036401b802a0264377401784be001200ac26b0009004e05984ea802310a4002400f884e0012005c005073e0c34002c0010026022c0058005080a004401a800f060e067405e80a301a2111c11d80dd03a211ac0d2877f0d06105414e801a801f002c0078023000a0a0418840138002002c00a80130f861f9c35e800500220b14378801f004e05ac01a80d100ca111c17a823a802700d400a800b0d7a1f9c00886f105fa014c1e38013048e1dfa00ac017004601e400a80ab002204ac0318012802f0054052800500220b1401583b300d20ac400b83a106360fb401d8012802f002c25a4015802a0f3c16a8035005e00f200ac005084a00440028135016a089c1c780b8800b000400a800500f1005600b8015000a008401286c104fe202a012c06b009201da010c00500d61acc3c680810a3d005e002808b002e0084011c78d00921ec2010c08b015e005200bc01500460054002806b029a010200ac00b000a003e3e180490fcd001600b8021001e00141408682800b003c01080050502023c104400f800a003c1e7801500161f5c19a4021802e003c002804305420724076400f802200ac002806b006a13b415980270386049c1d340058042)) (q (ReplayFast.packedGroup 3 0x2c00880170012009c002800d035e004c00a87670eb20fec05984e704ea1d4400386a6802b004c013800d035e00140088009002a006401c8273000e009200ac00b001200540098011003601ec408401b8016004c1fd8019007e139c01e40198062097200ac0150027006c00c80128037002c00c8027001a06bc0028011002e008c00481b70cca06d4275801f0c1d00660138051001200c40088019002e105c12e872a8033002c03d803e801b00340618015001a030c009c011002e008c009804b019d005600880170046002400a8630801b002c00b8413007e00343ac814904b90036005803f004e004400b805105ae) (q (ReplayFast.packedGroup 1 0x4c33881650ec9004e0118009000a02cc00980a90c5d004e00380030011002e0058756801b002c4074007801600fc0028009001e008c03d802a800b) (ReplayFast.packedGroup 0 0x4008800f0026001400680070012005c001800a8027005c0118009000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17604 : (runProg 6 (evenMask 217) (s17604,get4 s17604 0) p17604).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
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
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  intro h28 h30 h40 h43 h46 h54 h58 h61 h63 h64 h80 h84 h92 h93 h94 h99 h100 h104 h107 h110 h116 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u83 := (R u116 (R u92 (R u84 Z1005 84) 92) 116)
  have u82 := (R u116 (R u92 (R u84 Z1011 84) 92) 116)
  have u88 := (R u116 (R u92 (R u84 Z1014 84) 92) 116)
  have u68 := (R u116 (R u92 (R u84 Z1016 84) 92) 116)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u63 (R u57 (R u43 Z3030 43) 57) 63)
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
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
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
  have u60 := (R (R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) u64 64) u188 188)
  have good : Claims4 f s17604 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z5705 u60 60) u100 100) u120 120),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u7 Z1143 7),(R Z7078 u80 80),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u57 Z2518 57),(R (R Z4715 u60 60) u117 117)⟩,⟨⟨(R u7 Z311 7),Z6068,(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R u63 Z1557 63),(R (R Z7714 u88 88) u99 99),(R u63 Z1557 63),(R u63 Z1557 63)⟩,(R u121 Z2961 121),Z4958⟩,⟨⟨Z540,(R Z6448 u83 83),Z540,Z540⟩,(R Z1921 u117 117),Z3469,Z5377⟩,⟨⟨(R u71 Z745 71),(R Z6771 u68 68),(R u71 Z745 71),(R u71 Z745 71)⟩,(R u43 Z2202 43),Z4195,(R (R Z5525 u93 93) u100 100)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5823,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u57 Z1239 57),(R (R Z7220 u83 83) u99 99),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u116 Z2644 116),(R Z4796 u120 120)⟩,⟨⟨(R u71 Z332 71),(R Z6176 u80 80),(R u71 Z332 71),(R u71 Z332 71)⟩,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u126 Z3197 126),(R Z5196 u100 100)⟩,⟨⟨(R u92 Z575 92),Z6592,(R u92 Z575 92),(R u92 Z575 92)⟩,(R u40 (R u7 Z1984 7) 40),Z3524,(R (R Z5415 u60 60) u120 120)⟩,⟨⟨Z811,(R (R (R Z6811 u68 68) u83 83) u99 99),Z811,Z811⟩,Z2281,Z4271,(R (R Z5569 u93 93) u120 120)⟩⟩,⟨⟨⟨Z88,(R (R (R Z5869 u60 60) u117 117) u120 120),Z88,Z88⟩,⟨Z1341,(R (R Z7346 u88 88) u99 99),Z1341,Z1341⟩,(R (R Z2821 u117 117) u120 120),(R (R Z4823 u93 93) u120 120)⟩,⟨⟨(R u1 Z401 1),Z6264,(R u1 Z401 1),(R u1 Z401 1)⟩,Z1743,Z3323,(R Z5266 u60 60)⟩,⟨⟨(R Z646 u93 93),(R (R Z6718 u68 68) u83 83),(R Z646 u93 93),(R Z646 u93 93)⟩,(R u40 Z2041 40),Z3665,(R Z5443 u100 100)⟩,⟨⟨(R Z940 u20 20),(R Z6860 u68 68),(R Z940 u20 20),(R Z940 u20 20)⟩,(R Z2342 u110 110),(R (R Z4416 u60 60) u93 93),(R Z5605 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5996 u68 68),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u92 Z1430 92),(R (R Z7461 u80 80) u99 99),(R u92 Z1430 92),(R u92 Z1430 92)⟩,(R (R Z2874 u117 117) u120 120),Z4853⟩,⟨⟨Z462,(R (R Z6360 u82 82) u88 88),Z462,Z462⟩,Z1822,Z3380,(R (R Z5328 u93 93) u100 100)⟩,⟨⟨(R (R (R Z701 u80 80) u94 94) u110 110),(R Z6745 u68 68),(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z701 u80 80) u94 94) u110 110)⟩,(R u121 Z2128 121),Z3983,(R Z5485 u120 120)⟩,⟨⟨Z1079,(R Z6968 u83 83),Z1079,Z1079⟩,(R (R Z2453 u107 107) u127 127),Z4526,(R Z5645 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5741 u60 60),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u7 Z1149 7),Z7112,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R Z4724 u60 60) u120 120)⟩,⟨⟨(R u71 Z319 71),Z6104,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1564,Z7783,Z1564,Z1564⟩,(R u126 (R u121 Z2992 121) 126),(R (R Z4998 u100 100) u117 117)⟩,⟨⟨(R Z545 u107 107),Z6472,(R Z545 u107 107),(R Z545 u107 107)⟩,(R u40 Z1925 40),Z3473,(R Z5395 u60 60)⟩,⟨⟨(R u71 Z751 71),(R (R (R Z6782 u68 68) u80 80) u88 88),(R u71 Z751 71),(R u71 Z751 71)⟩,(R (R (R u43 Z2212 43) u59 59) u171 171),(R Z4206 u100 100),(R (R (R Z5529 u93 93) u100 100) u120 120)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5832 u117 117) u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u57 Z1248 57),(R Z7244 u88 88),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u116 (R u84 Z2707 84) 116),Z4803⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R Z6192 u88 88),(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,(R u1 Z1666 1),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R Z5220 u60 60)⟩,⟨⟨(R (R Z594 u68 68) u80 80),(R Z6632 u99 99),(R (R Z594 u68 68) u80 80),(R (R Z594 u68 68) u80 80)⟩,(R u7 Z1992 7),Z3548,(R Z5424 u93 93)⟩,⟨⟨(R u1 Z825 1),(R Z6828 u68 68),(R u1 Z825 1),(R u1 Z825 1)⟩,Z2295,(R Z4299 u117 117),(R (R Z5578 u93 93) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5962 u68 68),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1358,Z7396,Z1358,Z1358⟩,Z2828,Z4832⟩,⟨⟨(R u65 Z424 65),Z6292,(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1759 u100 100),Z3327,(R Z5290 u60 60)⟩,⟨⟨(R Z651 u93 93),(R Z6728 u68 68),(R Z651 u93 93),(R Z651 u93 93)⟩,(R u40 Z2049 40),Z3821,(R (R Z5450 u100 100) u117 117)⟩,⟨⟨Z1025,(R (R Z6866 u68 68) u99 99),Z1025,Z1025⟩,(R u43 Z2402 43),Z4447,(R Z5614 u120 120)⟩⟩,⟨⟨⟨Z268,(R (R Z6004 u68 68) u99 99),Z268,Z268⟩,⟨(R u92 (R u84 Z1437 84) 92),(R Z7535 u82 82),(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,(R u40 Z2888 40),Z4877⟩,⟨⟨Z485,(R Z6380 u82 82),Z485,Z485⟩,(R u40 Z1829 40),Z3386,Z5344⟩,⟨⟨Z705,(R (R Z6751 u68 68) u83 83),Z705,Z705⟩,(R (R (R Z2161 u46 46) u58 58) u170 170),Z4022,(R Z5497 u60 60)⟩,⟨⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z7021 u99 99),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,(R u40 Z2472 40),(R Z4643 u60 60),(R Z5656 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5776 u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1177 u83 83) u88 88),(R Z7154 u99 99),(R (R Z1177 u83 83) u88 88),(R (R Z1177 u83 83) u88 88)⟩,(R Z2611 u82 82),Z4776⟩,⟨⟨(R u71 Z324 71),(R Z6128 u88 88),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z7800 u99 99),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,(R u121 Z3046 121),Z5031⟩,⟨⟨Z550,(R (R Z6506 u88 88) u99 99),Z550,Z550⟩,Z1960,Z3491,(R Z5400 u120 120)⟩,⟨⟨Z772,(R (R Z6789 u68 68) u80 80),Z772,Z772⟩,(R u43 Z2243 43),(R Z4239 u117 117),(R Z5559 u93 93)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5845 u60 60),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1282 u93 93),(R Z7275 u99 99),(R Z1282 u93 93),(R Z1282 u93 93)⟩,Z2738,(R Z4810 u120 120)⟩,⟨⟨(R u7 Z342 7),Z6224,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u65 Z1695 65),(R u126 Z3303 126),(R (R Z5231 u93 93) u117 117)⟩,⟨⟨Z615,Z6664,Z615,Z615⟩,(R u7 Z1997 7),Z3611,(R (R Z5428 u93 93) u120 120)⟩,⟨⟨(R u65 Z854 65),(R (R Z6835 u68 68) u88 88),(R u65 Z854 65),(R u65 Z854 65)⟩,Z2313,(R Z4322 u100 100),(R (R (R Z5584 u60 60) u93 93) u120 120)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z5974 u68 68) u82 82),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1393 u83 83),(R (R Z7427 u80 80) u99 99),(R Z1393 u83 83),(R Z1393 u83 83)⟩,Z2832,(R Z4838 u100 100)⟩,⟨⟨Z440,(R (R Z6308 u80 80) u88 88),Z440,Z440⟩,(R Z1764 u100 100),Z3353,(R (R Z5307 u117 117) u120 120)⟩,⟨⟨Z657,(R (R Z6734 u68 68) u82 82),Z657,Z657⟩,(R u40 Z2055 40),Z3868,(R Z5461 u120 120)⟩,⟨⟨Z1046,Z6892,Z1046,Z1046⟩,(R u43 Z2414 43),(R Z4462 u60 60),Z5627⟩⟩,⟨⟨⟨Z288,(R Z6016 u68 68),Z288,Z288⟩,⟨Z1459,(R Z7601 u83 83),Z1459,Z1459⟩,(R (R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61) u185 185),Z4889⟩,⟨⟨Z490,(R (R Z6408 u83 83) u88 88),Z490,Z490⟩,Z1871,Z3415,(R Z5350 u60 60)⟩,⟨⟨(R u7 Z714 7),(R (R Z6757 u68 68) u99 99),(R u7 Z714 7),(R u7 Z714 7)⟩,Z2177,Z4071,(R (R Z5506 u60 60) u120 120)⟩,⟨⟨(R (R Z1126 u88 88) u94 94),(R Z7046 u99 99),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,(R (R (R Z2502 u80 80) u104 104) u110 110),(R Z4666 u60 60),(R (R Z5689 u100 100) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5783 u117 117) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1203 u20 20),(R Z7194 u80 80),(R Z1203 u20 20),(R Z1203 u20 20)⟩,Z2632,Z4784⟩,⟨⟨(R u71 Z328 71),Z6148,(R u71 Z328 71),(R u71 Z328 71)⟩,(R (R Z1605 u93 93) u127 127),(R u92 Z3116 92),(R Z5045 u60 60)⟩,⟨⟨Z557,(R Z6524 u88 88),Z557,Z557⟩,(R Z1975 u110 110),Z3503,(R Z5409 u120 120)⟩,⟨⟨Z780,(R (R (R Z6799 u68 68) u82 82) u99 99),Z780,Z780⟩,(R u43 Z2249 43),(R Z4248 u60 60),(R (R Z5563 u93 93) u120 120)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5860 u60 60) u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R Z7325 u83 83) u99 99),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z4816 u93 93)⟩,⟨⟨Z387,(R Z6244 u83 83),Z387,Z387⟩,Z1724,Z3318,(R Z5243 u117 117)⟩,⟨⟨Z623,(R Z6713 u68 68),Z623,Z623⟩,(R (R Z2024 u99 99) u104 104),Z3645,Z5436⟩,⟨⟨(R Z885 u20 20),(R Z6852 u68 68),(R Z885 u20 20),(R Z885 u20 20)⟩,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R Z4405 u93 93) u117 117),(R Z5593 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5984 u68 68),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u92 Z1426 92),(R (R Z7440 u80 80) u88 88),(R u92 Z1426 92),(R u92 Z1426 92)⟩,(R u63 Z2843 63),(R (R Z4846 u100 100) u120 120)⟩,⟨⟨Z456,(R Z6340 u80 80),Z456,Z456⟩,(R u43 Z1773 43),Z3372,Z5314⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z6740 u68 68),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,(R u57 (R u43 Z2095 43) 57),Z3955,(R Z5470 u120 120)⟩,⟨⟨(R (R Z1074 u93 93) u117 117),(R Z6925 u99 99),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,Z2431,(R (R Z4498 u100 100) u117 117),(R Z5640 u120 120)⟩⟩,⟨⟨⟨Z296,(R Z6044 u80 80),Z296,Z296⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z7659,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,(R u121 Z2957 121),(R (R Z4899 u60 60) u117 117)⟩,⟨⟨Z499,(R (R Z6424 u83 83) u99 99),Z499,Z499⟩,Z1897,Z3428,(R Z5358 u100 100)⟩,⟨⟨(R u7 Z722 7),(R Z6763 u68 68),(R u7 Z722 7),(R u7 Z722 7)⟩,(R Z2188 u110 110),(R Z4111 u120 120),(R Z5516 u93 93)⟩,⟨⟨(R u7 Z1135 7),(R (R Z7071 u80 80) u88 88),(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2507,(R Z4687 u60 60),(R (R Z5698 u100 100) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5715 u60 60),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z1145 7),(R (R Z7088 u82 82) u99 99),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u121 Z2535 121),(R (R Z4716 u60 60) u117 117)⟩,⟨⟨(R u7 Z314 7),Z6080,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u63 Z1560 63),(R Z7769 u99 99),(R u63 Z1560 63),(R u63 Z1560 63)⟩,(R u121 Z2962 121),(R (R Z4977 u60 60) u93 93)⟩,⟨⟨(R Z541 u107 107),(R Z6452 u88 88),(R Z541 u107 107),(R Z541 u107 107)⟩,(R Z1922 u117 117),Z3470,(R Z5380 u60 60)⟩,⟨⟨(R u71 Z746 71),(R (R Z6772 u68 68) u99 99),(R u71 Z746 71),(R u71 Z746 71)⟩,(R u43 Z2204 43),(R Z4199 u93 93),(R (R Z5526 u93 93) u100 100)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5826 u60 60),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u57 Z1242 57),(R Z7226 u83 83),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R (R Z2665 u83 83) u99 99),(R Z4797 u60 60)⟩,⟨⟨(R u71 Z333 71),(R Z6180 u82 82),(R u71 Z333 71),(R u71 Z333 71)⟩,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u126 Z3201 126),Z5203⟩,⟨⟨Z576,Z6600,Z576,Z576⟩,(R u40 (R u7 Z1986 7) 40),Z3545,(R Z5418 u93 93)⟩,⟨⟨(R u1 Z814 1),(R (R Z6814 u68 68) u83 83),(R u1 Z814 1),(R u1 Z814 1)⟩,Z2287,Z4274,(R (R Z5570 u60 60) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5954 u68 68),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1352,(R Z7370 u99 99),Z1352,Z1352⟩,Z2825,(R (R Z4824 u60 60) u93 93)⟩,⟨⟨(R u1 Z402 1),(R Z6268 u99 99),(R u1 Z402 1),(R u1 Z402 1)⟩,Z1744,Z3324,(R Z5275 u60 60)⟩,⟨⟨Z647,(R (R Z6720 u68 68) u88 88),Z647,Z647⟩,(R u40 Z2042 40),Z3689,(R Z5444 u100 100)⟩,⟨⟨(R Z942 u20 20),(R Z6862 u68 68),(R Z942 u20 20),(R Z942 u20 20)⟩,(R Z2344 u110 110),(R Z4422 u100 100),(R Z5606 u60 60)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5998 u68 68),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u92 (R u84 Z1431 84) 92),(R Z7467 u80 80),(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z4857 u60 60)⟩,⟨⟨Z470,(R Z6368 u82 82),Z470,Z470⟩,(R u40 Z1823 40),Z3382,(R Z5332 u93 93)⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),(R Z6748 u68 68),(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,Z2136,(R Z3995 u93 93),(R Z5492 u60 60)⟩,⟨⟨Z1082,(R Z7002 u99 99),Z1082,Z1082⟩,Z2454,(R Z4539 u117 117),(R (R Z5647 u117 117) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5750 u60 60) u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z1169 71),(R (R Z7121 u88 88) u99 99),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z4748 u120 120)⟩,⟨⟨(R u71 Z320 71),(R Z6112 u80 80),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u63 Z1566 63),Z7791,(R u63 Z1566 63),(R u63 Z1566 63)⟩,(R u126 (R u121 Z2996 121) 126),(R (R Z5000 u60 60) u100 100)⟩,⟨⟨Z546,Z6484,Z546,Z546⟩,(R u40 Z1928 40),Z3475,Z5397⟩,⟨⟨(R Z754 u80 80),(R (R Z6785 u68 68) u80 80),(R Z754 u80 80),(R Z754 u80 80)⟩,(R (R (R u43 Z2213 43) u59 59) u171 171),Z4210,(R (R (R Z5530 u60 60) u93 93) u100 100)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5833 u60 60) u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u57 Z1254 57),(R Z7265 u99 99),(R u57 Z1254 57),(R u57 Z1254 57)⟩,(R (R u116 (R Z2713 u100 100) 116) u120 120),Z4805⟩,⟨⟨(R u7 Z339 7),Z6200,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u1 Z1672 1),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),(R Z5222 u93 93)⟩,⟨⟨Z599,(R Z6638 u99 99),Z599,Z599⟩,(R u7 Z1993 7),Z3550,(R Z5425 u93 93)⟩,⟨⟨(R u1 Z827 1),(R (R Z6831 u68 68) u88 88),(R u1 Z827 1),(R u1 Z827 1)⟩,Z2306,(R Z4303 u120 120),(R (R Z5579 u60 60) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5964 u68 68),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z7404 u80 80) u82 82) u99 99),(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z1363 u28 28) u59 59) u155 155)⟩,Z2829,Z4833⟩,⟨⟨(R u65 Z428 65),(R (R Z6296 u80 80) u82 82),(R u65 Z428 65),(R u65 Z428 65)⟩,(R Z1760 u100 100),Z3328,(R Z5296 u60 60)⟩,⟨⟨Z652,(R Z6731 u68 68),Z652,Z652⟩,(R u40 Z2052 40),Z3823,(R (R Z5451 u100 100) u120 120)⟩,⟨⟨Z1032,(R (R Z6868 u68 68) u99 99),Z1032,Z1032⟩,(R u63 Z2404 63),(R Z4455 u117 117),(R Z5615 u60 60)⟩⟩,⟨⟨⟨Z269,(R Z6006 u68 68),Z269,Z269⟩,⟨(R u92 (R u84 Z1438 84) 92),(R (R Z7539 u82 82) u99 99),(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R Z4880 u120 120)⟩,⟨⟨Z486,(R Z6392 u82 82),Z486,Z486⟩,(R u40 Z1831 40),Z3388,Z5347⟩,⟨⟨(R u7 Z707 7),(R (R Z6753 u68 68) u88 88),(R u7 Z707 7),(R u7 Z707 7)⟩,(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z4038 u120 120),(R Z5499 u117 117)⟩,⟨⟨Z1112,Z7035,Z1112,Z1112⟩,(R (R (R Z2477 u46 46) u64 64) u176 176),(R Z4659 u117 117),(R (R Z5659 u100 100) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5777 u60 60),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1191,(R Z7155 u99 99),Z1191,Z1191⟩,Z2613,Z4779⟩,⟨⟨(R u71 Z325 71),Z6136,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z7827 u99 99),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,(R u121 Z3048 121),(R Z5033 u120 120)⟩,⟨⟨Z551,(R (R Z6508 u88 88) u99 99),Z551,Z551⟩,Z1969,Z3498,(R Z5401 u60 60)⟩,⟨⟨Z774,(R (R Z6790 u68 68) u80 80),Z774,Z774⟩,(R u43 Z2244 43),(R Z4240 u117 117),(R Z5560 u93 93)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5848 u60 60) u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1288,Z7282,Z1288,Z1288⟩,(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z4813 u93 93)⟩,⟨⟨(R u40 (R u7 Z343 7) 40),Z6232,(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,Z1712,(R u126 Z3306 126),(R (R Z5233 u60 60) u93 93)⟩,⟨⟨Z618,Z6672,Z618,Z618⟩,(R u71 Z2018 71),Z3613,(R (R Z5429 u60 60) u93 93)⟩,⟨⟨(R u65 Z856 65),(R Z6848 u68 68),(R u65 Z856 65),(R u65 Z856 65)⟩,(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z4362 u60 60),(R Z5587 u100 100)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z5976 u68 68) u82 82),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u92 (R u84 Z1422 84) 92),(R Z7431 u80 80),(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,(R u63 Z2836 63),(R Z4839 u100 100)⟩,⟨⟨Z446,(R Z6316 u80 80),Z446,Z446⟩,(R u43 Z1767 43),Z3355,(R (R Z5308 u60 60) u117 117)⟩,⟨⟨Z663,(R (R Z6735 u68 68) u83 83),Z663,Z663⟩,Z2083,Z3895,(R Z5462 u60 60)⟩,⟨⟨Z1049,(R Z6894 u99 99),Z1049,Z1049⟩,(R u63 (R u43 Z2418 43) 63),(R Z4486 u100 100),(R Z5629 u120 120)⟩⟩,⟨⟨⟨Z293,(R Z6018 u68 68),Z293,Z293⟩,⟨Z1461,(R (R Z7614 u83 83) u99 99),Z1461,Z1461⟩,(R u121 Z2949 121),(R Z4891 u120 120)⟩,⟨⟨Z491,(R Z6416 u83 83),Z491,Z491⟩,Z1879,Z3422,(R Z5352 u100 100)⟩,⟨⟨(R u7 Z716 7),(R Z6758 u68 68),(R u7 Z716 7),(R u7 Z716 7)⟩,(R Z2183 u110 110),(R Z4074 u100 100),(R (R Z5509 u93 93) u100 100)⟩,⟨⟨(R (R (R Z1128 u82 82) u88 88) u94 94),Z7049,(R (R (R Z1128 u82 82) u88 88) u94 94),(R (R (R Z1128 u82 82) u88 88) u94 94)⟩,(R (R Z2503 u80 80) u110 110),(R Z4679 u117 117),(R (R Z5690 u100 100) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5784 u60 60) u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1205 u20 20),(R (R Z7195 u80 80) u99 99),(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R (R (R Z2634 u52 52) u59 59) u179 179),Z4786⟩,⟨⟨(R u71 Z329 71),Z6160,(R u71 Z329 71),(R u71 Z329 71)⟩,Z1606,(R u116 (R u92 Z3117 92) 116),(R Z5049 u60 60)⟩,⟨⟨Z559,(R Z6532 u88 88),Z559,Z559⟩,(R (R Z1976 u104 104) u110 110),Z3505,(R Z5410 u60 60)⟩,⟨⟨Z782,(R (R Z6802 u68 68) u82 82),Z782,Z782⟩,(R u43 Z2251 43),Z4263,(R (R Z5564 u60 60) u93 93)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5863 u117 117) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z7329 u83 83),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,(R u126 Z2815 126),(R Z4820 u93 93)⟩,⟨⟨(R u1 Z389 1),Z6248,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1726,Z3319,(R Z5244 u120 120)⟩,⟨⟨Z625,(R Z6714 u68 68),Z625,Z625⟩,(R u40 Z2031 40),Z3649,Z5438⟩,⟨⟨(R Z887 u20 20),(R (R Z6856 u68 68) u99 99),(R Z887 u20 20),(R Z887 u20 20)⟩,Z2334,(R (R Z4407 u93 93) u117 117),(R (R Z5594 u100 100) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5986 u68 68) u88 88),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u92 Z1427 92),(R (R Z7454 u80 80) u99 99),(R u92 Z1427 92),(R u92 Z1427 92)⟩,Z2848,(R (R Z4847 u60 60) u100 100)⟩,⟨⟨Z457,(R Z6348 u80 80),Z457,Z457⟩,Z1788,Z3373,Z5319⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R (R Z6741 u68 68) u99 99),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,(R u121 Z2115 121),(R Z3963 u120 120),Z5481⟩,⟨⟨(R (R Z1075 u93 93) u117 117),(R Z6937 u80 80),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,(R (R Z2448 u107 107) u127 127),(R (R Z4499 u100 100) u117 117),(R Z5641 u60 60)⟩⟩,⟨⟨⟨Z297,(R Z6052 u83 83),Z297,Z297⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z7699 u88 88),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,(R u121 Z2958 121),(R (R Z4901 u60 60) u120 120)⟩,⟨⟨(R u43 Z500 43),(R Z6428 u83 83),(R u43 Z500 43),(R u43 Z500 43)⟩,Z1902,Z3430,(R (R Z5359 u100 100) u117 117)⟩,⟨⟨(R u7 Z723 7),(R (R Z6764 u68 68) u80 80),(R u7 Z723 7),(R u7 Z723 7)⟩,(R u43 Z2194 43),(R Z4113 u60 60),(R (R Z5517 u93 93) u117 117)⟩,⟨⟨(R u7 Z1137 7),(R Z7073 u80 80),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u57 Z2509 57),(R Z4695 u117 117),(R (R Z5699 u100 100) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5730 u60 60),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z1146 7),(R (R Z7100 u83 83) u99 99),(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2560,(R (R Z4722 u60 60) u120 120)⟩,⟨⟨(R u7 Z315 7),Z6092,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u63 Z1562 63),Z7772,(R u63 Z1562 63),(R u63 Z1562 63)⟩,(R u121 Z2963 121),(R Z4989 u60 60)⟩,⟨⟨(R Z543 u107 107),Z6460,(R Z543 u107 107),(R Z543 u107 107)⟩,(R Z1923 u117 117),Z3471,Z5392⟩,⟨⟨(R u71 Z748 71),(R (R (R Z6779 u68 68) u80 80) u82 82),(R u71 Z748 71),(R u71 Z748 71)⟩,(R u43 Z2207 43),Z4203,(R (R Z5527 u93 93) u100 100)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5828 u117 117),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u57 Z1244 57),Z7237,(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R u116 (R u84 Z2696 84) 116),(R Z4799 u93 93)⟩,⟨⟨(R u7 Z336 7),(R Z6184 u83 83),(R u7 Z336 7),(R u7 Z336 7)⟩,(R (R (R Z1656 u80 80) u88 88) u94 94),(R u126 (R (R Z3210 u94 94) u110 110) 126),(R Z5206 u60 60)⟩,⟨⟨(R u92 Z582 92),Z6620,(R u92 Z582 92),(R u92 Z582 92)⟩,(R u40 (R u7 Z1987 7) 40),Z3546,(R (R Z5419 u93 93) u100 100)⟩,⟨⟨(R u1 Z817 1),(R (R Z6815 u68 68) u83 83),(R u1 Z817 1),(R u1 Z817 1)⟩,(R (R Z2292 u100 100) u107 107),Z4283,(R (R Z5575 u60 60) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5956 u68 68),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1353,(R Z7377 u99 99),Z1353,Z1353⟩,Z2826,(R Z4826 u100 100)⟩,⟨⟨(R u65 Z415 65),Z6272,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1755,Z3325,Z5287⟩,⟨⟨(R Z649 u93 93),(R Z6723 u68 68),(R Z649 u93 93),(R Z649 u93 93)⟩,(R u40 Z2044 40),Z3696,(R Z5446 u100 100)⟩,⟨⟨Z943,(R (R Z6863 u68 68) u99 99),Z943,Z943⟩,(R Z2346 u110 110),Z4437,Z5611⟩⟩,⟨⟨⟨Z247,(R Z6000 u68 68),Z247,Z247⟩,⟨(R u92 (R u84 Z1434 84) 92),(R (R Z7470 u80 80) u99 99),(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,(R (R Z2876 u120 120) u127 127),Z4862⟩,⟨⟨Z476,(R (R Z6374 u82 82) u99 99),Z476,Z476⟩,(R u40 Z1825 40),Z3384,(R (R Z5338 u60 60) u93 93)⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z6749 u68 68) u80 80),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z4002 u100 100),Z5494⟩,⟨⟨Z1088,Z7005,Z1088,Z1088⟩,(R u40 Z2459 40),(R Z4543 u120 120),(R (R Z5648 u60 60) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5772 u60 60),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z1171 71),(R Z7145 u99 99),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R Z4749 u60 60)⟩,⟨⟨(R u71 Z321 71),(R Z6120 u83 83),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1574,Z7793,Z1574,Z1574⟩,(R u126 (R u121 Z2997 121) 126),(R Z5019 u60 60)⟩,⟨⟨Z547,Z6492,Z547,Z547⟩,Z1956,Z3488,Z5398⟩,⟨⟨Z770,(R (R (R Z6786 u68 68) u80 80) u99 99),Z770,Z770⟩,(R (R (R u43 Z2215 43) u59 59) u171 171),Z4226,(R (R Z5540 u60 60) u93 93)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5835 u60 60) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u121 Z1270 121),Z7271,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2731,Z4807⟩,⟨⟨(R u7 Z340 7),(R Z6208 u99 99),(R u7 Z340 7),(R u7 Z340 7)⟩,(R u65 Z1692 65),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),(R (R Z5223 u93 93) u100 100)⟩,⟨⟨Z609,(R Z6644 u99 99),Z609,Z609⟩,(R u7 Z1995 7),Z3609,(R Z5426 u93 93)⟩,⟨⟨(R u1 Z828 1),(R (R (R Z6832 u68 68) u88 88) u99 99),(R u1 Z828 1),(R u1 Z828 1)⟩,Z2308,(R Z4315 u93 93),(R (R (R Z5581 u93 93) u117 117) u120 120)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z5968 u68 68),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z7416 u80 80) u83 83) u99 99),(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z1364 u28 28) u59 59) u155 155)⟩,(R u63 Z2830 63),(R Z4835 u120 120)⟩,⟨⟨(R u65 Z430 65),(R (R Z6300 u80 80) u83 83),(R u65 Z430 65),(R u65 Z430 65)⟩,(R Z1761 u100 100),Z3351,(R Z5303 u117 117)⟩,⟨⟨Z653,(R Z6732 u68 68),Z653,Z653⟩,(R u40 Z2053 40),Z3854,(R (R Z5452 u60 60) u100 100)⟩,⟨⟨Z1038,(R Z6871 u68 68),Z1038,Z1038⟩,(R u63 (R u43 Z2407 43) 63),(R Z4458 u120 120),Z5625⟩⟩,⟨⟨⟨Z270,(R Z6008 u68 68),Z270,Z270⟩,⟨(R u92 (R u84 Z1440 84) 92),(R (R Z7548 u82 82) u99 99),(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,(R u57 Z2946 57),(R Z4881 u60 60)⟩,⟨⟨Z487,(R Z6400 u82 82),Z487,Z487⟩,Z1833,Z3390,(R Z5348 u117 117)⟩,⟨⟨(R u7 Z710 7),(R Z6755 u68 68),(R u7 Z710 7),(R u7 Z710 7)⟩,Z2164,(R Z4042 u60 60),(R (R Z5503 u117 117) u120 120)⟩,⟨⟨(R (R (R Z1123 u82 82) u88 88) u94 94),(R Z7038 u80 80),(R (R (R Z1123 u82 82) u88 88) u94 94),(R (R (R Z1123 u82 82) u88 88) u94 94)⟩,Z2486,(R Z4662 u120 120),(R (R Z5661 u60 60) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5779 u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1197,(R Z7181 u99 99),Z1197,Z1197⟩,Z2626,(R Z4781 u120 120)⟩,⟨⟨(R u71 Z326 71),(R Z6142 u99 99),(R u71 Z326 71),(R u71 Z326 71)⟩,(R (R Z1603 u93 93) u127 127),(R u116 Z3114 116),(R Z5034 u60 60)⟩,⟨⟨Z553,(R Z6512 u88 88),Z553,Z553⟩,(R (R Z1971 u104 104) u110 110),Z3500,(R Z5406 u60 60)⟩,⟨⟨Z777,(R (R Z6794 u68 68) u82 82),Z777,Z777⟩,(R u43 Z2246 43),(R Z4243 u120 120),(R Z5561 u93 93)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5850 u60 60) u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z7298 u80 80),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R Z4814 u93 93) u100 100)⟩,⟨⟨(R u40 (R u7 Z344 7) 40),(R Z6236 u80 80),(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,Z1718,(R (R Z3315 u120 120) u127 127),(R Z5235 u100 100)⟩,⟨⟨Z620,Z6700,Z620,Z620⟩,(R u71 Z2019 71),Z3635,(R Z5431 u100 100)⟩,⟨⟨Z882,(R (R Z6849 u68 68) u99 99),Z882,Z882⟩,(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z4371 u93 93),(R Z5588 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5978 u68 68) u83 83),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u92 Z1423 92),(R Z7433 u80 80),(R u92 Z1423 92),(R u92 Z1423 92)⟩,(R u63 Z2839 63),(R Z4843 u100 100)⟩,⟨⟨Z452,(R (R Z6324 u80 80) u99 99),Z452,Z452⟩,(R u43 Z1770 43),Z3357,(R (R Z5310 u60 60) u120 120)⟩,⟨⟨(R (R Z673 u30 30) u142 142),(R Z6736 u68 68),(R (R Z673 u30 30) u142 142),(R (R Z673 u30 30) u142 142)⟩,(R u57 (R u43 Z2086 43) 57),Z3923,Z5467⟩,⟨⟨(R Z1072 u117 117),Z6916,(R Z1072 u117 117),(R Z1072 u117 117)⟩,(R u63 (R u43 Z2420 43) 63),(R Z4490 u100 100),(R Z5630 u60 60)⟩⟩,⟨⟨⟨Z294,(R Z6020 u68 68),Z294,Z294⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z7656,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,(R u121 Z2951 121),(R Z4892 u60 60)⟩,⟨⟨Z493,(R Z6420 u83 83),Z493,Z493⟩,Z1885,Z3425,(R Z5356 u100 100)⟩,⟨⟨(R u7 Z719 7),(R Z6760 u68 68),(R u7 Z719 7),(R u7 Z719 7)⟩,(R Z2185 u110 110),Z4079,(R Z5513 u93 93)⟩,⟨⟨Z1129,Z7059,Z1129,Z1129⟩,(R (R (R Z2504 u80 80) u104 104) u110 110),(R Z4683 u120 120),(R (R Z5691 u60 60) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5786 u60 60) u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1206,(R Z7198 u80 80),Z1206,Z1206⟩,(R (R (R Z2635 u52 52) u59 59) u179 179),Z4789⟩,⟨⟨(R u71 Z330 71),Z6168,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1614,(R u126 (R u121 Z3156 121) 126),(R (R Z5052 u60 60) u117 117)⟩,⟨⟨Z561,(R Z6576 u99 99),Z561,Z561⟩,Z1977,Z3517,(R (R Z5412 u117 117) u120 120)⟩,⟨⟨Z783,(R (R Z6806 u68 68) u83 83),Z783,Z783⟩,Z2257,(R Z4266 u100 100),(R Z5566 u93 93)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5864 u60 60) u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u92 Z1317 92),Z7339,(R u92 Z1317 92),(R u92 Z1317 92)⟩,(R u126 Z2816 126),(R Z4821 u93 93)⟩,⟨⟨(R u1 Z392 1),(R Z6252 u88 88),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1729,Z3320,(R Z5245 u60 60)⟩,⟨⟨Z629,(R Z6715 u68 68),Z629,Z629⟩,(R u40 Z2035 40),Z3651,(R Z5439 u117 117)⟩,⟨⟨Z928,(R Z6857 u68 68),Z928,Z928⟩,Z2336,(R (R Z4411 u93 93) u120 120),(R (R Z5595 u100 100) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5988 u68 68) u88 88),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u92 (R u84 Z1428 84) 92),(R Z7457 u80 80),(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,(R (R (R Z2872 u117 117) u120 120) u127 127),Z4849⟩,⟨⟨Z458,(R (R Z6352 u82 82) u83 83),Z458,Z458⟩,(R u40 Z1819 40),Z3375,(R Z5323 u117 117)⟩,⟨⟨Z683,(R Z6742 u68 68),Z683,Z683⟩,(R u121 Z2117 121),(R Z3967 u60 60),Z5482⟩,⟨⟨Z1076,(R (R Z6939 u80 80) u99 99),Z1076,Z1076⟩,(R (R Z2450 u107 107) u127 127),(R (R Z4502 u100 100) u120 120),(R Z5643 u117 117)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z6056,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1553,(R Z7701 u88 88),Z1553,Z1553⟩,(R u121 Z2959 121),(R Z4935 u60 60)⟩,⟨⟨(R u43 Z503 43),(R Z6436 u83 83),(R u43 Z503 43),(R u43 Z503 43)⟩,Z1919,Z3443,(R (R Z5361 u60 60) u100 100)⟩,⟨⟨(R u7 Z725 7),(R (R Z6766 u68 68) u83 83),(R u7 Z725 7),(R u7 Z725 7)⟩,(R u43 Z2196 43),(R Z4114 u60 60),(R (R Z5518 u93 93) u120 120)⟩,⟨⟨(R u7 Z1139 7),(R Z7074 u80 80),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u57 Z2512 57),(R Z4699 u120 120),(R (R (R Z5702 u100 100) u117 117) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5736 u60 60),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u7 Z1148 7),(R Z7106 u83 83),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R Z4723 u60 60) u120 120)⟩,⟨⟨(R u7 Z317 7),Z6100,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u63 Z1563 63),(R Z7778 u99 99),(R u63 Z1563 63),(R u63 Z1563 63)⟩,(R u121 Z2964 121),(R Z4996 u100 100)⟩,⟨⟨(R Z544 u107 107),(R Z6468 u99 99),(R Z544 u107 107),(R Z544 u107 107)⟩,Z1924,Z3472,(R Z5394 u120 120)⟩,⟨⟨(R u71 Z749 71),(R (R (R Z6780 u68 68) u80 80) u83 83),(R u71 Z749 71),(R u71 Z749 71)⟩,(R (R (R u43 Z2210 43) u59 59) u171 171),(R Z4205 u100 100),(R (R (R Z5528 u93 93) u100 100) u117 117)⟩⟩,⟨⟨⟨Z35,(R Z5829 u120 120),Z35,Z35⟩,⟨(R u57 Z1245 57),(R (R Z7241 u88 88) u99 99),(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R u116 (R u84 Z2701 84) 116),Z4800⟩,⟨⟨(R u7 Z337 7),Z6188,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1659,(R u63 Z3231 63),(R Z5219 u120 120)⟩,⟨⟨(R u92 Z588 92),Z6628,(R u92 Z588 92),(R u92 Z588 92)⟩,(R u7 Z1990 7),Z3547,(R Z5423 u93 93)⟩,⟨⟨(R u1 Z823 1),(R Z6821 u68 68),(R u1 Z823 1),(R u1 Z823 1)⟩,(R (R Z2293 u100 100) u107 107),Z4291,(R (R Z5577 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5960 u68 68),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1355,(R Z7380 u99 99),Z1355,Z1355⟩,(R u63 Z2827 63),Z4830⟩,⟨⟨(R u65 Z418 65),Z6284,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1756,Z3326,(R Z5289 u120 120)⟩,⟨⟨(R Z650 u93 93),(R (R Z6724 u68 68) u99 99),(R Z650 u93 93),(R Z650 u93 93)⟩,(R u40 Z2047 40),Z3756,(R Z5449 u100 100)⟩,⟨⟨Z1023,(R (R Z6865 u68 68) u99 99),Z1023,Z1023⟩,Z2401,Z4443,Z5612⟩⟩,⟨⟨⟨Z267,(R (R Z6002 u68 68) u99 99),Z267,Z267⟩,⟨(R u92 (R u84 Z1435 84) 92),(R (R Z7471 u80 80) u99 99),(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,(R (R Z2877 u117 117) u127 127),(R Z4866 u60 60)⟩,⟨⟨Z479,(R (R Z6376 u82 82) u99 99),Z479,Z479⟩,Z1827,Z3385,(R Z5340 u100 100)⟩,⟨⟨(R (R (R Z704 u80 80) u94 94) u110 110),(R (R Z6750 u68 68) u82 82),(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,(R (R (R Z2159 u46 46) u58 58) u170 170),Z4006,(R Z5496 u120 120)⟩,⟨⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z7019 u99 99),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,(R u40 Z2463 40),Z4623,(R (R Z5650 u60 60) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5774,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u71 Z1175 71),(R Z7152 u99 99),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u116 Z2598 116),Z4774⟩,⟨⟨(R u71 Z322 71),Z6124,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1600 u93 93),(R Z7799 u99 99),(R Z1600 u93 93),(R Z1600 u93 93)⟩,(R u126 (R u121 Z2998 121) 126),Z5029⟩,⟨⟨Z548,(R Z6500 u88 88),Z548,Z548⟩,Z1957,Z3489,(R Z5399 u117 117)⟩,⟨⟨Z771,(R (R Z6787 u68 68) u80 80),Z771,Z771⟩,Z2242,Z4231,(R (R Z5549 u60 60) u93 93)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5841 u60 60),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u121 Z1271 121),(R Z7274 u99 99),(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2735,Z4808⟩,⟨⟨(R u40 (R u7 Z341 7) 40),Z6212,(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,(R u65 Z1694 65),(R u126 Z3302 126),(R Z5227 u93 93)⟩,⟨⟨Z612,(R Z6652 u99 99),Z612,Z612⟩,(R u7 Z1996 7),Z3610,(R (R Z5427 u93 93) u117 117)⟩,⟨⟨(R u1 Z830 1),(R (R Z6833 u68 68) u88 88),(R u1 Z830 1),(R u1 Z830 1)⟩,Z2310,Z4319,(R (R (R Z5582 u60 60) u93 93) u117 117)⟩⟩,⟨⟨⟨Z163,(R (R Z5972 u68 68) u80 80),Z163,Z163⟩,⟨(R u92 Z1373 92),(R (R Z7422 u80 80) u83 83),(R u92 Z1373 92),(R u92 Z1373 92)⟩,Z2831,(R Z4836 u60 60)⟩,⟨⟨(R u65 Z431 65),(R Z6304 u80 80),(R u65 Z431 65),(R u65 Z431 65)⟩,(R Z1762 u100 100),Z3352,(R Z5304 u120 120)⟩,⟨⟨Z654,(R (R Z6733 u68 68) u80 80),Z654,Z654⟩,(R u40 Z2054 40),Z3866,Z5456⟩,⟨⟨Z1044,(R Z6878 u68 68),Z1044,Z1044⟩,(R u63 (R u43 Z2413 43) 63),(R Z4459 u120 120),Z5626⟩⟩,⟨⟨⟨Z287,(R Z6014 u68 68),Z287,Z287⟩,⟨Z1458,(R (R Z7549 u82 82) u99 99),Z1458,Z1458⟩,(R u57 Z2947 57),(R Z4887 u60 60)⟩,⟨⟨Z488,(R Z6404 u83 83),Z488,Z488⟩,(R u40 Z1836 40),Z3413,(R Z5349 u120 120)⟩,⟨⟨(R u7 Z713 7),(R Z6756 u68 68),(R u7 Z713 7),(R u7 Z713 7)⟩,Z2171,Z4055,(R (R Z5504 u60 60) u117 117)⟩,⟨⟨(R (R (R Z1124 u82 82) u88 88) u94 94),(R Z7042 u88 88),(R (R (R Z1124 u82 82) u88 88) u94 94),(R (R (R Z1124 u82 82) u88 88) u94 94)⟩,(R (R Z2501 u104 104) u110 110),(R Z4663 u120 120),(R (R Z5670 u60 60) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5780 u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1202,(R (R Z7191 u80 80) u88 88),Z1202,Z1202⟩,Z2629,(R Z4782 u60 60)⟩,⟨⟨(R u71 Z327 71),(R Z6144 u99 99),(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z1604 u127 127),(R u116 (R u92 Z3115 92) 116),(R Z5040 u60 60)⟩,⟨⟨Z555,(R Z6520 u88 88),Z555,Z555⟩,(R (R Z1974 u104 104) u110 110),Z3501,(R Z5408 u117 117)⟩,⟨⟨Z779,(R (R Z6798 u68 68) u82 82),Z779,Z779⟩,(R u43 Z2247 43),(R Z4246 u60 60),(R (R Z5562 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5858 u60 60) u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R Z7300 u80 80) u99 99),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z4815 u93 93)⟩,⟨⟨(R (R (R (R Z386 u68 68) u80 80) u88 88) u104 104),(R Z6240 u82 82),(R (R (R (R Z386 u68 68) u80 80) u88 88) u104 104),(R (R (R (R Z386 u68 68) u80 80) u88 88) u104 104)⟩,Z1723,Z3317,Z5239⟩,⟨⟨Z621,Z6708,Z621,Z621⟩,(R u71 Z2023 71),Z3642,Z5435⟩,⟨⟨Z884,(R Z6850 u68 68),Z884,Z884⟩,(R (R (R Z2319 u46 46) u61 61) u173 173),(R Z4391 u93 93),(R Z5592 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5980 u68 68) u83 83),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u92 (R u84 Z1425 84) 92),(R (R (R Z7437 u80 80) u88 88) u99 99),(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,(R u63 Z2842 63),(R (R Z4845 u100 100) u117 117)⟩,⟨⟨Z453,(R Z6328 u80 80),Z453,Z453⟩,Z1771,Z3359,(R Z5313 u93 93)⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R (R Z6737 u68 68) u88 88),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,(R u57 Z2089 57),Z3947,Z5468⟩,⟨⟨(R (R Z1073 u93 93) u117 117),Z6923,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,Z2429,(R Z4494 u100 100),(R Z5636 u60 60)⟩⟩,⟨⟨⟨Z295,(R Z6028 u68 68),Z295,Z295⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z7657,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,(R u121 Z2954 121),(R Z4894 u117 117)⟩,⟨⟨(R u43 Z497 43),(R (R Z6422 u83 83) u99 99),(R u43 Z497 43),(R u43 Z497 43)⟩,Z1893,Z3427,(R Z5357 u100 100)⟩,⟨⟨(R u7 Z720 7),(R Z6761 u68 68),(R u7 Z720 7),(R u7 Z720 7)⟩,(R Z2187 u110 110),(R Z4107 u117 117),(R Z5514 u93 93)⟩,⟨⟨(R u7 Z1132 7),(R Z7061 u99 99),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R (R (R Z2506 u80 80) u104 104) u110 110),(R Z4685 u60 60),(R (R Z5696 u60 60) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5821 u60 60),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1207 u20 20),(R (R Z7208 u82 82) u99 99),(R Z1207 u20 20),(R Z1207 u20 20)⟩,(R u116 Z2640 116),Z4794⟩,⟨⟨(R u71 Z331 71),Z6172,(R u71 Z331 71),(R u71 Z331 71)⟩,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u126 Z3195 126),(R (R Z5054 u60 60) u120 120)⟩,⟨⟨Z564,Z6580,Z564,Z564⟩,(R u40 (R u7 Z1981 7) 40),Z3519,(R (R Z5413 u60 60) u117 117)⟩,⟨⟨Z784,(R (R Z6810 u68 68) u83 83),Z784,Z784⟩,Z2280,(R Z4267 u100 100),(R Z5567 u93 93)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5866 u60 60) u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1339 u82 82) u94 94),Z7340,(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,(R u126 Z2818 126),(R (R Z4822 u93 93) u117 117)⟩,⟨⟨(R u1 Z398 1),Z6260,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1734,Z3322,(R Z5253 u100 100)⟩,⟨⟨Z632,(R (R Z6716 u68 68) u80 80),Z632,Z632⟩,(R u40 Z2036 40),Z3663,(R Z5441 u60 60)⟩,⟨⟨(R Z938 u20 20),(R Z6859 u68 68),(R Z938 u20 20),(R Z938 u20 20)⟩,Z2339,(R (R Z4413 u60 60) u93 93),(R (R Z5596 u60 60) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5994 u68 68),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u92 (R u84 Z1429 84) 92),(R Z7458 u80 80),(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,(R (R (R Z2873 u117 117) u120 120) u127 127),Z4851⟩,⟨⟨Z459,(R Z6356 u82 82),Z459,Z459⟩,Z1820,Z3376,(R Z5327 u93 93)⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z6744 u68 68),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,(R u121 Z2126 121),Z3982,Z5483⟩,⟨⟨Z1077,(R Z6962 u83 83),Z1077,Z1077⟩,(R (R Z2452 u107 107) u127 127),(R (R Z4506 u60 60) u100 100),(R Z5644 u120 120)⟩⟩,⟨⟨⟨(R u7 Z309 7),(R Z6060 u88 88),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1554,(R (R Z7705 u88 88) u99 99),Z1554,Z1554⟩,(R u121 Z2960 121),(R Z4950 u60 60)⟩,⟨⟨Z514,(R Z6440 u83 83),Z514,Z514⟩,(R Z1920 u117 117),Z3446,(R Z5371 u60 60)⟩,⟨⟨(R u71 Z742 71),(R Z6770 u68 68),(R u71 Z742 71),(R u71 Z742 71)⟩,(R u43 Z2198 43),Z4191,(R (R Z5519 u60 60) u93 93)⟩,⟨⟨(R u7 Z1141 7),(R (R Z7075 u80 80) u99 99),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u57 Z2515 57),(R (R Z4711 u117 117) u120 120),(R (R (R Z5703 u60 60) u100 100) u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17604 ok17604)
